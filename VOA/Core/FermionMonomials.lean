/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.SlotBlocks
import Mathlib.Data.Finset.Powerset

/-!
# Monomials in fermionic creation operators are linearly independent

Let `a i` and `d i`, for `i` in a linearly ordered set, be operators on a vector space with a
nonzero vector `vac` such that

* `d i` anticommutes with `a j` for `i ≠ j`,
* `d i (a i x) = x − a i (d i x)`,
* `d i vac = 0`.

Then the monomials `fmon a vac S`, the products of the `a i` over the finite sets `S` in
increasing order applied to `vac`, are linearly independent (`fmon_linearIndependent`).  No
relation between the `a i` is needed.

For a family of states with values in `Fin 2` the products `KoszulSlots.sprod` of the
operators `a i ^ ε` are these monomials (`sprod_oddOp`), so they are linearly independent
(`sprod_oddOp_linearIndependent`).

## Main declarations

* `KoszulSlots.fmon`, `fmon_insert`, `ann_fmon_of_notMem`.
* `KoszulSlots.fmon_linearIndependent` — **the monomials are linearly independent.**
* `KoszulSlots.oddOp`, `sprod_oddOp`, `sprod_oddOp_linearIndependent`.
-/

namespace VOA.KoszulSlots

open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable {I : Type*} [LinearOrder I]

/-- The monomial of a finite set of creation operators, in increasing order. -/
noncomputable def fmon (a : I → End ℂ M) (vac : M) (S : Finset I) : M :=
  ((S.sort (· ≤ ·)).map a).prod vac

theorem fmon_empty (a : I → End ℂ M) (vac : M) : fmon a vac ∅ = vac := by
  rw [fmon, Finset.sort_empty, List.map_nil, List.prod_nil, Module.End.one_apply]

/-- A new least element multiplies the monomial on the left. -/
theorem fmon_insert (a : I → End ℂ M) (vac : M) {i : I} {S : Finset I} (h : ∀ x ∈ S, i < x) :
    fmon a vac (insert i S) = a i (fmon a vac S) := by
  have hi : i ∉ S := fun hmem => lt_irrefl i (h i hmem)
  rw [fmon, Finset.sort_insert (· ≤ ·) (fun b hb => le_of_lt (h b hb)) hi, List.map_cons,
    List.prod_cons, Module.End.mul_apply, fmon]

section Independent

variable {a d : I → End ℂ M} {vac : M}

/-- An annihilation operator kills the monomials without its creation operator. -/
theorem ann_fmon_of_notMem (hda : ∀ i j, i ≠ j → ∀ x, d i (a j x) = -a j (d i x))
    (hvac : ∀ i, d i vac = 0) {i : I} {S : Finset I} (hi : i ∉ S) : d i (fmon a vac S) = 0 := by
  have key : ∀ L : List I, i ∉ L → d i ((L.map a).prod vac) = 0 := by
    intro L
    induction L with
    | nil =>
      intro _
      exact hvac i
    | cons j L ih =>
      intro hL
      have hij : i ≠ j := fun h => hL (h ▸ List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hda i j hij,
        ih fun h => hL (List.mem_cons_of_mem _ h), map_zero, neg_zero]
  exact key _ fun h => hi ((Finset.mem_sort _).mp h)

theorem fmon_powerset_eq_zero (hda : ∀ i j, i ≠ j → ∀ x, d i (a j x) = -a j (d i x))
    (hdd : ∀ i x, d i (a i x) = x - a i (d i x)) (hvac : ∀ i, d i vac = 0) (hne : vac ≠ 0) :
    ∀ (T : Finset I) (c : Finset I → ℂ), ∑ S ∈ T.powerset, c S • fmon a vac S = 0 →
      ∀ S, S ⊆ T → c S = 0 := by
  classical
  intro T
  induction T using Finset.induction_on_min with
  | empty =>
    intro c h S hS
    rw [Finset.powerset_empty, Finset.sum_singleton, fmon_empty] at h
    rw [Finset.subset_empty.mp hS]
    exact (smul_eq_zero.mp h).resolve_right hne
  | insert i T hi ih =>
    intro c h
    have hiT : i ∉ T := fun hmem => lt_irrefl i (hi i hmem)
    have hnot : ∀ S ∈ T.powerset, i ∉ S := fun S hS hm => hiT (Finset.mem_powerset.mp hS hm)
    have hinj : Set.InjOn (insert i) (T.powerset : Set (Finset I)) := by
      intro S hS S' hS' he
      rw [← Finset.erase_insert (hnot S hS), ← Finset.erase_insert (hnot S' hS')]
      exact congrArg (fun U => U.erase i) he
    have hdisj : Disjoint T.powerset (T.powerset.image (insert i)) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨S', -, rfl⟩ := Finset.mem_image.mp hS'
      exact hnot _ hS (Finset.mem_insert_self i S')
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj] at h
    have hm : ∀ S ∈ T.powerset, fmon a vac (insert i S) = a i (fmon a vac S) := fun S hS =>
      fmon_insert a vac fun x hx => hi x (Finset.mem_powerset.mp hS hx)
    have h1 : ∑ S ∈ T.powerset, c (insert i S) • fmon a vac S = 0 := by
      have h' := congrArg (d i) h
      rw [map_add, map_sum, map_sum, map_zero] at h'
      have z : ∑ S ∈ T.powerset, d i (c S • fmon a vac S) = 0 :=
        Finset.sum_eq_zero fun S hS => by
          rw [map_smul, ann_fmon_of_notMem hda hvac (hnot S hS), smul_zero]
      rw [z, zero_add] at h'
      rw [← h']
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [map_smul, hm S hS, hdd, ann_fmon_of_notMem hda hvac (hnot S hS), map_zero, sub_zero]
    have c1 := ih (fun S => c (insert i S)) h1
    have h0 : ∑ S ∈ T.powerset, c S • fmon a vac S = 0 := by
      have z : ∑ S ∈ T.powerset, c (insert i S) • fmon a vac (insert i S) = 0 :=
        Finset.sum_eq_zero fun S hS => by
          rw [c1 S (Finset.mem_powerset.mp hS), zero_smul]
      rw [z, add_zero] at h
      exact h
    have c0 := ih c h0
    intro S hS
    by_cases hmem : i ∈ S
    · have hsub : S.erase i ⊆ T := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (hS hx'.2)).resolve_left hx'.1
      have h2 := c1 (S.erase i) hsub
      rwa [Finset.insert_erase hmem] at h2
    · exact c0 S ((Finset.subset_insert_iff_of_notMem hmem).mp hS)

/-- **The monomials in the creation operators are linearly independent.** -/
theorem fmon_linearIndependent (hda : ∀ i j, i ≠ j → ∀ x, d i (a j x) = -a j (d i x))
    (hdd : ∀ i x, d i (a i x) = x - a i (d i x)) (hvac : ∀ i, d i vac = 0) (hne : vac ≠ 0) :
    LinearIndependent ℂ (fmon a vac) := by
  classical
  rw [linearIndependent_iff']
  intro 𝒮 g hg S hS
  have hsub : 𝒮 ⊆ (𝒮.biUnion id).powerset := fun U hU =>
    Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hU)
  have hsum : ∑ U ∈ (𝒮.biUnion id).powerset, (if U ∈ 𝒮 then g U else 0) • fmon a vac U = 0 := by
    rw [← Finset.sum_subset hsub fun U _ hU => by rw [ite_eq_right hU, zero_smul], ← hg]
    exact Finset.sum_congr rfl fun U hU => by rw [ite_eq_left hU]
  have key := fmon_powerset_eq_zero hda hdd hvac hne (𝒮.biUnion id)
    (fun U => if U ∈ 𝒮 then g U else 0) hsum S (Finset.subset_biUnion_of_mem id hS)
  rwa [ite_eq_left hS] at key

end Independent

/-! ## States with values in `Fin 2` -/

/-- The operator of a slot with a state in `Fin 2`: the identity or the creation operator. -/
def oddOp (a : I → End ℂ M) (l : I) (ε : Fin 2) : End ℂ M := a l ^ ε.val

omit [LinearOrder I] in
theorem oddOp_zero (a : I → End ℂ M) (l : I) : oddOp a l 0 = 1 := pow_zero _

theorem fin2_eq_one_of_ne_zero {ε : Fin 2} (h : ε ≠ 0) : ε = 1 := by
  have h1 := ε.isLt
  have h2 : ε.val ≠ 0 := fun h' => h (Fin.ext h')
  exact Fin.ext (by
    change ε.val = 1
    omega)

/-- The product over the slots of a family of states in `Fin 2` is the monomial of its
support. -/
theorem sprod_oddOp (a : I → End ℂ M) (vac : M) (θ : I →₀ Fin 2) :
    sprod (oddOp a) θ vac = fmon a vac θ.support := by
  rw [sprod, fmon]
  congr 2
  refine List.map_congr_left fun l hl => ?_
  have h : θ l ≠ 0 := Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hl)
  rw [oddOp, fin2_eq_one_of_ne_zero h]
  exact pow_one _

omit [LinearOrder I] in
theorem support_injective_fin2 : Function.Injective fun θ : I →₀ Fin 2 => θ.support := by
  intro θ θ' h
  have h' : θ.support = θ'.support := h
  ext l
  by_cases hl : l ∈ θ.support
  · have hl' : l ∈ θ'.support := h' ▸ hl
    rw [fin2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hl),
      fin2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hl')]
  · have hl' : l ∉ θ'.support := h' ▸ hl
    rw [Finsupp.notMem_support_iff.mp hl, Finsupp.notMem_support_iff.mp hl']

/-- **The products over the slots of the families of states in `Fin 2` are linearly
independent.** -/
theorem sprod_oddOp_linearIndependent {a d : I → End ℂ M} {vac : M}
    (hda : ∀ i j, i ≠ j → ∀ x, d i (a j x) = -a j (d i x))
    (hdd : ∀ i x, d i (a i x) = x - a i (d i x)) (hvac : ∀ i, d i vac = 0) (hne : vac ≠ 0) :
    LinearIndependent ℂ fun θ : I →₀ Fin 2 => sprod (oddOp a) θ vac := by
  have h := (fmon_linearIndependent hda hdd hvac hne).comp _ (support_injective_fin2 (I := I))
  have e : (fun θ : I →₀ Fin 2 => sprod (oddOp a) θ vac) =
      fmon a vac ∘ fun θ : I →₀ Fin 2 => θ.support := funext fun θ => sprod_oddOp a vac θ
  rw [e]
  exact h

end VOA.KoszulSlots
