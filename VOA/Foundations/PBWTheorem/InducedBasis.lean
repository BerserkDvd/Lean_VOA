/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Foundations.PBWTheorem.Induced

/-!
# The basis and the universal property of induced modules

Let `p` be a subalgebra of a Lie algebra `g` over a field, `ρ` a representation of `p` on `U`, and
`c` a complement of `p` in `g` with an ordered basis `y_a`.  The induced module
`Ind = U(g) ⊗_{U(p)} U` (`PBWTheorem.Ind`), the quotient of `U(g) ⊗ U` by the relations
`yx ⊗ u = y ⊗ ρ(x)u`, has

* the universal property: a map from `U` to a representation of `g` that intertwines the actions of
  `p` extends uniquely to `Ind` (`indLift`, `ind_ext`);
* the basis: the ordered words `y_{a₁} ⋯ y_{aᵣ} u`, `a₁ ≤ ⋯ ≤ aᵣ`, identify `Ind` with the direct
  sum of copies of `U` over the finite multisets of indices (`indEquiv`).

No condition on dimensions is needed.

## The proof

`PBWTheorem.rep` is an action of `g` on `Multiset A →₀ U`, given by the straightening of words.  The
universal property gives a map from `Ind` to it.  The map in the other direction sends a multiset to
its ordered word; it intertwines the actions by the recursion that defines the straightening
(`carToInd_act`), so the two maps are inverse to each other.

## Main declarations

* `Ind`, `indBottom`, `indBottom_injective`, `indRep`, `indRep_bottom`, `ind_induction`.
* **`indLift`**, `indLift_bottom`, `indLift_rep`, `ind_ext` — the universal property.
* `indWord`, **`indEquiv`**, `indEquiv_word`, `indEquiv_symm_single` — the basis.
-/

namespace VOA.PBWTheorem

open scoped TensorProduct
open Finsupp Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {g : Type*} [LieRing g] [LieAlgebra K g]
  {U : Type*} [AddCommGroup U] [Module K U] {N : Type*} [AddCommGroup N] [Module K N]

/-! ## §1  The induced module and its universal property -/

variable (p : LieSubalgebra K g) (ρ : p →ₗ⁅K⁆ Module.End K U)

/-- **The induced module** `U(g) ⊗_{U(p)} U` of a representation of a Lie subalgebra. -/
def Ind : Type _ := (UniversalEnvelopingAlgebra K g ⊗[K] U) ⧸ balancing p ρ

instance : AddCommGroup (Ind p ρ) :=
  inferInstanceAs (AddCommGroup ((UniversalEnvelopingAlgebra K g ⊗[K] U) ⧸ balancing p ρ))

instance : Module K (Ind p ρ) :=
  inferInstanceAs (Module K ((UniversalEnvelopingAlgebra K g ⊗[K] U) ⧸ balancing p ρ))

/-- The class of `a ⊗ u`. -/
def indMk : UniversalEnvelopingAlgebra K g ⊗[K] U →ₗ[K] Ind p ρ := (balancing p ρ).mkQ

theorem indMk_surjective : Function.Surjective (indMk p ρ) := Submodule.mkQ_surjective _

/-- The map `u ↦ [1 ⊗ u]`. -/
def indBottom : U →ₗ[K] Ind p ρ := bottom p ρ

theorem indBottom_injective : Function.Injective (indBottom p ρ) := bottom_injective p ρ

theorem lmul_balancing (a : UniversalEnvelopingAlgebra K g) :
    balancing p ρ ≤ (balancing p ρ).comap ((LinearMap.mulLeft K a).rTensor U) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, x, u, rfl⟩
  refine Submodule.subset_span ⟨a * y, x, u, ?_⟩
  rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, mul_assoc]

/-- The action of the enveloping algebra on the induced module. -/
def indAct : UniversalEnvelopingAlgebra K g →ₐ[K] Module.End K (Ind p ρ) :=
  AlgHom.ofLinearMap
    { toFun := fun a => (balancing p ρ).mapQ (balancing p ρ) ((LinearMap.mulLeft K a).rTensor U)
        (lmul_balancing p ρ a)
      map_add' := fun a b => by
        refine Submodule.linearMap_qext _ (TensorProduct.ext' fun y u => ?_)
        change (balancing p ρ).mkQ (((a + b) * y) ⊗ₜ u) =
          (balancing p ρ).mkQ ((a * y) ⊗ₜ u) + (balancing p ρ).mkQ ((b * y) ⊗ₜ u)
        rw [add_mul, TensorProduct.add_tmul, map_add]
      map_smul' := fun c a => by
        refine Submodule.linearMap_qext _ (TensorProduct.ext' fun y u => ?_)
        change (balancing p ρ).mkQ (((c • a) * y) ⊗ₜ u) = c • (balancing p ρ).mkQ ((a * y) ⊗ₜ u)
        rw [smul_mul_assoc, ← TensorProduct.smul_tmul', map_smul] }
    (by
      refine Submodule.linearMap_qext _ (TensorProduct.ext' fun y u => ?_)
      change (balancing p ρ).mkQ ((1 * y) ⊗ₜ u) = (balancing p ρ).mkQ (y ⊗ₜ u)
      rw [one_mul])
    (fun a b => by
      refine Submodule.linearMap_qext _ (TensorProduct.ext' fun y u => ?_)
      change (balancing p ρ).mkQ ((a * b * y) ⊗ₜ u) = (balancing p ρ).mkQ ((a * (b * y)) ⊗ₜ u)
      rw [mul_assoc])

theorem indAct_mk (a b : UniversalEnvelopingAlgebra K g) (u : U) :
    indAct p ρ a (indMk p ρ (b ⊗ₜ u)) = indMk p ρ ((a * b) ⊗ₜ u) := rfl

/-- **The representation of the Lie algebra on the induced module.** -/
def indRep : g →ₗ⁅K⁆ Module.End K (Ind p ρ) :=
  ((indAct p ρ : UniversalEnvelopingAlgebra K g →ₐ[K] Module.End K (Ind p ρ)) :
    UniversalEnvelopingAlgebra K g →ₗ⁅K⁆ Module.End K (Ind p ρ)).comp
      (UniversalEnvelopingAlgebra.ι K)

theorem indRep_apply (z : g) (v : Ind p ρ) :
    indRep p ρ z v = indAct p ρ (UniversalEnvelopingAlgebra.ι K z) v := rfl

/-- The subalgebra acts on the bottom by the given representation. -/
theorem indRep_bottom (x : p) (u : U) :
    indRep p ρ (x : g) (indBottom p ρ u) = indBottom p ρ (ρ x u) := by
  change (balancing p ρ).mkQ ((UniversalEnvelopingAlgebra.ι K (x : g) * 1) ⊗ₜ u) =
    (balancing p ρ).mkQ (1 ⊗ₜ (ρ x u))
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ⟨1, x, u, ?_⟩
  rw [mul_one, one_mul]

/-- Induction on the enveloping algebra: it is generated by the Lie algebra. -/
theorem env_induction {C : UniversalEnvelopingAlgebra K g → Prop}
    (h1 : ∀ r : K, C (algebraMap K _ r)) (h2 : ∀ z : g, C (UniversalEnvelopingAlgebra.ι K z))
    (h3 : ∀ a b, C a → C b → C (a * b)) (h4 : ∀ a b, C a → C b → C (a + b))
    (a : UniversalEnvelopingAlgebra K g) : C a := by
  obtain ⟨t, rfl⟩ :=
    (RingCon.mkₐ_surjective _ : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom K g)) a
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact h1 r
  | ι z => exact h2 z
  | mul a b ha hb => rw [map_mul]; exact h3 _ _ ha hb
  | add a b ha hb => rw [map_add]; exact h4 _ _ ha hb

/-- **The induction principle**: a subspace of the induced module that contains the bottom and is
stable under the Lie algebra is everything. -/
theorem ind_induction {S : Submodule K (Ind p ρ)} (h0 : ∀ u, indBottom p ρ u ∈ S)
    (h1 : ∀ (z : g), ∀ v ∈ S, indRep p ρ z v ∈ S) : S = ⊤ := by
  have h2 : ∀ (a : UniversalEnvelopingAlgebra K g), ∀ v ∈ S, indAct p ρ a v ∈ S := by
    refine env_induction (fun r v hv => ?_) h1 (fun a b ha hb v hv => ?_) fun a b ha hb v hv => ?_
    · rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact S.smul_mem r hv
    · rw [map_mul, Module.End.mul_apply]
      exact ha _ (hb _ hv)
    · rw [map_add, LinearMap.add_apply]
      exact S.add_mem (ha _ hv) (hb _ hv)
  refine Submodule.eq_top_iff'.mpr fun v => ?_
  obtain ⟨t, rfl⟩ := indMk_surjective p ρ v
  induction t with
  | tmul a u =>
    have h := h2 a _ (h0 u)
    change indAct p ρ a (indMk p ρ (1 ⊗ₜ u)) ∈ S at h
    rwa [indAct_mk, mul_one] at h
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb

/-- Two maps from the induced module that intertwine the actions of the Lie algebra and agree on the
bottom are equal. -/
theorem ind_ext {f f' : Ind p ρ →ₗ[K] N} (σ : g → Module.End K N)
    (hf : ∀ z v, f (indRep p ρ z v) = σ z (f v)) (hf' : ∀ z v, f' (indRep p ρ z v) = σ z (f' v))
    (h : ∀ u, f (indBottom p ρ u) = f' (indBottom p ρ u)) : f = f' := by
  refine LinearMap.eqLocus_eq_top.mp (ind_induction p ρ h fun z v hv => ?_)
  have hv' : f v = f' v := hv
  change f (indRep p ρ z v) = f' (indRep p ρ z v)
  rw [hf, hf', hv']

section Lift

variable {p ρ} (σ : g →ₗ⁅K⁆ Module.End K N) (j : U →ₗ[K] N)
  (hj : ∀ (x : p) (u : U), σ (x : g) (j u) = j (ρ x u))

/-- The map `a ⊗ u ↦ a j(u)`. -/
def indLift₀ : UniversalEnvelopingAlgebra K g ⊗[K] U →ₗ[K] N :=
  TensorProduct.lift (LinearMap.lcomp K N j ∘ₗ (UniversalEnvelopingAlgebra.lift K σ).toLinearMap)

theorem indLift₀_tmul (a : UniversalEnvelopingAlgebra K g) (u : U) :
    indLift₀ σ j (a ⊗ₜ u) = UniversalEnvelopingAlgebra.lift K σ a (j u) := rfl

include hj in
theorem balancing_le_ker : balancing p ρ ≤ LinearMap.ker (indLift₀ σ j) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, x, u, rfl⟩
  refine LinearMap.mem_ker.mpr ?_
  rw [map_sub, indLift₀_tmul, indLift₀_tmul, map_mul, Module.End.mul_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, hj, sub_self]

/-- **The universal property of the induced module**: a map from `U` to a representation of the Lie
algebra that intertwines the actions of the subalgebra extends to the induced module. -/
def indLift : Ind p ρ →ₗ[K] N := (balancing p ρ).liftQ (indLift₀ σ j) (balancing_le_ker σ j hj)

theorem indLift_mk (a : UniversalEnvelopingAlgebra K g) (u : U) :
    indLift σ j hj (indMk p ρ (a ⊗ₜ u)) = UniversalEnvelopingAlgebra.lift K σ a (j u) := rfl

theorem indLift_bottom (u : U) : indLift σ j hj (indBottom p ρ u) = j u := by
  change indLift σ j hj (indMk p ρ (1 ⊗ₜ u)) = _
  rw [indLift_mk, map_one, Module.End.one_apply]

theorem indLift_rep (z : g) (v : Ind p ρ) :
    indLift σ j hj (indRep p ρ z v) = σ z (indLift σ j hj v) := by
  obtain ⟨t, rfl⟩ := indMk_surjective p ρ v
  induction t with
  | tmul a u => rw [indRep_apply, indAct_mk, indLift_mk, indLift_mk, map_mul, Module.End.mul_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

end Lift

/-! ## §2  The basis -/

section Basis

variable {A : Type*} [LinearOrder A] {c : Submodule K g} (hc : IsCompl p.toSubmodule c)
  (bc : Basis A K c)

/-- The word `y_{a₁} ⋯ y_{aᵣ}` of basis vectors of the complement, acting on the bottom. -/
def indWord : List A → U →ₗ[K] Ind p ρ
  | [] => indBottom p ρ
  | a :: L => indRep p ρ (bc a : g) ∘ₗ indWord L

omit [LinearOrder A] in
theorem indWord_nil (u : U) : indWord p ρ bc [] u = indBottom p ρ u := rfl

omit [LinearOrder A] in
theorem indWord_cons (a : A) (L : List A) (u : U) :
    indWord p ρ bc (a :: L) u = indRep p ρ (bc a : g) (indWord p ρ bc L u) := rfl

/-- The map to the model. -/
def indToCar : Ind p ρ →ₗ[K] (Multiset A →₀ U) :=
  indLift (rep p hc bc ρ) (Finsupp.lsingle 0) fun x u => rep_p_zero p hc bc ρ x u

theorem indToCar_bottom (u : U) : indToCar p ρ hc bc (indBottom p ρ u) = single 0 u :=
  indLift_bottom _ _ _ u

theorem indToCar_rep (z : g) (v : Ind p ρ) :
    indToCar p ρ hc bc (indRep p ρ z v) = act p hc bc ρ z (indToCar p ρ hc bc v) :=
  indLift_rep _ _ _ z v

/-- The map from the model: `m ⊗ u` goes to the ordered word of `m`, acting on `u`. -/
def carToInd : (Multiset A →₀ U) →ₗ[K] Ind p ρ :=
  Finsupp.lsum K fun m => indWord p ρ bc (m.sort (· ≤ ·))

theorem carToInd_single (m : Multiset A) (u : U) :
    carToInd p ρ bc (single m u) = indWord p ρ bc (m.sort (· ≤ ·)) u := by
  rw [carToInd, lsum_single]

theorem carToInd_low {a : A} {m : Multiset A} (h : ∀ c ∈ m, a ≤ c) (u : U) :
    carToInd p ρ bc (single (a ::ₘ m) u) =
      indRep p ρ (bc a : g) (carToInd p ρ bc (single m u)) := by
  rw [carToInd_single, carToInd_single, Multiset.sort_cons _ _ _ h, indWord_cons]

theorem indRep_comm (z z' : g) (v : Ind p ρ) : indRep p ρ z (indRep p ρ z' v) =
    indRep p ρ z' (indRep p ρ z v) + indRep p ρ ⁅z, z'⁆ v := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  abel

theorem carToInd_act_aux (n : ℕ) : ∀ m : Multiset A, Multiset.card m = n → ∀ (z : g) (u : U),
    carToInd p ρ bc (act p hc bc ρ z (single m u)) =
      indRep p ρ z (carToInd p ρ bc (single m u)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hmn z u
    have IH : ∀ j < Multiset.card m, ∀ (w : g) (v : Multiset A →₀ U), v ∈ Fil (K := K) A U j →
        carToInd p ρ bc (act p hc bc ρ w v) = indRep p ρ w (carToInd p ρ bc v) := by
      intro j hj w v hv
      exact eq_on_Fil (f := carToInd p ρ bc ∘ₗ act p hc bc ρ w)
        (f' := indRep p ρ w ∘ₗ carToInd p ρ bc)
        (fun m' u' hm' => ih (Multiset.card m') (by omega) m' rfl w u') hv
    induction z using gen_induction p hc bc with
    | h0 => simp
    | hadd z z' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | hsmul r z h => simp only [map_smul, LinearMap.smul_apply, h]
    | hy a =>
      by_cases h : ∀ c ∈ m, a ≤ c
      · rw [act_y_low _ _ _ _ h, carToInd_low p ρ bc h]
      · have hm := ne_zero_of_not_lb h
        have hba : mmin m hm < a := by
          by_contra hc'
          exact h fun c hcm => (not_lt.mp hc').trans (mmin_le m hm hcm)
        obtain ⟨b, m', hb, hba', rfl⟩ : ∃ b m', (∀ c ∈ m', b ≤ c) ∧ b < a ∧ m = b ::ₘ m' :=
          ⟨_, _, mmin_lb m hm, hba, (Multiset.cons_erase (mmin_mem m hm)).symm⟩
        have hlt : Multiset.card m' < Multiset.card (b ::ₘ m') := by simp
        have hlow : ∀ c ∈ a ::ₘ m', b ≤ c := by
          intro c hc'
          rcases Multiset.mem_cons.mp hc' with rfl | hc'
          · exact hba'.le
          · exact hb c hc'
        set X := act p hc bc ρ (bc a : g) (single m' u) with hX
        have hXmem := act_y_sub_mem p hc bc ρ a m' u
        have e1 : carToInd p ρ bc (act p hc bc ρ (bc b : g) X) =
            indRep p ρ (bc b : g) (carToInd p ρ bc X) := by
          have hsplit : X = (X - single (a ::ₘ m') u) + single (a ::ₘ m') u := by abel
          rw [hsplit, map_add, map_add, map_add, map_add, IH _ hlt _ _ hXmem,
            act_y_low _ _ _ _ hlow, carToInd_low p ρ bc hlow]
        rw [act_y_cons _ _ _ _ hba' hb, map_add, e1, hX, ih _ (hmn ▸ hlt) m' rfl,
          ih _ (hmn ▸ hlt) m' rfl, carToInd_low p ρ bc hb, indRep_comm p ρ (bc a : g)]
    | hp x =>
      by_cases hm : m = 0
      · subst hm
        rw [act_p_zero, carToInd_single, carToInd_single, Multiset.sort_zero, indWord_nil,
          indWord_nil, indRep_bottom]
      · obtain ⟨b, m', hb, rfl⟩ : ∃ b m', (∀ c ∈ m', b ≤ c) ∧ m = b ::ₘ m' :=
          ⟨_, _, mmin_lb m hm, (Multiset.cons_erase (mmin_mem m hm)).symm⟩
        have hlt : Multiset.card m' < Multiset.card (b ::ₘ m') := by simp
        have hXmem := act_p_mem p hc bc ρ x m' u
        rw [act_p_cons _ _ _ _ x hb, map_add, IH _ hlt _ _ hXmem, ih _ (hmn ▸ hlt) m' rfl,
          ih _ (hmn ▸ hlt) m' rfl, carToInd_low p ρ bc hb, indRep_comm p ρ (x : g)]

theorem carToInd_act (z : g) (v : Multiset A →₀ U) :
    carToInd p ρ bc (act p hc bc ρ z v) = indRep p ρ z (carToInd p ρ bc v) :=
  LinearMap.congr_fun (f := carToInd p ρ bc ∘ₗ act p hc bc ρ z)
    (g := indRep p ρ z ∘ₗ carToInd p ρ bc)
    (Finsupp.lhom_ext fun m u => carToInd_act_aux p ρ hc bc _ m rfl z u) v

theorem indToCar_word (L : List A) (hL : L.Pairwise (· ≤ ·)) (u : U) :
    indToCar p ρ hc bc (indWord p ρ bc L u) = single (L : Multiset A) u := by
  induction L with
  | nil => exact indToCar_bottom p ρ hc bc u
  | cons a L ih =>
    rw [indWord_cons, indToCar_rep, ih (List.pairwise_cons.mp hL).2,
      act_y_low _ _ _ _ fun b hb => (List.pairwise_cons.mp hL).1 b (Multiset.mem_coe.mp hb)]
    rfl

/-- **The basis of an induced module**: the ordered words of a basis of a complement of the
subalgebra, acting on the bottom, identify the induced module with the direct sum of copies of `U`
over the finite multisets of basis vectors. -/
def indEquiv : Ind p ρ ≃ₗ[K] (Multiset A →₀ U) :=
  LinearEquiv.ofLinearMap (indToCar p ρ hc bc) (carToInd p ρ bc)
    (Finsupp.lhom_ext fun m u => by
      change indToCar p ρ hc bc (carToInd p ρ bc (single m u)) = single m u
      rw [carToInd_single, indToCar_word _ _ _ _ _ (Multiset.pairwise_sort m (· ≤ ·)),
        Multiset.sort_eq])
    (ind_ext p ρ (indRep p ρ) (fun z v => by
        change carToInd p ρ bc (indToCar p ρ hc bc (indRep p ρ z v)) = _
        rw [indToCar_rep, carToInd_act]
        rfl) (fun _ _ => rfl) fun u => by
      change carToInd p ρ bc (indToCar p ρ hc bc (indBottom p ρ u)) = indBottom p ρ u
      rw [indToCar_bottom, carToInd_single, Multiset.sort_zero, indWord_nil])

theorem indEquiv_word {L : List A} (hL : L.Pairwise (· ≤ ·)) (u : U) :
    indEquiv p ρ hc bc (indWord p ρ bc L u) = single (L : Multiset A) u :=
  indToCar_word p ρ hc bc L hL u

theorem indEquiv_symm_single (m : Multiset A) (u : U) :
    (indEquiv p ρ hc bc).symm (single m u) = indWord p ρ bc (m.sort (· ≤ ·)) u :=
  carToInd_single p ρ bc m u

end Basis

end

end VOA.PBWTheorem
