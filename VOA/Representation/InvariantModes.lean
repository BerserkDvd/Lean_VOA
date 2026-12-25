/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Representation.MatrixLowest
import VOA.Modules.ModeDensity

/-!
# The modes of the invariant states act irreducibly on the lowest weight vectors

Let `V` be a vertex operator algebra and `M` an irreducible module with Schur's property
(`Modules.ModeDensity`).  Let the matrix units `E_ij` act on `V` and on `M` by derivations
(`Derives`), with integral weights and locally finitely: the zero modes of the currents of `𝔰𝔩_n`,
for example.  The invariant states form a vertex subalgebra `V⁰`.

* An intertwiner `φ : F → M` of a finite-dimensional stable subspace `F` is a finite sum of modes of
  **invariant** states (`exists_fixed_modes_eq`).
* So the modes of the invariant states act irreducibly on the space of the lowest weight vectors of
  a given weight: if `x ≠ 0` and `y` are such vectors, then `y = ∑_i (a_i)₍ₖᵢ₎x` with invariant
  states `a_i` (`IsLowest.exists_modes_eq`).

The proof: by the density theorem there are states `a_i`, not invariant in general, with
`φ = ∑_i (a_i)₍ₖᵢ₎` on `F`.  The tuple `a` is invariant modulo the tuples whose modes vanish on `F`,
because `φ` commutes with the matrix units; so it is congruent to an invariant tuple
(`Action.exists_fixed_sub_mem`).  No decomposition into irreducible representations and no invariant
form is used.

## Main declarations

* `Action.pi`, `Action.Integral.pi`, `Action.LocallyFinite`.
* `Action.Derives`.
* **`Action.exists_fixed_modes_eq`**, **`Action.IsLowest.exists_modes_eq`.**
-/

namespace VOA.TypeAWeyl.Action

open Finset

noncomputable section

universe u v

variable {n : ℕ}

section Pi

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The pointwise action on tuples. -/
def pi (A : Action n M) (ι : Type*) : Action n (ι → M) where
  E i j := (A.E i j).compLeft ι
  comm i j k l v := by
    funext a
    have h := A.comm i j k l (v a)
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
    rw [h]
    split_ifs <;> rfl

variable {A : Action n M} {ι : Type*}

theorem pi_E (i j : Fin n) (v : ι → M) (a : ι) : (A.pi ι).E i j v a = A.E i j (v a) := rfl

/-- The weights of tuples are integral. -/
theorem Integral.pi (hi : A.Integral) [Finite ι] : (A.pi ι).Integral := by
  classical
  have := Fintype.ofFinite ι
  rw [Integral, eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun a _ => ?_
  have h1 : ∀ x : M, x ∈ ⨆ w, A.space ⊤ w := fun x => hi.symm ▸ Submodule.mem_top
  have h2 := h1 (v a)
  generalize v a = x at h2
  induction h2 using Submodule.iSup_induction' with
  | mem w x hx =>
    refine Submodule.mem_iSup_of_mem w ⟨Submodule.mem_top, fun i => ?_⟩
    funext b
    rw [pi_E, Pi.smul_apply]
    by_cases hb : b = a
    · subst hb
      rw [Pi.single_eq_same, hx.2]
    · rw [Pi.single_eq_of_ne hb, map_zero, smul_zero]
  | zero => rw [Pi.single_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Pi.single_add]; exact Submodule.add_mem _ hx hy

end Pi

/-- **Local finiteness**: every vector lies in a finite-dimensional stable subspace. -/
def LocallyFinite {M : Type*} [AddCommGroup M] [Module ℂ M] (A : Action n M) : Prop :=
  ∀ v : M, ∃ G : Submodule ℂ M, FiniteDimensional ℂ G ∧ A.Stable G ∧ v ∈ G

/-- Every finite family of vectors lies in a finite-dimensional stable subspace. -/
theorem LocallyFinite.exists_stable {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M}
    (h : A.LocallyFinite) {ι : Type*} [Finite ι] (a : ι → M) :
    ∃ G : Submodule ℂ M, FiniteDimensional ℂ G ∧ A.Stable G ∧ ∀ i, a i ∈ G := by
  choose G hG hGs haG using fun i => h (a i)
  refine ⟨⨆ i, G i, inferInstance, fun i j v hv => ?_, fun i => Submodule.mem_iSup_of_mem i (haG i)⟩
  induction hv using Submodule.iSup_induction' with
  | mem l v hv => exact Submodule.mem_iSup_of_mem l (hGs l i j v hv)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- An action on the space of a family of finite-dimensional stable subspaces that span is locally
finite. -/
theorem locallyFinite_of_iSup {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M}
    {ι : Type*} (H : ι → Submodule ℂ M) [∀ i, FiniteDimensional ℂ (H i)]
    (hst : ∀ i, A.Stable (H i)) (htop : ⨆ i, H i = ⊤) : A.LocallyFinite := by
  intro v
  have hv : v ∈ ⨆ i, H i := htop ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem d v hv => exact ⟨H d, inferInstance, hst d, hv⟩
  | zero => exact ⟨⊥, inferInstance, fun i j v hv => by
      rw [Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, hGs, hxG⟩ := hx
    obtain ⟨K, hK, hKs, hyK⟩ := hy
    refine ⟨G ⊔ K, inferInstance, fun i j v hv => ?_, Submodule.add_mem_sup hxG hyK⟩
    obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact Submodule.add_mem_sup (hGs i j g hg) (hKs i j k hk)

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}
  {M : Type v} [AddCommGroup M] [Module ℂ M] {Y : WeakModule W M}

/-- **The matrix units act by derivations** on a vertex operator algebra and on a module: they act
on the states by `A` and on the module by `B`. -/
def Derives (A : Action n 𝒱) (B : Action n M) (Y : WeakModule W M) : Prop :=
  ∀ (i j : Fin n) (a : 𝒱) (k : ℤ) (x : M), B.E i j (mode (Y.YM a) k x) =
    mode (Y.YM (A.E i j a)) k x + mode (Y.YM a) k (B.E i j x)

variable {A : Action n 𝒱} {B : Action n M}

/-- If the matrix units preserve the conformal weights of a vertex operator algebra, they act
locally finitely. -/
theorem locallyFinite_of_grading (hst : ∀ d, A.Stable (W.grading d)) : A.LocallyFinite :=
  have : ∀ d, FiniteDimensional ℂ (W.grading d) := W.finrank
  locallyFinite_of_iSup W.grading hst W.isInternal.submodule_iSup_eq_top

/-- **An intertwiner is a finite sum of modes of invariant states**, on a finite-dimensional stable
subspace of an irreducible module with Schur's property. -/
theorem exists_fixed_modes_eq (hs : Y.IsIrreducible) (hS : Y.Schur) (hi : A.Integral)
    (hA : A.LocallyFinite) (hd : Derives A B Y) {F : Submodule ℂ M}
    [FiniteDimensional ℂ F] (hF : B.Stable F) (φ : M →ₗ[ℂ] M)
    (hφ : ∀ i j, ∀ f ∈ F, φ (B.E i j f) = B.E i j (φ f)) :
    ∃ (m : ℕ) (a : Fin m → 𝒱) (k : Fin m → ℤ), (∀ l i j, A.E i j (a l) = 0) ∧
      ∀ x ∈ F, φ x = ∑ l, mode (Y.YM (a l)) (k l) x := by
  obtain ⟨m, a, k, ha⟩ := WeakModule.exists_modes_eq hs hS F φ
  obtain ⟨G, hG, hGs, haG⟩ := hA.exists_stable a
  -- the tuples of states whose modes vanish on `F`
  let K : Submodule ℂ (Fin m → 𝒱) :=
    { carrier := {b | ∀ x ∈ F, ∑ l, mode (Y.YM (b l)) (k l) x = 0}
      add_mem' := fun {b c} hb hc x hx => by
        simp only [Pi.add_apply, map_add, mode_add, LinearMap.add_apply, sum_add_distrib, hb x hx,
          hc x hx, add_zero]
      zero_mem' := fun x _ => by
        simp only [Pi.zero_apply, map_zero, mode_zero, LinearMap.zero_apply, sum_const_zero]
      smul_mem' := fun c b hb x hx => by
        simp only [Pi.smul_apply, map_smul, mode_smul, LinearMap.smul_apply, ← Finset.smul_sum,
          hb x hx, smul_zero] }
  -- the images of a tuple under the matrix units
  have hE : ∀ (b : Fin m → 𝒱) (i j : Fin n) (x : M),
      ∑ l, mode (Y.YM ((A.pi (Fin m)).E i j b l)) (k l) x =
        B.E i j (∑ l, mode (Y.YM (b l)) (k l) x) - ∑ l, mode (Y.YM (b l)) (k l) (B.E i j x) := by
    intro b i j x
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hd, add_sub_cancel_right]
    rfl
  have hK : (A.pi (Fin m)).Stable K := by
    intro i j b hb x hx
    rw [hE, hb x hx, hb _ (hF i j x hx), map_zero, sub_zero]
  let G' : Submodule ℂ (Fin m → 𝒱) := Submodule.pi Set.univ fun _ => G
  have hG' : FiniteDimensional ℂ G' := by
    refine Module.Finite.of_injective
      (LinearMap.pi fun l => ((LinearMap.proj l).comp G'.subtype).codRestrict G
        (fun b => b.2 l (Set.mem_univ l)) : G' →ₗ[ℂ] Fin m → G) ?_
    intro b c hbc
    refine Subtype.ext (funext fun l => ?_)
    exact congrArg Subtype.val (congrFun hbc l)
  obtain ⟨s, hs', hsK⟩ := exists_fixed_sub_mem (A := A.pi (Fin m)) hi.pi
    (G := G') (fun i j b hb l hl => hGs i j _ (hb l hl)) hK (τ := a) (fun l _ => haG l)
    (fun i j x hx => by rw [hE, ← ha x hx, ← ha _ (hF i j x hx), hφ i j x hx, sub_self])
  refine ⟨m, s, k, fun l i j => congrFun (((mem_fixed _).mp hs').2 i j) l, fun x hx => ?_⟩
  have h1 := hsK x hx
  simp only [Pi.sub_apply, map_sub] at h1
  rw [ha x hx, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
  exact Finset.sum_congr rfl fun l _ => rfl

/-- **The modes of the invariant states act irreducibly on the lowest weight vectors of a given
weight**: if `x ≠ 0` and `y` are lowest weight vectors of the same weight, then `y` is a finite sum
of vectors `a₍ₖ₎x` with invariant states `a`. -/
theorem IsLowest.exists_modes_eq (hs : Y.IsIrreducible) (hS : Y.Schur) (hi : A.Integral)
    (hA : A.LocallyFinite) (hB : B.LocallyFinite) (hd : Derives A B Y) {w : Fin n → ℤ} {x y : M}
    (hx : B.IsLowest w x) (hy : B.IsLowest w y) (hne : x ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → 𝒱) (k : Fin m → ℤ), (∀ l i j, A.E i j (a l) = 0) ∧
      y = ∑ l, mode (Y.YM (a l)) (k l) x := by
  obtain ⟨G, hG, hGs, hG'⟩ := hB.exists_stable ![x, y]
  obtain ⟨F, φ, hF, hFG, hxF, hφx, hφ⟩ := hx.exists_intertwiner hGs hGs hy (hG' 0) (hG' 1) hne
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le hFG
  obtain ⟨m, a, k, ha, h⟩ := exists_fixed_modes_eq hs hS hi hA hd hF φ hφ
  exact ⟨m, a, k, ha, by rw [← hφx, h x hxF]⟩

end

end VOA.TypeAWeyl.Action
