/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.ChevalleyInvolution
import VOA.Examples.WeylModuleSln
import VOA.Representation.MatrixWeightBasis

/-!
# The dual of a representation of `𝔰𝔩_n`, twisted by the Chevalley involution

Let `E` be a finite-dimensional irreducible representation of `𝔰𝔩_n`.  On the dual space the
operators `(xf)(e) = f(xᵀe)` define a representation (`chevalleyDual`): the dual representation,
twisted by the Chevalley involution `x ↦ −xᵀ`.  It is irreducible
(`chevalleyDual_irreducible`) and has the same highest weight as `E`
(`exists_chevalleyDual_highest`), so it is isomorphic to `E`.  An isomorphism gives a nonzero
bilinear form on `E` for which `x` is adjoint to `xᵀ` (`exists_contravariant_form`).

## Main declarations

* **`chevalleyDual`**, `chevalleyDual_apply`, **`chevalleyDual_irreducible`**,
  **`exists_chevalleyDual_highest`**.
* **`exists_contravariant_form`**.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear TypeAWeyl TypeAWeyl.Action
open Module (End Dual)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ E)

/-- **The dual of a representation of `𝔰𝔩_n`, twisted by the Chevalley involution**:
`(xf)(e) = f(xᵀe)`. -/
def chevalleyDual : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ (Dual ℂ E) where
  toFun x := -(ρ (chevalley _ x)).dualMap
  map_add' x y := LinearMap.ext fun f => LinearMap.ext fun e => by
    change -f (ρ (chevalley _ (x + y)) e) = -f (ρ (chevalley _ x) e) + -f (ρ (chevalley _ y) e)
    rw [map_add, map_add, LinearMap.add_apply, map_add, neg_add]
  map_smul' c x := LinearMap.ext fun f => LinearMap.ext fun e => by
    change -f (ρ (chevalley _ (c • x)) e) = c • -f (ρ (chevalley _ x) e)
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_neg]
  map_lie' {x y} := LinearMap.ext fun f => LinearMap.ext fun e => by
    have h : ρ (chevalley _ ⁅x, y⁆) e = ρ (chevalley _ x) (ρ (chevalley _ y) e) -
        ρ (chevalley _ y) (ρ (chevalley _ x) e) := by
      rw [LieHom.map_lie, LieHom.map_lie]
      rfl
    change -f (ρ (chevalley _ ⁅x, y⁆) e) =
      -(-f (ρ (chevalley _ y) (ρ (chevalley _ x) e))) -
        -(-f (ρ (chevalley _ x) (ρ (chevalley _ y) e)))
    rw [h, map_sub]
    abel

theorem chevalleyDual_apply (x : sl (Fin n) ℂ) (f : Dual ℂ E) (e : E) :
    chevalleyDual ρ x f e = -f (ρ (chevalley _ x) e) := rfl

variable [NeZero n] {ρ}

variable [FiniteDimensional ℂ E]

/-- **The twisted dual of an irreducible representation is irreducible.** -/
theorem chevalleyDual_irreducible (hE : (repAction ρ).Irreducible) :
    (repAction (chevalleyDual ρ)).Irreducible := by
  rw [irreducible_repAction] at hE ⊢
  have := hE.1
  refine ⟨inferInstance, fun G hG => ?_⟩
  have hst : ∀ x, ∀ e ∈ G.dualCoannihilator, ρ x e ∈ G.dualCoannihilator := fun x e he => by
    rw [Submodule.mem_dualCoannihilator] at he ⊢
    intro f hf
    have h := he _ (hG (chevalley _ x) f hf)
    rwa [chevalleyDual_apply, chevalley_chevalley, neg_eq_zero] at h
  have h2 := Subspace.dualCoannihilator_dualAnnihilator_eq (W := G)
  rcases hE.2 _ hst with h | h
  · right
    rw [← h2, h, Submodule.dualAnnihilator_bot]
  · left
    rw [← h2, h, Submodule.dualAnnihilator_top]

/-- **The twisted dual of an irreducible representation has the same highest weight.** -/
theorem exists_chevalleyDual_highest (hE : (repAction ρ).Irreducible) {μ : Fin n → ℤ} {e : E}
    (he : IsHighestVector ρ μ e) : ∃ f, IsHighestVector (chevalleyDual ρ) μ f := by
  have hE' : ((repAction ρ).shift (mean μ)).Irreducible :=
    ⟨hE.1, fun G hG => hE.2 G ((stable_shift _).mp hG)⟩
  obtain ⟨J, _, b, η, j₀, hb, hj₀, hη₀, hη, -⟩ := hE'.exists_weight_basis he.isHighest he.ne_zero
  have htop : ((repAction ρ).shift (mean μ)).Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  -- the component along the highest weight vector
  have hdiag : ∀ t x, b.coord j₀ (((repAction ρ).shift (mean μ)).E t t x) =
      (μ t : ℂ) * b.coord j₀ x := fun t x => by
    have h : (b.coord j₀) ∘ₗ ((repAction ρ).shift (mean μ)).E t t = (μ t : ℂ) • b.coord j₀ := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, (hb j).2 t, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases hj : j = j₀
      · rw [hj, hη₀]
      · rw [Finsupp.single_eq_of_ne' hj, mul_zero, mul_zero]
    exact LinearMap.congr_fun h x
  have hzero : ∀ w, w ≠ μ → ∀ x ∈ ((repAction ρ).shift (mean μ)).space ⊤ w, b.coord j₀ x = 0 :=
      fun w hw x hx => by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hw
    have h := hdiag t x
    rw [hx.2 t, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne ht))
  have hlow : ∀ r s, r < s → ∀ x, b.coord j₀ (((repAction ρ).shift (mean μ)).E s r x) = 0 :=
      fun r s hrs x => by
    have h : (b.coord j₀) ∘ₗ ((repAction ρ).shift (mean μ)).E s r = 0 := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply]
      refine hzero _ (fun h => ?_) _ (htop.move s r (hb j))
      have h1 : height (η j) + ((s : ℤ) - r) = height μ := by
        rw [← h, height_add, height_root]
      have h2 : height μ ≤ height (η j) := by
        by_cases hj : j = j₀
        · rw [hj, hη₀]
        · exact (hη j hj).le
      have h3 : (r : ℤ) < s := by exact_mod_cast hrs
      omega
    exact LinearMap.congr_fun h x
  refine ⟨b.coord j₀, fun h => ?_, fun r s hrs => LinearMap.ext fun x => ?_, fun t =>
    LinearMap.ext fun x => ?_⟩
  · have h1 := LinearMap.congr_fun h (b j₀)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · have h1 := hlow r s hrs x
    rw [shift_E, ite_eq_right hrs.ne', zero_smul, add_zero] at h1
    rw [chevalleyDual_apply, chevalley_root, map_neg, LinearMap.neg_apply, map_neg, neg_neg,
      LinearMap.zero_apply]
    exact h1
  · have h1 := hdiag t x
    rw [shift_E, ite_eq_left rfl, map_add, map_smul, smul_eq_mul] at h1
    rw [chevalleyDual_apply, chevalley_axis, map_neg, LinearMap.neg_apply, map_neg, neg_neg,
      LinearMap.smul_apply, smul_eq_mul, sub_mul]
    exact eq_sub_of_add_eq h1

/-- **The contravariant form of an irreducible representation**: a nonzero bilinear form for which
`x` is adjoint to `xᵀ`. -/
theorem exists_contravariant_form (hE : (repAction ρ).Irreducible) {μ : Fin n → ℤ} {e : E}
    (he : IsHighestVector ρ μ e) : ∃ b : E →ₗ[ℂ] E →ₗ[ℂ] ℂ, b ≠ 0 ∧
      ∀ x e e', b (ρ x e) e' = -b e (ρ (chevalley _ x) e') := by
  obtain ⟨f, hf⟩ := exists_chevalleyDual_highest hE he
  obtain ⟨S, φ, hS, -, heS, hφ, hφE⟩ := he.isHighest.exists_intertwiner (G := ⊤) (G' := ⊤)
    (fun _ _ _ _ => Submodule.mem_top) (fun _ _ _ _ => Submodule.mem_top) hf.isHighest
    Submodule.mem_top Submodule.mem_top he.ne_zero
  have hS1 : S = ⊤ := (hE.2 S ((stable_shift _).mp hS)).resolve_left fun h =>
    he.ne_zero ((Submodule.mem_bot ℂ).mp (h ▸ heS))
  have h1 : ∀ i j e, φ (ρ (matrixRoot i j) e) = chevalleyDual ρ (matrixRoot i j) (φ e) :=
      fun i j e => by
    have h := hφE i j e (hS1 ▸ Submodule.mem_top)
    rw [shift_E, shift_E, map_add, map_smul] at h
    exact add_right_cancel h
  have h2 : ∀ x e, φ (ρ x e) = chevalleyDual ρ x (φ e) := fun x e => by
    have h : φ ∘ₗ (LinearMap.applyₗ e ∘ₗ ρ.toLinearMap) =
        LinearMap.applyₗ (φ e) ∘ₗ (chevalleyDual ρ).toLinearMap :=
      sl_ext fun p => h1 p.1 p.2 e
    exact LinearMap.congr_fun h x
  refine ⟨φ.flip, fun h => hf.ne_zero ?_, fun x e e' => ?_⟩
  · rw [← hφ]
    exact LinearMap.ext fun e' => LinearMap.congr_fun (LinearMap.congr_fun h e') e
  · change φ e' (ρ x e) = -φ (ρ (chevalley _ x) e') e
    rw [h2, chevalleyDual_apply, chevalley_chevalley, neg_neg]

end

end VOA.AffineGeneral.MatrixCurrent
