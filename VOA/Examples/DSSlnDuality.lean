/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MiuraDuality

/-!
# Feigin–Frenkel duality for the Drinfeld–Sokolov reductions of `V^ℓ(𝔰𝔩_N)`

Let `N = n + 2`.

**Theorem** (`DSSln.exists_dsDualEquiv`).  If `(ℓ + N)(ℓ' + N) = 1`, the principal Drinfeld–Sokolov
reductions of `V^ℓ(𝔰𝔩_N)` and `V^{ℓ'}(𝔰𝔩_N)` are isomorphic, with the vacuum and all products.

Both are Miura algebras (`Examples.DSSlnWAlgebra`), at the parameters `ℓ + N − 1` and `ℓ' + N − 1`,
which are dual in the sense of `Examples.MiuraDuality`.

The modules are compared in `Examples.DSSlnWeylDuality`.

## Main declarations

* `DSSln.dualParam_of_levels`, `exists_equiv_of_dual`, **`exists_dsDualEquiv`**.

## References
* B. Feigin and E. Frenkel, *Duality in W-algebras*, Internat. Math. Res. Notices 1991, no. 6,
  75–82.
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura WeakModule
open scoped TensorProduct
open Module (End)

noncomputable section

variable {n : ℕ}

/-- At dual levels the parameters of the Miura algebra are dual. -/
theorem dualParam_of_levels {ℓ ℓ' : ℂ} (h : (ℓ + ((n + 2 : ℕ) : ℂ)) *
    (ℓ' + ((n + 2 : ℕ) : ℂ)) = 1) :
    ℓ' + ((n + 2 : ℕ) : ℂ) - 1 = dualParam (ℓ + ((n + 2 : ℕ) : ℂ) - 1) := by
  rw [dualParam, sub_add_cancel, eq_inv_of_mul_eq_one_right h]

/-- Two linear isomorphisms that preserve the vacuum and the products may be composed with the
duality. -/
theorem exists_equiv_of_dual {α α' : ℂ} (h : α' = dualParam α) (hα : α + 1 ≠ 0) (hα' : α' + 1 ≠ 0)
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {x₀ : X} {y₀ : Y}
    {f : X → ℤ → X → X} {g : Y → ℤ → Y → Y}
    (h₁ : ∃ e : X ≃ₗ[ℂ] ModeCommutant.commutant (Miura.algebra α hα (n + 2))
      {Miura.genS α hα (n + 2) 1},
      e x₀ = (Miura.wAlgebra α hα (n + 2) (by omega)).vacuum ∧
      ∀ a m b, e (f a m b) = (Miura.wAlgebra α hα (n + 2) (by omega)).smul (e a) m (e b))
    (h₂ : ∃ e : Y ≃ₗ[ℂ] ModeCommutant.commutant (Miura.algebra α' hα' (n + 2))
        {Miura.genS α' hα' (n + 2) 1},
      e y₀ = (Miura.wAlgebra α' hα' (n + 2) (by omega)).vacuum ∧
      ∀ a m b, e (g a m b) = (Miura.wAlgebra α' hα' (n + 2) (by omega)).smul (e a) m (e b)) :
    ∃ e : Y ≃ₗ[ℂ] X, e y₀ = x₀ ∧ ∀ a m b, e (g a m b) = f (e a) m (e b) := by
  subst h
  obtain ⟨e₁, hv₁, hm₁⟩ := h₁
  obtain ⟨e₂, hv₂, hm₂⟩ := h₂
  have hd := dualEquiv_isVOAHom (n := n) hα
  refine ⟨(e₂.trans (dualEquiv hα n)).trans e₁.symm, ?_, fun a m b => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, hv₁, hv₂]
    exact hd.map_vacuum
  · simp only [LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_eq, hm₁, hm₂, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact hd.map_smul _ m _

/-- **Feigin–Frenkel duality**: the Drinfeld–Sokolov reductions of `V^ℓ(𝔰𝔩_N)` and `V^{ℓ'}(𝔰𝔩_N)`,
`N = n + 2`, are isomorphic if `(ℓ + N)(ℓ' + N) = 1`: there is a linear isomorphism of the
cohomologies that preserves the vacuum and all the products. -/
theorem exists_dsDualEquiv (ℓ ℓ' : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) (hℓ' : ℓ' + (slD n).h ≠ 0)
    (h : (ℓ + ((n + 2 : ℕ) : ℂ)) * (ℓ' + ((n + 2 : ℕ) : ℂ)) = 1) :
    ∃ e : (dsDifferential n ℓ' hℓ').Coh ≃ₗ[ℂ] (dsDifferential n ℓ hℓ).Coh,
      e (dsDifferential n ℓ' hℓ').vacuum = (dsDifferential n ℓ hℓ).vacuum ∧
      ∀ u m v, e ((dsDifferential n ℓ' hℓ').smul u m v) =
        (dsDifferential n ℓ hℓ).smul (e u) m (e v) :=
  exists_equiv_of_dual (dualParam_of_levels h) (alpha_ne n ℓ hℓ) (alpha_ne n ℓ' hℓ')
    ⟨dsCohEquivW n ℓ hℓ, dsCohEquivW_vacuum n ℓ hℓ, dsCohEquivW_smul n ℓ hℓ⟩
    ⟨dsCohEquivW n ℓ' hℓ', dsCohEquivW_vacuum n ℓ' hℓ', dsCohEquivW_smul n ℓ' hℓ'⟩

end

end VOA.DSSln
