/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnWeylReduction

/-!
# The reductions of the Weyl modules of `𝔰𝔩_N` at every noncritical level

Let `N = n + 2`, `ℓ + N ≠ 0`, let `F` be an irreducible finite-dimensional representation of `𝔰𝔩_N`
with the highest weight `μ`, `ν' = −μ ∘ rev`, and let `ν` be a dominant weight.  For the complex
`V^ℓ(F) ⊗ (bc)^{N(N−1)/2}` of the reduction of the Weyl module with the label `ν`
(`Examples.DSSlnWeylReduction`):

* **the cohomology is concentrated in ghost number zero** (`DSSln.weylCx_concentrated`);
* **the character of the reduction** is that with the two labels `ν` and `ν'`: the grading operator
  (`DSSln.weylDegree`), the sum of the energy and of the value of a coweight, is diagonalizable on
  the reduction with the eigenvalues `h + m`, `m ∈ ℕ`, and

    `∑_m dim(m) q^m = ∑_τ sgn(τ) q^{(ν + ρ, ν' + ρ − τ(ν' + ρ))} / ∏_{j ≥ 1} (1 − q^j)^{N−1}`

  (`DSSln.weylReduction_character`).  The right hand side is symmetric in the two labels
  (`Miura.twoLabelCount_comm`).  It is also the product of the character of the degenerate module
  `T_ν` at `α = 0` and of the character of `F`, graded by `ν + ρ` (`Miura.sum_degenerate_eq`); for
  `ν = 0`, the product of the character of `W_N` and of the character of `F`, graded by the height.

There is no condition on the level except `ℓ + N ≠ 0`.

The statements are those of `Examples.DSSlnInducedVanishing` for the Weyl module.

## Main declarations

* `DSSln.repCasimir_highest` — the Casimir operator on an irreducible representation.
* **`DSSln.weylCx_concentrated`**.
* `DSSln.weylDegree`, `DSSln.weylWeight`, **`DSSln.weylReduction_character`**.

## References
* V. Kac and M. Wakimoto, *Quantum reduction and representation theory of superconformal algebras*,
  Adv. Math. 185 (2004) 400–458, arXiv:math-ph/0304011, Theorem 6.2, for `ν = 0`.
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536, Theorem 2.1 and formula (4.19).
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura WeakModule TypeAWeyl
open scoped TensorProduct
open Module (End finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {μ : Fin (n + 2) → ℤ} {φ : F}
  (hφ : IsHighestVector σ μ φ)

include hφ in
/-- **The Casimir operator on a highest weight vector** of a representation of `𝔰𝔩_N`. -/
theorem repCasimir_highest : repCasimir (slD n) σ φ = (casValue μ : ℂ) • φ := by
  have hn : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := Action.cas_of_highest hφ.isHighest.diag hφ.isHighest.upper
  have h0 : ∑ i, (repAction σ).E i i φ = 0 := by
    have h : σ (∑ i, axis i) φ = 0 := by rw [axis_sum, map_zero, LinearMap.zero_apply]
    rwa [map_sum, LinearMap.sum_apply] at h
  rw [Action.shift_cas, h0, smul_zero, add_zero] at h1
  rw [casimir_eq_cas, eq_sub_of_add_eq h1, ← sub_smul]
  congr 1
  rw [casValue, mean]
  push_cast
  field_simp

variable [FiniteDimensional ℂ F] (hE : (repAction σ).Irreducible)

/-- **The cohomology of the complex of a Weyl module is concentrated in ghost number zero**, at
every level `ℓ ≠ −N` and for the character shifted by any natural numbers `f_r`: a closed vector of
the complex of a ghost number `g ≠ 0` is exact. -/
theorem weylCx_concentrated (f : Fin (n + 2) → ℕ) : (weylCx n ℓ hℓ hE).Concentrated f := by
  obtain ⟨μ, φ, hφ⟩ := exists_isHighestVector hE
  obtain ⟨J, _, b, δ, η, j₀, -, HB, -⟩ :=
    exists_weylWeights n ℓ hℓ (exists_repCasimir σ hE).choose_spec hE hφ
  exact (HB f).concentrated (dsData_free n ℓ hℓ) (dsData_stress n ℓ hℓ)

/-- The grading operator of the reduction of a Weyl module: the energy plus the value of the
coweight that the differential preserves. -/
def weylDegree (ν : Fin (n + 2) → ℤ) : End ℂ (WeylReduction n ℓ hℓ hE ν) :=
  (weylCx n ℓ hℓ hE).degX (charModes ν) (dsData_free n ℓ hℓ) (dsData_stress n ℓ hℓ)

/-- **The lowest eigenvalue of the grading operator**, for the highest weight `μ` and the label
`ν`. -/
def weylWeight (ℓ : ℂ) (ν μ : Fin (n + 2) → ℤ) : ℂ :=
  (2 * (ℓ + (slD n).h))⁻¹ * (casValue μ : ℂ) + weylFlow (charModes ν) μ

include hφ in
/-- The lowest eigenvalue, in terms of the value of the Casimir operator that defines the
complex. -/
theorem weylWeight_eq (ν : Fin (n + 2) → ℤ) :
    (2 * (ℓ + (slD n).h))⁻¹ * (exists_repCasimir σ hE).choose + weylFlow (charModes ν) μ =
      weylWeight n ℓ ν μ := by
  have h1 := (exists_repCasimir σ hE).choose_spec φ
  rw [repCasimir_highest n hφ, ← sub_eq_zero, ← sub_smul] at h1
  rw [weylWeight, sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hφ.ne_zero)]

include hφ in
/-- **The character of the reduction of a Weyl module** with a dominant label `ν`, at every level
`ℓ ≠ −N`.  The grading operator is diagonalizable with the eigenvalues `h + m`, `m ∈ ℕ`, the
eigenspaces are finite-dimensional, and their dimensions are the coefficients of the character with
the two labels `ν` and `ν' = −μ ∘ rev`. -/
theorem weylReduction_character {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    ⨆ m : ℕ, End.eigenspace (weylDegree n ℓ hℓ hE ν) (weylWeight n ℓ ν μ + (m : ℂ)) = ⊤ ∧
    ∀ m : ℕ, Module.Finite ℂ (End.eigenspace (weylDegree n ℓ hℓ hE ν)
        (weylWeight n ℓ ν μ + (m : ℂ))) ∧
      (finrank ℂ (End.eigenspace (weylDegree n ℓ hℓ hE ν) (weylWeight n ℓ ν μ + (m : ℂ))) : ℤ) =
        twoLabelCount (labelWeight ν) (labelWeight (dualWeight μ)) m := by
  obtain ⟨J, _, b, δ, η, j₀, -, HB, -, -, hsum, hle, hcount, -⟩ :=
    exists_weylWeights n ℓ hℓ (exists_repCasimir σ hE).choose_spec hE hφ
  have h := (HB (charModes ν)).character (dsData_free n ℓ hℓ) (dsData_stress n ℓ hℓ)
  rw [← weylWeight_eq n ℓ hφ hE]
  exact ⟨h.1, fun m => ⟨(h.2 m).1, (congrArg Nat.cast (h.2 m).2).trans
    (card_closedDeg hE hφ hν hsum hle hcount m)⟩⟩

end

end VOA.DSSln
