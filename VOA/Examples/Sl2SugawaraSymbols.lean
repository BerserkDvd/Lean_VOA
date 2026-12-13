/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.AffineSl2VOA
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Independence of the quadratic sl₂ current polynomials

The coefficient of order n of the quadratic Casimir of three power
series corresponds to the two-creation part at mode index -(n+2).
A polynomial section sets the raising series to 1 and the Cartan
series to 0. The lowering series then recovers arbitrary coefficients.
This calculation takes place entirely in the commutative polynomial ring.
-/

namespace VOA.Sl2Sugawara

open MvPolynomial AffineVOA

noncomputable section

/-- The index (i,r) represents the current of colour i at mode -(r+1). -/
def quadraticCoeff (n : ℕ) : MvPolynomial (Fin 3 × ℕ) ℂ :=
  ∑ p ∈ Finset.antidiagonal n, ∑ i : Fin 3, ∑ j : Fin 3,
    kappaInv i j • (X (i, p.1) * X (j, p.2))

private def sectionValue (b : ℂ) (p : Fin 3 × ℕ) : MvPolynomial ℕ ℂ :=
  if p.1 = 0 then if p.2 = 0 then 1 else 0
  else if p.1 = 1 then b • X p.2 else 0

private theorem section_eval (b : ℂ) (n : ℕ) :
    aeval (sectionValue b) (quadraticCoeff n) = (2 * b) • X n := by
  simp only [quadraticCoeff, map_sum, map_smul, map_mul, aeval_X]
  simp only [kappaInv, one_div, sectionValue, Fin.isValue, mul_ite, mul_one, mul_zero,
    Algebra.mul_smul_comm, ite_mul, one_mul, zero_mul, Algebra.smul_mul_assoc, smul_ite,
    smul_zero, Fin.sum_univ_three, ↓reduceIte, one_ne_zero, Fin.reduceEq, add_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, zero_smul, ite_self, one_smul, zero_add,
    Finset.sum_const_zero]
  have h₁ : (∑ p ∈ Finset.antidiagonal n,
      (if p.1 = 0 then b • X p.2 else (0 : MvPolynomial ℕ ℂ))) = b • X n := by
    rw [Finset.sum_eq_single_of_mem (0,n) (by simp)]
    · simp
    · rintro ⟨i,j⟩ h hne
      simp only [Finset.mem_antidiagonal] at h
      have hi : i ≠ 0 := fun hi => hne (Prod.ext hi (by simpa [hi] using h))
      simp [hi]
  have h₂ : (∑ p ∈ Finset.antidiagonal n,
      (if p.2 = 0 then b • X p.1 else (0 : MvPolynomial ℕ ℂ))) = b • X n := by
    rw [Finset.sum_eq_single_of_mem (n,0) (by simp)]
    · simp
    · rintro ⟨i,j⟩ h hne
      simp only [Finset.mem_antidiagonal] at h
      have hj : j ≠ 0 := fun hj => hne (Prod.ext (by simpa [hj] using h) hj)
      simp [hj]
  rw [h₁, h₂, two_mul, add_smul]

/-- Independence at every nonzero common normalization. -/
theorem quadraticCoeff_independent {a : ℂ} (ha : a ≠ 0) :
    AlgebraicIndependent ℂ (fun n => a • quadraticCoeff n) := by
  let f : MvPolynomial (Fin 3 × ℕ) ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ :=
    aeval (sectionValue (2 * a)⁻¹)
  apply AlgebraicIndependent.of_comp f
  have e : f ∘ (fun n => a • quadraticCoeff n) = X := by
    funext n
    rw [Function.comp_apply, map_smul]
    unfold f
    rw [section_eval, smul_smul, show a * (2 * (2 * a)⁻¹) = 1 by field_simp, one_smul]
  rw [e]
  exact algebraicIndependent_X ℕ ℂ

/-- The first-factor coefficient in the difference of Sugawara states
is nonzero whenever the first and diagonal levels are noncritical. -/
theorem diagonal_coeff_independent (k : ℂ) (hk : k + 2 ≠ 0) (hd : k + 3 ≠ 0) :
    AlgebraicIndependent ℂ (fun n =>
      ((2 * (k + 2))⁻¹ - (2 * (k + 3))⁻¹) • quadraticCoeff n) := by
  apply quadraticCoeff_independent
  rw [show (2 * (k + 2))⁻¹ - (2 * (k + 3))⁻¹ =
    (2 * (k + 2) * (k + 3))⁻¹ by field_simp; ring]
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk) hd)

end
end VOA.Sl2Sugawara
