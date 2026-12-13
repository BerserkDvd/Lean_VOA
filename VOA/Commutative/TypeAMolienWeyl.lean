/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic Molien–Weyl extraction for a product character

Pair a torus character with the Laurent polynomial Δ(z⁻¹)Δ(z) and take
the coefficient at the constant charge vector (m,…,m). For a product of
identical one-variable series the result is n! times a Toeplitz determinant.
Keeping the factorial on the right avoids division in the coefficient ring.
This is the constant-term calculation, independent of any representation.
-/

namespace VOA.TypeAMolienWeyl

open Finset Matrix Equiv
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Laurent polynomials in n charge variables. -/
abbrev Torus (R : Type*) [CommRing R] (n : ℕ) := AddMonoidAlgebra R (Fin n → ℤ)

/-- Extract the coefficient of charge (m,…,m) in a product of identical
one-species characters times a Laurent polynomial. Only finitely many
coefficients are needed, even if the series f has two infinite tails. -/
def extract (f : ℤ → R) (m : ℤ) : Torus R n →ₗ[R] R :=
  (Finsupp.linearCombination R (fun a : Fin n → ℤ => ∏ i, f (m - a i))).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem extract_single (f : ℤ → R) (m : ℤ) (a : Fin n → ℤ) (r : R) :
    extract f m (AddMonoidAlgebra.single a r) = r * ∏ i, f (m - a i) := by
  simp [extract, Finsupp.linearCombination_single]

/-- The alternant in the variables raised to the power c. -/
def delta (n : ℕ) (c : ℤ) : Torus R n :=
  (vandermonde (fun i : Fin n =>
    (AddMonoidAlgebra.single (Pi.single i c) 1 : Torus R n))).det

/-- The Weyl integration density with the normalization factor omitted. -/
def density (n : ℕ) : Torus R n := delta n 1 * delta n (-1)

theorem delta_eq (n : ℕ) (c : ℤ) :
    (delta n c : Torus R n) = ∑ σ : Perm (Fin n),
      AddMonoidAlgebra.single (fun i => ((σ i).val : ℤ) * c) ((Perm.sign σ : ℤ) : R) := by
  rw [delta, ← det_transpose, det_apply']
  refine sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, vandermonde_apply, AddMonoidAlgebra.single_pow, one_pow]
  rw [AddMonoidAlgebra.prod_single, prod_const_one, AddMonoidAlgebra.intCast_def,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  congr 1
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Normalized algebraic extraction, with no need to invert n!. -/
def toeplitz (f : ℤ → R) (n : ℕ) (m : ℤ) : R :=
  (Matrix.of fun i j : Fin n => f (m + i.val - j.val)).det

private theorem inner (f : ℤ → R) (m : ℤ) (τ : Perm (Fin n)) :
    ∑ σ : Perm (Fin n), ((Perm.sign τ : ℤ) : R) * ((Perm.sign σ : ℤ) : R) *
      (∏ i, f (m + (σ i).val - (τ i).val)) = toeplitz f n m := by
  rw [toeplitz, det_apply']
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  change _ = ((Perm.sign (σ * τ⁻¹) : ℤ) : R) * _
  rw [Perm.sign_mul, Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_comm
    ((Perm.sign σ : ℤ) : R)]
  congr 1
  exact Fintype.prod_equiv τ _ _ fun i => by simp

/-- The full two-alternant formula, including the Weyl group order. -/
theorem extract_density (f : ℤ → R) (n : ℕ) (m : ℤ) :
    extract f m (density n) = (n.factorial : R) * toeplitz f n m := by
  rw [density, delta_eq, delta_eq, Finset.sum_mul, map_sum]
  have h (τ : Perm (Fin n)) (i : Fin n) (σ : Perm (Fin n)) :
      m - ((τ i).val * (1 : ℤ) + (σ i).val * (-1 : ℤ)) = m + (σ i).val - (τ i).val := by
    ring
  simp only [Finset.mul_sum, map_sum, AddMonoidAlgebra.single_mul_single, extract_single,
    Pi.add_apply, h, inner, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

end
end VOA.TypeAMolienWeyl
