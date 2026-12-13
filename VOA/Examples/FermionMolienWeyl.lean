/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Commutative.ChargedFermion
import VOA.Commutative.OscillatorTowers
import VOA.Commutative.TypeAMolienWeyl
import VOA.Examples.TypeAAlternant

/-!
# All-weight type A fermionic Molien–Weyl series

With exponents twice the weight, the equal-charge extraction for n complex
fermions at charge nm is a shift by nm² of the oscillator towers starting at
weights 1 through n. Removing the common charge oscillator leaves weights
2 through n. The result uses formal power series throughout.
-/

namespace VOA.ChargedFermion

open PowerSeries QSeries QSeries.JTP TypeAMolienWeyl OscillatorTowers
open Finset Matrix
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The type A determinant over a domain, with natural exponents.
Pass to the fraction field only for the Vandermonde factorization. -/
theorem det_squares (q : R) (hq : q ≠ 0) (n : ℕ) (m : ℤ) :
    toeplitz (fun j => q ^ (j.natAbs ^ 2)) n m =
      q ^ (n * m.natAbs ^ 2) * ∏ i : Fin n, qFactorial (q ^ 2) i.val := by
  let K := FractionRing R
  let f := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  have hq' : f q ≠ 0 := fun h => hq (hf (h.trans (map_zero f).symm))
  have he (a : ℤ) : f q ^ (a.natAbs ^ 2) = f q ^ (a ^ 2 : ℤ) := by
    rw [← zpow_natCast]
    push_cast
    rw [sq_abs]
  apply hf
  rw [toeplitz, RingHom.map_det, map_mul, map_pow, map_prod]
  have e : f.mapMatrix (Matrix.of fun i j : Fin n =>
      q ^ ((m + i.val - j.val : ℤ).natAbs ^ 2)) = TypeAAlternant.shifted (f q) n m := by
    apply Matrix.ext
    intro i j
    change f (q ^ ((m + i.val - j.val : ℤ).natAbs ^ 2)) =
      f q ^ ((m + i.val - j.val : ℤ) ^ 2)
    rw [map_pow, he]
  rw [e, TypeAAlternant.det_shifted _ hq']
  congr 1
  · rw [← zpow_natCast (f q) (n * _)]
    push_cast
    rw [sq_abs]
  · refine prod_congr rfl fun i _ => ?_
    rw [qFactorial_eq_prod, map_prod]
    exact prod_congr rfl fun j _ => by rw [map_sub, map_one, map_pow, map_pow, pow_mul]

/-- Normalized Molien–Weyl extraction at equal individual charge m. -/
def molien (n : ℕ) (m : ℤ) : PowerSeries R := toeplitz character n m

omit [IsDomain R] in
/-- Equivalent formulation with the full Weyl polynomial in the torus variables. -/
theorem molien_density (n : ℕ) (m : ℤ) :
    extract (character (R := R)) m (density n) = (n.factorial : PowerSeries R) * molien n m :=
  extract_density _ _ _

/-- Every coefficient through degree 2b can already be computed by using
only the first b odd modes of each charged fermion. -/
theorem molien_stable (b n : ℕ) (m : ℤ) :
    AgreeTo (2 * b + 1) (toeplitz (sector b) n m : PowerSeries R) (molien n m) := by
  rw [molien, toeplitz, toeplitz, det_apply', det_apply']
  apply AgreeTo.finset_sum
  intro σ _
  exact (AgreeTo.finset_prod _ (fun i _ => sector_agrees b (m + (σ i).val - i.val))).mul_left _

theorem molien_eq (n : ℕ) (m : ℤ) :
    (molien n m : PowerSeries R) = X ^ (n * m.natAbs ^ 2) *
      expand 2 two_ne_zero (∏ i : Fin n, tower i.val) := by
  let S : PowerSeries R := expand 2 two_ne_zero reciprocalEuler
  let B := Matrix.of fun i j : Fin n => (X : PowerSeries R) ^
    ((m + i.val - j.val : ℤ).natAbs ^ 2)
  have h : molien n m = (S • B).det := by
    rw [molien, toeplitz]
    congr 1
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    exact character_eq (R := R) (m + i.val - j.val)
  have e : B.det = X ^ (n * m.natAbs ^ 2) *
      ∏ i : Fin n, qFactorial (X ^ 2) i.val :=
    det_squares _ X_ne_zero n m
  have hq (a : ℕ) :
      expand 2 two_ne_zero (qFactorial (X : PowerSeries R) a) = qFactorial (X ^ 2) a := by
    simp only [qFactorial_eq_prod, map_prod, map_sub, map_one, map_pow, expand_X]
  rw [h, Matrix.det_smul, Fintype.card_fin, e]
  simp only [tower, map_prod, map_mul, hq, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, map_pow, S]
  ring

/-- Cancel precisely the spin-one oscillator, leaving one tower for every
spin from two to n+1. -/
theorem remove_charge (n : ℕ) (m : ℤ) :
    evenEuler * (molien (n + 1) m : PowerSeries R) =
      X ^ ((n + 1) * m.natAbs ^ 2) *
        expand 2 two_ne_zero (∏ i : Fin n, tower (i.val + 1)) := by
  rw [molien_eq, Fin.prod_univ_succ, Fin.val_zero, tower_zero, map_mul,
    mul_left_comm, ← mul_assoc (evenEuler : PowerSeries R), evenEuler_mul_expand_reciprocalEuler,
    one_mul]
  rfl


/-- All sectors, with the shift and parity condition made explicit. -/
theorem coeff_molien (n : ℕ) (m : ℤ) (d : ℕ) :
    coeff d (molien n m : PowerSeries R) =
      if n * m.natAbs ^ 2 ≤ d ∧ 2 ∣ d - n * m.natAbs ^ 2 then
        (Nat.card (Parts (fun i : Fin n => i.val) ((d - n * m.natAbs ^ 2) / 2)) : R)
      else 0 := by
  rw [molien_eq, coeff_X_pow_mul', coeff_expand, coeff_product]
  split_ifs <;> simp_all

/-- Equal-charge coefficient after removing the common oscillator. -/
theorem coeff_remove_charge (n : ℕ) (m : ℤ) (d : ℕ) :
    coeff ((n + 1) * m.natAbs ^ 2 + 2 * d) (evenEuler * molien (n + 1) m : PowerSeries R) =
      (Nat.card (Parts (fun i : Fin n => i.val + 1) d) : R) := by
  rw [remove_charge, add_comm, coeff_X_pow_mul, coeff_expand_mul, coeff_product]

end
end VOA.ChargedFermion
