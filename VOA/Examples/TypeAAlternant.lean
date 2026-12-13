/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# The type A alternant for charged sectors

Use twice the conformal weight as exponent. The determinant sums the
signed Weyl shifts of the charge vector (m,...,m). The oscillator
denominators are independent of the permutation.
-/

namespace VOA.TypeAAlternant
open Finset Matrix

variable {K : Type*} [Field K] (q : K) (hq : q ≠ 0)

def shifted (n : ℕ) (m : ℤ) : Matrix (Fin n) (Fin n) K :=
  of fun i j => q ^ ((m + i.val - j.val) ^ 2 : ℤ)

include hq in
private theorem factor (n : ℕ) (m : ℤ) :
    (shifted q n m).det =
      (∏ i : Fin n, q ^ ((m + i.val) ^ 2 : ℤ)) *
      ((∏ j : Fin n, q ^ ((j.val : ℤ) ^ 2 - 2 * m * j.val)) *
        (vandermonde (fun i : Fin n => q ^ (-2 * (i.val : ℤ)))).det) := by
  rw [← det_mul_row, ← det_mul_column]
  congr 1
  ext i j
  simp only [shifted, of_apply, vandermonde_apply]
  rw [← zpow_natCast (q ^ _), ← zpow_mul, ← zpow_add₀ hq, ← zpow_add₀ hq]
  congr 1
  ring

private theorem reverse_prod {n : ℕ} (j : Fin n) (f : ℕ → K) :
    ∏ i ∈ Iio j, f (j.val - i.val) = ∏ r ∈ range j.val, f (r + 1) := by
  refine prod_bij (fun i _ => j.val - i.val - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range]
    rw [mem_Iio] at hi
    omega
  · intro i hi a ha e
    rw [mem_Iio] at hi ha
    omega
  · intro r hr
    rw [mem_range] at hr
    exact ⟨⟨j.val - r - 1, by omega⟩, mem_Iio.mpr (by simp [Fin.lt_def]; omega), by simp; omega⟩
  · intro i hi
    rw [mem_Iio] at hi
    congr 1
    omega

include hq in
private theorem differences {n : ℕ} (j : Fin n) :
    ∏ i ∈ Iio j, (q ^ (-2 * (j.val : ℤ)) - q ^ (-2 * (i.val : ℤ))) =
      q ^ (-2 * (j.val : ℤ) ^ 2) *
        ∏ r ∈ range j.val, (1 - q ^ (2 * (r + 1))) := by
  have eq (i : Fin n) (hi : i ∈ Iio j) :
      q ^ (-2 * (j.val : ℤ)) - q ^ (-2 * (i.val : ℤ)) =
        q ^ (-2 * (j.val : ℤ)) * (1 - q ^ (2 * (j.val - i.val))) := by
    rw [mem_Iio, Fin.lt_def] at hi
    rw [mul_sub, mul_one, ← zpow_natCast, ← zpow_add₀ hq]
    push_cast [Nat.cast_sub hi.le]
    congr 2
    ring
  rw [prod_congr rfl eq, prod_mul_distrib, prod_const, Fin.card_Iio,
    ← zpow_natCast, ← zpow_mul, reverse_prod j (fun r => 1 - q ^ (2 * r))]
  congr 2
  ring

include hq in
/-- Finite Weyl numerator for any number of species and any common
integral charge. The j-th tower loses precisely the modes 1 through j. -/
theorem det_shifted (n : ℕ) (m : ℤ) :
    (shifted q n m).det = q ^ ((n : ℤ) * m ^ 2) *
      ∏ j : Fin n, ∏ r ∈ range j.val, (1 - q ^ (2 * (r + 1))) := by
  rw [factor q hq, det_vandermonde, prod_comm' (s' := Iio)
    (t' := (univ : Finset (Fin n))) (by intros; simp)]
  simp_rw [differences q hq]
  rw [← prod_mul_distrib, ← prod_mul_distrib,
    show q ^ ((n : ℤ) * m ^ 2) = ∏ _ : Fin n, q ^ (m ^ 2) by
      rw [prod_const, card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul, mul_comm],
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ hq, ← zpow_add₀ hq]
  congr 2
  ring

include hq in
/-- Clear denominators in the character comparison at any common oscillator
cutoff at least n. The numerator leaves one tower at each spin 1 through n.
Removing the charge oscillator leaves spins 2 through n. -/
theorem tower_product (n cutoff : ℕ) (hc : n ≤ cutoff) (m : ℤ) :
    (shifted q n m).det *
      (∏ j : Fin n, ∏ r ∈ Ico j.val cutoff, (1 - q ^ (2 * (r + 1)))) =
      q ^ ((n : ℤ) * m ^ 2) * (∏ r ∈ range cutoff, (1 - q ^ (2 * (r + 1)))) ^ n := by
  rw [det_shifted q hq, mul_assoc, ← prod_mul_distrib]
  have e (j : Fin n) := Finset.prod_range_mul_prod_Ico
    (fun r => 1 - q ^ (2 * (r + 1))) (j.isLt.le.trans hc)
  simp_rw [e]
  rw [prod_const, card_univ, Fintype.card_fin]

end VOA.TypeAAlternant
