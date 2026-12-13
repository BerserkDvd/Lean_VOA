/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Commutative.TriangularJets
import VOA.Commutative.PowerSumJets
import VOA.Examples.MatrixTraceTensor

/-!
# Diagonal series for a shifted trace recursion

The mixed power sums allow recovery of the ordinary power sums, one
power at a time, using only sums, products and scalar multiples.
-/

namespace VOA.AffineGeneral.MatrixCurrent.TraceSeries
open SeriesGenerators
noncomputable section

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]
  (k : ℂ) (j : ι → PowerSeries R)
local notation "N" => (Fintype.card ι : ℂ)
local notation "Z" => fun r : ℕ => (r : ℂ) * (k + N)

/-- Diagonal entries after a multiplication and an inverse shift. -/
def entry : ℕ → ι → PowerSeries R
  | 0, _ => 1
  | r+1, i =>
    -((Z) (r+1) - N)⁻¹ •
      (j i * entry r i - ((Z) (r+1))⁻¹ • ∑ l, j l * entry r l)

def mixed (r d : ℕ) : PowerSeries R := ∑ i, j i ^ d * entry k j r i

def normalized (r : ℕ) : PowerSeries R := N⁻¹ • mixed k j r 0

theorem mixed_zero (d : ℕ) : mixed k j 0 d = ∑ i, j i ^ d := by
  simp [mixed, entry]

theorem mixed_succ (r d : ℕ) :
    mixed k j (r+1) d = -((Z) (r+1) - N)⁻¹ •
      (mixed k j r (d+1) - ((Z) (r+1))⁻¹ • (mixed k j 0 d * mixed k j r 1)) := by
  rw [mixed_zero]
  simp only [mixed, entry, pow_zero, one_mul, pow_succ, mul_smul_comm, mul_sub,
    Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_mul, mul_assoc]

variable (hk : Regular ι k)

include hk in
theorem recover (r d : ℕ) :
    mixed k j r (d+1) =
      -((Z) (r+1) - N) • mixed k j (r+1) d +
        ((Z) (r+1))⁻¹ • (mixed k j 0 d * mixed k j r 1) := by
  rw [mixed_succ, neg_smul, neg_smul, smul_neg, neg_neg,
    smul_inv_smul₀ (hk (r+1) (by omega)).2, sub_add_cancel]

include hk in
theorem recover_one (r : ℕ) :
    mixed k j r 1 = -((Z) (r+1)) • mixed k j (r+1) 0 := by
  have e := recover k j hk r 0
  rw [mixed_zero, show ∑ i, j i ^ 0 = N • (1 : PowerSeries R) by
    simp [Nat.cast_smul_eq_nsmul], smul_mul_assoc, one_mul, smul_smul] at e
  let z := (Z) (r+1)
  have h := hk (r+1) (by omega)
  have hz : z ≠ 0 := h.1
  have hn : z - N ≠ 0 := h.2
  apply (smul_right_injective (PowerSeries R) (mul_ne_zero (inv_ne_zero hz) hn))
  change (z⁻¹ * (z - N)) • mixed k j r 1 = (z⁻¹ * (z - N)) • -z • mixed k j (r+1) 0
  rw [mul_sub, inv_mul_cancel₀ hz, sub_smul, one_smul, sub_eq_iff_eq_add.mpr e, smul_smul]
  congr 1
  field_simp
  ring

include hk in
theorem recover_powers [Nonempty ι] (hj : ∑ i, j i = 0)
    {B : Subalgebra ℂ R} {n m : ℕ}
    (h : ∀ i : Fin n, Through B m (normalized k j (i.val+2))) (i : Fin n) :
    Through B m (∑ l, j l ^ (i.val+2)) := by
  have start (r : ℕ) (hr : r+1 ≤ n+1) : Through B m (mixed k j r 1) := by
    cases r with
    | zero =>
      rw [mixed_zero]
      simp only [pow_one, hj]
      intro a _
      rw [map_zero]
      exact B.zero_mem
    | succ r =>
      have hn : N ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hz := (h ⟨r, by omega⟩).smul N
      rw [normalized, smul_inv_smul₀ hn] at hz
      rw [recover_one k j hk]
      exact hz.smul _
  have step (d r : ℕ) (hr : r+d+1 ≤ n+1) : Through B m (mixed k j r (d+1)) := by
    induction d generalizing r with
    | zero => exact start r hr
    | succ d ih =>
      rw [recover k j hk r (d+1)]
      exact ((ih (r+1) (by omega)).smul _).add
        (((ih 0 (by omega)).mul (start r (by omega))).smul _)
  rw [← mixed_zero k]
  exact step (i.val+1) 0 (by omega)

open PowerSumJets

/-- The universal traceless diagonal. -/
def diagonal (ι : Type*) [Fintype ι] (i : ι) :
    PowerSeries (MvPolynomial (ι × ℕ) ℂ) := jet (Fintype.card ι : ℂ)⁻¹ i

theorem diagonal_sum [Nonempty ι] : ∑ i, diagonal ι i = 0 := by
  have hn : N ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext r : 1
  simp only [diagonal, jet, map_sum, PowerSeries.coeff_mk, coord, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hn,
    sub_self, map_zero]

theorem independent (n : ℕ) (h : Regular (Fin (n + 2)) k) :
    AlgebraicIndependent ℂ (fun p : Fin (n + 1) × ℕ => PowerSeries.coeff p.2
      (normalized k (diagonal (Fin (n + 2))) (p.1.val+2))) := by
  refine SeriesGenerators.independent (K := ℂ)
    (fun i : Fin (n + 1) => normalized k (diagonal (Fin (n + 2))) (i.val+2))
    (fun i : Fin (n + 1) =>
    ∑ l, diagonal (Fin (n + 2)) l ^ (i.val+2)) ?_ ?_
  · simpa only [family, one_smul, powers, diagonal] using
      centered (n + 1) (Fintype.card (Fin (n + 2)) : ℂ)⁻¹ (fun _ => 1) (fun _ => one_ne_zero)
  intro B m hx i
  exact recover_powers k (diagonal (Fin (n + 2))) h (diagonal_sum (ι := Fin (n + 2))) hx i

end
end VOA.AffineGeneral.MatrixCurrent.TraceSeries
