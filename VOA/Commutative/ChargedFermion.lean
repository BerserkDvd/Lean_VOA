/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.Algebra.Polynomial.Laurent
import VOA.Commutative.JacobiTripleGauss

/-!
# A charged complex fermion

The variable T marks charge. The exponent of q is twice the weight.
Each odd mode has two independent exterior factors of charges ±1. Applying
the homogeneous q-binomial theorem to the whole interval of modes gives
the fixed-charge character, including a uniform stabilization estimate.
-/

namespace VOA.ChargedFermion

open QSeries QSeries.JTP LaurentPolynomial Finset
noncomputable section

section Finite

variable {R : Type*} [CommRing R]

/-- Product of the two exterior characters for each of the first n modes. -/
def exterior (q : R) (n : ℕ) : R[T;T⁻¹] :=
  ∏ i ∈ range n, (1 + C q ^ (2 * i + 1) * T 1) * (1 + C q ^ (2 * i + 1) * T (-1))

private theorem low (x z w : R) (h : z * w = 1) (n : ℕ) :
    (∏ j ∈ range n, (x ^ (2 * n) + x * z * (x ^ 2) ^ j)) =
      x ^ (n ^ 2) * z ^ n * ∏ j ∈ range n, (1 + x ^ (2 * j + 1) * w) := by
  have es : ∑ j ∈ range n, (2 * j + 1) = n ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [← prod_range_reflect (fun j => 1 + x ^ (2 * j + 1) * w) n, ← es,
    ← prod_pow_eq_pow_sum, show z ^ n = ∏ _j ∈ range n, z by simp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have e : x ^ (2 * n) = x ^ (2 * j + 1) * x ^ (2 * (n - 1 - j) + 1) := by
    rw [← pow_add, show 2 * j + 1 + (2 * (n - 1 - j) + 1) = 2 * n by omega]
  rw [e, ← pow_mul, pow_succ x (2 * j)]
  linear_combination -(x ^ (2 * j) * x * x ^ (2 * (n - 1 - j) + 1)) * h

private theorem high (x z : R) (n : ℕ) :
    (∏ j ∈ range n, (x ^ (2 * n) + x * z * (x ^ 2) ^ (n + j))) =
      x ^ (2 * n * n) * ∏ j ∈ range n, (1 + x ^ (2 * j + 1) * z) := by
  rw [show x ^ (2 * n * n) = ∏ _j ∈ range n, x ^ (2 * n) by
    rw [prod_const, card_range, ← pow_mul], ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_add 2 n j, pow_add]
  ring

variable [IsDomain R]

private theorem centered (x z w : R) (hx : x ≠ 0) (h : z * w = 1) (n : ℕ) :
    (∏ i ∈ range n, (1 + x ^ (2 * i + 1) * z) * (1 + x ^ (2 * i + 1) * w)) =
      ∑ k ∈ range (2 * n + 1), x ^ (((k : ℤ) - n).natAbs ^ 2) *
        gaussian (x ^ 2) (2 * n) k * (z ^ k * w ^ n) := by
  have e := finite_qBinomial_homog (x ^ 2) (x ^ (2 * n)) (x * z) (2 * n)
  have hz : z ≠ 0 := left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (3 * n ^ 2) hx) (pow_ne_zero n hz))
  have p : x ^ (3 * n ^ 2) = x ^ (n ^ 2) * x ^ (2 * n * n) := by
    rw [← pow_add]; ring_nf
  calc
    _ = ∏ j ∈ range (2 * n), (x ^ (2 * n) + x * z * (x ^ 2) ^ j) := by
      rw [show range (2 * n) = range (n + n) by rw [two_mul], prod_range_add,
        low x z w h, high, prod_mul_distrib, p]
      ring
    _ = _ := by
      rw [e, Finset.mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ 2 * n := Nat.le_of_lt_succ (mem_range.mp hk)
      have hexp : 2 * k.choose 2 + k + 2 * n * (2 * n - k) =
          3 * n ^ 2 + ((k : ℤ) - n).natAbs ^ 2 := by
        have h1 := two_mul_choose_two_add k
        have h2 := Int.natAbs_sq ((k : ℤ) - n)
        zify [hk'] at h1 h2 ⊢
        nlinarith
      have hp : z ^ n * w ^ n = 1 := by rw [← mul_pow, h, one_pow]
      rw [weightedGaussian_eq, ← pow_mul, mul_pow, ← pow_mul]
      calc
        _ = x ^ (2 * k.choose 2 + k + 2 * n * (2 * n - k)) *
            gaussian (x ^ 2) (2 * n) k * z ^ k := by rw [pow_add, pow_add]; ring
        _ = _ := by
          rw [hexp, pow_add]
          linear_combination -(x ^ (3 * n ^ 2) * x ^ (((k : ℤ) - n).natAbs ^ 2) *
            gaussian (x ^ 2) (2 * n) k * z ^ k) * hp

/-- The charge j summand is a shifted Gaussian polynomial for a rectangle
of sides n+j and n-j. -/
theorem exterior_eq (q : R) (hq : q ≠ 0) (n : ℕ) :
    exterior q n = ∑ k ∈ range (2 * n + 1),
      C (q ^ (((k : ℤ) - n).natAbs ^ 2) * gaussian (q ^ 2) (2 * n) k) *
        T ((k : ℤ) - n) := by
  have hc : C q ≠ 0 := by
    intro he
    have h := congrArg (fun p : R[T;T⁻¹] => p.coeff 0) he
    exact hq (by simpa using h)
  rw [exterior, centered _ _ _ hc (by rw [← T_add]; simp)]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_gaussian, map_pow, T_pow, T_pow, ← T_add]
  simp [sub_eq_add_neg]

end Finite

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The charge m part of the exterior product at a finite mode cutoff. -/
def sector (n : ℕ) (m : ℤ) : PowerSeries R := (exterior (X : PowerSeries R) n).coeff m

/-- The coefficient of degree d uses only the first ⌈d/2⌉ odd modes. -/
def character (m : ℤ) : PowerSeries R :=
  mk fun d => coeff d (sector ((d + 1) / 2) m)

variable [IsDomain R]

theorem sector_eq (n : ℕ) (m : ℤ) :
    (sector n m : PowerSeries R) = if m.natAbs ≤ n then
      X ^ (m.natAbs ^ 2) * gaussian (X ^ 2) (2 * n) (m + n).toNat else 0 := by
  rw [sector, exterior_eq _ X_ne_zero, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  next hm =>
    rw [sum_eq_single_of_mem (m + n).toNat (mem_range.mpr (by omega))]
    · rw [show (((m + n).toNat : ℤ) - n) = m by omega, ite_eq_left rfl]
    · intro k _ hk
      exact ite_eq_right (by omega)
  next hm =>
    refine sum_eq_zero fun k hk => ite_eq_right ?_
    have := mem_range.mp hk
    omega

/-- The finite exterior product and the bosonic expression agree through
twice-weight 2n, simultaneously in every charge. -/
theorem sector_stable (n : ℕ) (m : ℤ) :
    AgreeTo (2 * n + 1) (sector n m : PowerSeries R)
      (X ^ (m.natAbs ^ 2) * expand 2 two_ne_zero reciprocalEuler) := by
  rw [sector_eq]
  split
  next hm =>
    let k := (m + n).toNat
    have h := (agreeTo_gaussian_reciprocalEuler (R := R) (2 * n) k
      (by unfold k; omega)).expand 2 two_ne_zero
    rw [expand_gaussian] at h
    apply (h.X_pow_mul (m.natAbs ^ 2)).mono
    have e : min k (2 * n - k) + m.natAbs = n := by unfold k; omega
    nlinarith [sq_nonneg ((m.natAbs : ℤ) - 1)]
  next hm =>
    apply AgreeTo.of_coeff
    intro d hd
    rw [map_zero, coeff_X_pow_mul', ite_eq_right]
    have h : n + 1 ≤ m.natAbs := by omega
    nlinarith

/-- Fixed-charge bosonization as an identity of formal characters. -/
theorem character_eq (m : ℤ) :
    (character m : PowerSeries R) =
      X ^ (m.natAbs ^ 2) * expand 2 two_ne_zero reciprocalEuler := by
  ext d
  rw [character, coeff_mk]
  exact (sector_stable ((d + 1) / 2) m).coeff_eq (by omega)

theorem sector_agrees (n : ℕ) (m : ℤ) :
    AgreeTo (2 * n + 1) (sector n m : PowerSeries R) (character m) := by
  rw [character_eq]
  exact sector_stable n m

end
end VOA.ChargedFermion
