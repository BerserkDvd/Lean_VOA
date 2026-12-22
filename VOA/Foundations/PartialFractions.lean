/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Partial fractions of a product of two poles

For `x`, `y` and `x + y` nonzero in a field and `j s : ℕ`,

`x⁻¹ ^ (j + 1) * y⁻¹ ^ (s + 1)`
`  = ∑ t ≤ j, (s + t).choose t * x⁻¹ ^ (j - t + 1) * (x + y)⁻¹ ^ (s + t + 1)`
`  + ∑ p ≤ s, (j + p).choose j * (x + y)⁻¹ ^ (j + p + 1) * y⁻¹ ^ (s - p + 1)`.

This is `partial_fraction_master`.  With `x = a - b` and `y = b` it becomes
`partial_fraction_crossing`, which compares the poles of a genus-zero correlation function in the
order `(a, b)` with those in the order `(b, a)`; see `VOA.SphereCorrelators.CrossingIdentity`.
-/

open scoped BigOperators

namespace VOA

variable {K : Type*} [Field K]

private theorem sum_choose_add (j r : ℕ) :
    ∑ p ∈ Finset.range (r + 1), (j + p).choose j = (j + r + 1).choose (j + 1) := by
  simpa only [add_comm j] using Nat.sum_range_add_choose r j

private theorem inv_mul_inv_of_add_eq_one {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u + v = 1) : u⁻¹ * v⁻¹ = u⁻¹ + v⁻¹ := by
  calc
    u⁻¹ * v⁻¹ = (u + v) * (u⁻¹ * v⁻¹) := by rw [huv, one_mul]
    _ = u * u⁻¹ * v⁻¹ + u⁻¹ * (v * v⁻¹) := by ring
    _ = v⁻¹ + u⁻¹ := by rw [mul_inv_cancel₀ hu, mul_inv_cancel₀ hv, one_mul, mul_one]
    _ = u⁻¹ + v⁻¹ := add_comm _ _

/-- The case `u + v = 1`, `j = 0` of the partial-fraction identity:
`u⁻¹ * v⁻¹^(r + 1) = u⁻¹ + ∑_{q=0}^r v⁻¹^(r - q + 1)`. -/
theorem partial_fraction_unit_zero {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v = 1) (r : ℕ) :
    u⁻¹ * v⁻¹ ^ (r + 1) = u⁻¹ + ∑ q ∈ Finset.range (r + 1), v⁻¹ ^ (r - q + 1) := by
  induction r with
  | zero =>
    simp only [Nat.zero_add, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    exact inv_mul_inv_of_add_eq_one hu hv huv
  | succ r ih =>
    have hstep : u⁻¹ * v⁻¹ ^ (r + 1 + 1) = (u⁻¹ * v⁻¹ ^ (r + 1)) * v⁻¹ := by ring
    rw [hstep, ih, add_mul, inv_mul_inv_of_add_eq_one hu hv huv, add_assoc]
    congr 1
    rw [Finset.sum_mul, Finset.sum_range_succ (fun q => v⁻¹ ^ (r + 1 - q + 1)) (r + 1)]
    have hlast : r + 1 - (r + 1) + 1 = 1 := by omega
    rw [hlast, pow_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq' : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hexp : r + 1 - q + 1 = (r - q + 1) + 1 := by omega
    rw [hexp]
    ring

/-- The case `u + v = 1` of the partial-fraction identity:
`u⁻¹^(j+1) * v⁻¹^(s+1) = ∑_{t ≤ j} C(s+t, t) u⁻¹^(j-t+1) + ∑_{p ≤ s} C(j+p, j) v⁻¹^(s-p+1)`. -/
theorem partial_fraction_unit {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v = 1) (j s : ℕ) :
    u⁻¹ ^ (j + 1) * v⁻¹ ^ (s + 1) =
      (∑ t ∈ Finset.range (j + 1), (Nat.choose (s + t) t : K) * u⁻¹ ^ (j - t + 1)) +
      (∑ p ∈ Finset.range (s + 1), (Nat.choose (j + p) j : K) * v⁻¹ ^ (s - p + 1)) := by
  induction j with
  | zero =>
    simpa [Nat.choose_zero_right, Nat.choose_self] using partial_fraction_unit_zero hu hv huv s
  | succ j ih =>
    have hmul : u⁻¹ ^ (j + 1 + 1) * v⁻¹ ^ (s + 1) = u⁻¹ * (u⁻¹ ^ (j + 1) * v⁻¹ ^ (s + 1)) := by
      ring
    rw [hmul, ih, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsec :
        ∑ p ∈ Finset.range (s + 1), u⁻¹ * ((Nat.choose (j + p) j : K) * v⁻¹ ^ (s - p + 1)) =
        (∑ p ∈ Finset.range (s + 1), (Nat.choose (j + p) j : K)) * u⁻¹ +
        ∑ p ∈ Finset.range (s + 1),
          ∑ q ∈ Finset.range (s - p + 1), (Nat.choose (j + p) j : K) * v⁻¹ ^ (s - p - q + 1) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hp : u⁻¹ * ((Nat.choose (j + p) j : K) * v⁻¹ ^ (s - p + 1)) =
          (Nat.choose (j + p) j : K) * (u⁻¹ * v⁻¹ ^ (s - p + 1)) := by ring
      rw [hp, partial_fraction_unit_zero hu hv huv (s - p), mul_add, Finset.mul_sum]
    rw [hsec, ← add_assoc]
    congr 1
    · rw [Finset.sum_range_succ (fun t => (Nat.choose (s + t) t : K) * u⁻¹ ^ (j + 1 - t + 1))
        (j + 1)]
      congr 1
      · refine Finset.sum_congr rfl (fun t ht => ?_)
        have ht' : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hexp : j + 1 - t + 1 = (j - t + 1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · have hlast : j + 1 - (j + 1) + 1 = 1 := by omega
        rw [hlast, pow_one]
        have hch : Nat.choose (s + (j + 1)) (j + 1) = Nat.choose (j + s + 1) (j + 1) := by
          congr 1; omega
        rw [hch, ← sum_choose_add j s, Nat.cast_sum]
    · have hreidx :
          ∑ p ∈ Finset.range (s + 1),
            ∑ q ∈ Finset.range (s - p + 1), (Nat.choose (j + p) j : K) * v⁻¹ ^ (s - p - q + 1) =
          ∑ k ∈ Finset.range (s + 1),
            (∑ p ∈ Finset.range (k + 1), (Nat.choose (j + p) j : K)) * v⁻¹ ^ (s - k + 1) := by
        have h1 :
            ∑ p ∈ Finset.range (s + 1),
              ∑ q ∈ Finset.range (s - p + 1),
                (Nat.choose (j + p) j : K) * v⁻¹ ^ (s - p - q + 1) =
            ∑ p ∈ Finset.range (s + 1),
              ∑ k ∈ (Finset.range (s + 1)).filter (fun k => p ≤ k),
                (Nat.choose (j + p) j : K) * v⁻¹ ^ (s - k + 1) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hp' : p ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          refine Finset.sum_bij (fun q _ => p + q) ?_ ?_ ?_ ?_
          · intro q hq
            have hq' : q ≤ s - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          · intro q₁ _ q₂ _ h; omega
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkr, hpk⟩
            have hk' : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
            exact ⟨k - p, Finset.mem_range.mpr (by omega), by omega⟩
          · intro q _
            have hs : s - (p + q) = s - p - q := by omega
            rw [hs]
        rw [h1]
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Finset.sum_filter, Finset.sum_mul]
        have hfilt : (Finset.range (s + 1)).filter (fun p => p ≤ k) = Finset.range (k + 1) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt]
      rw [hreidx]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Nat.cast_sum, sum_choose_add j k]
      have hch : Nat.choose (j + k + 1) (j + 1) = Nat.choose (j + 1 + k) (j + 1) := by
        congr 1; omega
      rw [hch]

private theorem div_inv_pow_mul_inv_pow {a w : K} (hw : w ≠ 0) (m n : ℕ) :
    (a / w)⁻¹ ^ m * w⁻¹ ^ (m + n) = a⁻¹ ^ m * w⁻¹ ^ n := by
  rw [inv_div, div_pow, div_eq_mul_inv, pow_add, inv_pow w m]
  calc
    w ^ m * (a ^ m)⁻¹ * ((w ^ m)⁻¹ * w⁻¹ ^ n)
      = (w ^ m * (w ^ m)⁻¹) * (a ^ m)⁻¹ * w⁻¹ ^ n := by ring
    _ = a⁻¹ ^ m * w⁻¹ ^ n := by
      rw [mul_inv_cancel₀ (pow_ne_zero m hw), one_mul, ← inv_pow]

/-- **The partial-fraction identity** for nonzero `x`, `y`, `x + y` in a field:
`x⁻¹^(j+1) * y⁻¹^(s+1) = ∑_{t ≤ j} C(s+t, t) x⁻¹^(j-t+1) (x+y)⁻¹^(s+t+1)`
                      `+ ∑_{p ≤ s} C(j+p, j) (x+y)⁻¹^(j+p+1) y⁻¹^(s-p+1)`. -/
theorem partial_fraction_master {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) (j s : ℕ) :
    x⁻¹ ^ (j + 1) * y⁻¹ ^ (s + 1) =
      (∑ t ∈ Finset.range (j + 1),
        (Nat.choose (s + t) t : K) * x⁻¹ ^ (j - t + 1) * (x + y)⁻¹ ^ (s + t + 1)) +
      (∑ p ∈ Finset.range (s + 1),
        (Nat.choose (j + p) j : K) * (x + y)⁻¹ ^ (j + p + 1) * y⁻¹ ^ (s - p + 1)) := by
  set w := x + y
  have hw : w ≠ 0 := hxy
  have hu : x / w ≠ 0 := div_ne_zero hx hw
  have hv : y / w ≠ 0 := div_ne_zero hy hw
  have huv : x / w + y / w = 1 := by
    rw [← add_div, div_self hw]
  have hunit := partial_fraction_unit hu hv huv j s
  have hscale := congrArg (fun z => z * w⁻¹ ^ (j + s + 2)) hunit
  have hL : (x / w)⁻¹ ^ (j + 1) * (y / w)⁻¹ ^ (s + 1) * w⁻¹ ^ (j + s + 2) =
      x⁻¹ ^ (j + 1) * y⁻¹ ^ (s + 1) := by
    have hpow : j + s + 2 = (j + 1) + (s + 1) := by omega
    rw [hpow, pow_add (w⁻¹) (j + 1) (s + 1)]
    calc
      (x / w)⁻¹ ^ (j + 1) * (y / w)⁻¹ ^ (s + 1) * (w⁻¹ ^ (j + 1) * w⁻¹ ^ (s + 1))
        = ((x / w)⁻¹ ^ (j + 1) * w⁻¹ ^ ((j + 1) + 0)) *
          ((y / w)⁻¹ ^ (s + 1) * w⁻¹ ^ ((s + 1) + 0)) := by simp; ring
      _ = x⁻¹ ^ (j + 1) * y⁻¹ ^ (s + 1) := by
        rw [div_inv_pow_mul_inv_pow hw, div_inv_pow_mul_inv_pow hw, pow_zero, mul_one, mul_one]
  rw [hL, add_mul, Finset.sum_mul, Finset.sum_mul] at hscale
  rw [hscale]
  congr 1
  · refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht' : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hexp : j + s + 2 = (j - t + 1) + (s + t + 1) := by omega
    rw [hexp, mul_assoc, div_inv_pow_mul_inv_pow hw, mul_assoc]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' : p ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hexp : j + s + 2 = (s - p + 1) + (j + p + 1) := by omega
    rw [hexp, mul_assoc, div_inv_pow_mul_inv_pow hw]
    ring

/-- The partial-fraction identity for `x = a - b`, `y = b`, `x + y = a`:
`(a - b)⁻¹^(j+1) b⁻¹^(s+1) - ∑_{t ≤ j} C(s+t, t) (a - b)⁻¹^(j-t+1) a⁻¹^(s+t+1)`
`= ∑_{p ≤ s} C(j+p, j) a⁻¹^(j+p+1) b⁻¹^(s-p+1)`. -/
theorem partial_fraction_crossing {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0)
    (j s : ℕ) :
    (a - b)⁻¹ ^ (j + 1) * b⁻¹ ^ (s + 1) -
      (∑ t ∈ Finset.range (j + 1),
        (Nat.choose (s + t) t : K) * (a - b)⁻¹ ^ (j - t + 1) * a⁻¹ ^ (s + t + 1)) =
      ∑ p ∈ Finset.range (s + 1),
        (Nat.choose (j + p) j : K) * a⁻¹ ^ (j + p + 1) * b⁻¹ ^ (s - p + 1) := by
  have h := partial_fraction_master hab hb (by simpa [sub_add_cancel] using ha) j s
  simp only [sub_add_cancel] at h
  exact sub_eq_of_eq_add' h

end VOA
