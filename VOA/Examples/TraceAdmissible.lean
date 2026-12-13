/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceSimplicity

/-!
# Admissible levels for the type A trace construction

Write N = n + 2 for the matrix size. At shifted level k + N = p/r,
with p and r coprime and p ≥ N, the labels are (p, p + r).
The normalized recursion is regular precisely when p > N.
-/

namespace VOA.AffineGeneral.MatrixCurrent.TraceFactor
noncomputable section

variable {n p r : ℕ}

theorem admissible_regular (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r)
    {k : ℂ} (hs : k + (↑(n + 2 : ℕ) : ℂ) = p / (r : ℂ)) :
    Regular (Fin (n + 2)) k := by
  intro d hd
  rw [Fintype.card_fin,hs]
  have hn : 0 < p := by omega
  have hz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨mul_ne_zero (by exact_mod_cast hd.ne') (div_ne_zero (by exact_mod_cast hn.ne') hz),
    sub_ne_zero.mpr ?_⟩
  intro h
  rw [← mul_div_assoc, div_eq_iff hz] at h
  have e : d * p = (n + 2)*r := by exact_mod_cast h
  have hm : p ∣ (n + 2)*r := e ▸ dvd_mul_left p d
  have hle := Nat.le_of_dvd (by omega : 0 < n + 2) (hc.dvd_of_dvd_mul_right hm)
  omega

/-- At p = N the normalized trace recursion has a zero denominator at step r. -/
theorem boundary_obstruction (hr : 0 < r) {k : ℂ}
    (hs : k + (↑(n + 2 : ℕ) : ℂ) = (↑(n + 2 : ℕ) : ℂ) / r) :
    ¬ Regular (Fin (n + 2)) k := by
  intro h
  have e := (h r hr).2
  rw [Fintype.card_fin,hs,mul_div_cancel₀ _ (by exact_mod_cast hr.ne'),sub_self] at e
  exact e rfl

/-- Shifted level p/r in the domain of the trace recursion. -/
def fractionalLevel (n p r : ℕ) (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    TraceLevel n := by
  let k := (p : ℂ) / r - (↑(n + 2 : ℕ) : ℂ)
  refine ⟨k, admissible_regular hp hr hc (sub_add_cancel _ _), ?_⟩
  rw [Fintype.card_fin, add_right_comm, sub_add_cancel]
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re,Complex.div_natCast_re,Complex.natCast_re,Complex.one_re,
    Complex.zero_re] at he
  have hn : 0 < p := by omega
  have hh : 0 < (p : ℝ) / r + 1 := by positivity
  exact hh.ne' he

/-- The two cosets, their full descent and the two tests for the null ideal. -/
theorem simple_fractional (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    let k := fractionalLevel n p r hp hr hc
    (universalFactor k).Free ∧ (simpleFactor k).Strong ∧
      (simpleFactor k).algebra.IsSimple ∧
      (universalFactor k).FullDescent (simpleFactor k) ∧ (universalFactor k).NullTests := by
  let k := fractionalLevel n p r hp hr hc
  have h : 0 < (k.val + 1 + (Fintype.card (Fin (n + 2)) : ℂ)).re := by
    have hn : 0 < p := by omega
    simp only [k,fractionalLevel,Fintype.card_fin]
    rw [add_right_comm, sub_add_cancel]
    simp only [Complex.add_re,Complex.div_natCast_re,Complex.natCast_re,Complex.one_re]
    positivity
  exact ⟨universal_basis k, simple_generation k, simple_coset k h,
    quotient k, universal_null_tests k h⟩

/-- The minimal series central charge of the coset with simple first factor. -/
theorem charge_fractional (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    let k := fractionalLevel n p r hp hr hc
    let N : ℂ := ↑(n + 2 : ℕ)
    (simpleFactor k).algebra.centralCharge =
      (N - 1) * (1 - N * (N + 1) * r^2 / ((p : ℂ) * (p + r))) := by
  let k := fractionalLevel n p r hp hr hc
  let N : ℂ := ↑(n + 2 : ℕ)
  have h : (simpleFactor k).algebra.centralCharge =
      (N - 1) * (1 - N * (N + 1) / ((k.val + N) * (k.val + 1 + N))) := by
    have h' := coset_charge (Fin (n + 2)) k.val (regular_shift k.property.1) k.property.2
    simp only [Fintype.card_fin] at h'
    exact h'
  refine h.trans ?_
  have hs : k.val + N = (p : ℂ) / r := sub_add_cancel _ _
  rw [add_right_comm k.val 1 N, hs]
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [div_add_one hn, div_mul_div_comm, div_div_eq_mul_div, pow_two]

end
end VOA.AffineGeneral.MatrixCurrent.TraceFactor
