/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Commutative.PolynomialDifferentials
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Algebraic independence of the jets of power sums

Coefficients of order m use no variables of higher order. On the
diagonal the Jacobian repeats a Vandermonde block. Subtracting the
mean removes the first power sum and one direction in every block.
-/

namespace VOA.PowerSumJets
open MvPolynomial
noncomputable section
variable {K I : Type*} [Field K]
local notation "P" => MvPolynomial (I × ℕ) K

/-- Coefficientwise polynomial differentiation. -/
def diff (i : I × ℕ) (g : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun r => pderiv i (PowerSeries.coeff r g)

theorem diff_mul (i : I × ℕ) (g h : PowerSeries P) :
    diff i (g*h) = diff i g * h + g * diff i h := by
  ext r : 1
  simp only [diff, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, pderiv_mul,
    Finset.sum_add_distrib, map_add]

theorem diff_pow (i : I × ℕ) (g : PowerSeries P) (d : ℕ) :
    diff i (g^(d+1)) = PowerSeries.C (↑(d+1 : ℕ) : P) * g^d * diff i g := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ _ (d+1), diff_mul, ih, Nat.cast_succ (d+1), map_add, map_one, pow_succ]
    ring

variable [Fintype I] [DecidableEq I]

/-- Subtract c times the sum in each jet order. -/
def coord (c : K) (i : I) (r : ℕ) : P :=
  X (i,r) - c • ∑ j : I, (X (j,r) : P)

def jet (c : K) (i : I) : PowerSeries P := PowerSeries.mk (coord c i)

theorem diff_jet (c : K) (i j : I) (n : ℕ) :
    diff (j,n) (jet c i) = PowerSeries.C ((if i = j then 1 else 0) - C c : P) *
      PowerSeries.X ^ n := by
  ext r : 1
  rw [PowerSeries.coeff_C_mul_X_pow]
  simp only [diff, jet, PowerSeries.coeff_mk, coord, map_sub, Derivation.map_smul,
    map_sum, pderiv_X, Pi.single_apply, Prod.mk.injEq]
  by_cases e : n = r
  · subst r
    simp [Algebra.smul_def]
  · simp [Ne.symm e]

omit [DecidableEq I] in
theorem coord_injective (c : K) : Function.Injective (fun i : I => coord c i 0) := by
  intro i j h
  exact (Prod.mk.inj (X_injective (sub_left_inj.mp h))).1

def powers (c : K) (d : ℕ) : PowerSeries P := ∑ i : I, (jet c i)^d

omit [DecidableEq I] in
/-- Entry of the Jacobian of the power sum of degree d+1. -/
theorem entry (c : K) (j : I) (d m n : ℕ) (hmn : m ≤ n) :
    pderiv (j,n) (PowerSeries.coeff m (powers c (d+1))) =
    if m = n then (↑(d+1:ℕ) : P) *
      ((coord c j 0)^d - C c * ∑ i : I, (coord c i 0)^d) else 0 := by
  classical
  have aux (i : I) :
      pderiv (j,n) (PowerSeries.coeff m ((jet c i)^(d+1))) =
        if m = n then (↑(d+1:ℕ) : P) * (coord c i 0)^d *
          ((if i = j then 1 else 0) - C c) else 0 := by
    have h := congrArg (PowerSeries.coeff m) (diff_pow (j,n) (jet c i) d)
    rw [diff_jet, ← mul_assoc, PowerSeries.coeff_mul_X_pow', diff, PowerSeries.coeff_mk] at h
    rw [h]
    rcases hmn.eq_or_lt with e | e
    · subst m
      simp [PowerSeries.coeff_zero_eq_constantCoeff, jet]
    · rw [ite_eq_right (not_le.mpr e), ite_eq_right e.ne]
  rw [powers, map_sum, map_sum]
  simp_rw [aux]
  by_cases h : m = n
  · simp [h, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_ite,
      Finset.mul_sum, mul_comm (C c), mul_assoc]
  · simp [h]

/-- Each power sum may be rescaled by a constant. The exponent is
one more than e, so e is the exponent in the Jacobian. -/
def family {L : Type*} (c : K) (e : L → ℕ) (a : L → K) (i : L) : PowerSeries P :=
  a i • powers c (e i + 1)

variable [CharZero K]

omit [DecidableEq I] in
theorem of_block {L : Type*} [Fintype L] (c : K) (e : L → ℕ) (a : L → K)
    (ha : ∀ i, a i ≠ 0)
    (h : ∀ b : L → P, (∀ j : I, ∑ i, b i *
      ((coord c j 0)^(e i) - C c * ∑ l : I, (coord c l 0)^(e i)) = 0) → ∀ i, b i = 0) :
    AlgebraicIndependent K (fun q : L × ℕ =>
      PowerSeries.coeff q.2 (family (I := I) c e a q.1)) := by
  classical
  apply PolynomialDifferentials.IndependentGradients.independent
  apply PolynomialDifferentials.triangular
  · intro i j m n hm
    simp only [family, PowerSeries.coeff_smul, Derivation.map_smul,
      entry c j (e i) m n hm.le, ite_eq_right hm.ne, smul_zero]
  intro n b hb i
  let w (l : L) := b l * (C (a l) * (↑(e l + 1:ℕ) : P))
  have hw : w i = 0 := by
    apply h w _ i
    intro j
    have he := hb j
    simp only [family, PowerSeries.coeff_smul, Derivation.map_smul,
      entry c j _ n n le_rfl, ite_true] at he
    simpa only [w, Algebra.smul_def, algebraMap_eq, mul_assoc] using he
  have hne : (↑(e i+1:ℕ) : P) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e i)
  exact (mul_eq_zero.mp hw).resolve_right (mul_ne_zero (C_ne_zero.mpr (ha i)) hne)

omit [CharZero K] in
private theorem vdm {n : ℕ} (c : K) (a : Fin n → MvPolynomial (Fin n × ℕ) K)
    (h : ∀ j : Fin n, ∑ i, a i * (coord c j 0)^(i:ℕ) = 0) : a = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr (coord_injective c)) ?_
  funext j
  simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply,
    mul_comm] using h j

/-- All jets of the first n power sums in n independent variables. -/
theorem full (n : ℕ) (a : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    AlgebraicIndependent K (fun q : Fin n × ℕ =>
      PowerSeries.coeff q.2 (family (I := Fin n) 0 Fin.val a q.1)) := by
  apply of_block _ _ _ ha
  intro b hb i
  have he := vdm (0:K) b (by simpa only [map_zero, zero_mul, sub_zero] using hb)
  exact congrFun he i

/-- Subtracting the same multiple of the trace from every variable
preserves independence for the jets of powers two through n+1. -/
theorem centered (n : ℕ) (c : K) (a : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    AlgebraicIndependent K (fun q : Fin n × ℕ =>
      PowerSeries.coeff q.2 (family (I := Fin (n+1)) c (fun i => i.val+1) a q.1)) := by
  apply of_block _ _ _ ha
  intro b hb i
  let z := ∑ l : Fin n, b l * (C c * ∑ j : Fin (n+1), (coord c j 0)^(l.val+1))
  have he : (Fin.cons (-z) b : Fin (n+1) → MvPolynomial (Fin (n+1) × ℕ) K) = 0 := by
    apply vdm c
    intro j
    rw [Fin.sum_univ_succ]
    have h := hb j
    simp only [mul_sub, Finset.sum_sub_distrib] at h
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    exact neg_add_eq_zero.mpr (sub_eq_zero.mp h).symm
  simpa using congrFun he i.succ

end
end VOA.PowerSumJets
