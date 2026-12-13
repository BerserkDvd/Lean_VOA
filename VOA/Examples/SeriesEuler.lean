/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.SeriesExponential

/-!
# Euler differentiation of a formal operator exponential

All coefficients of the exponent commute in the derivative formula.
No convergence or topology is required.
-/

namespace VOA.SeriesExponential
open Module (End)
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A C : ℕ → End ℂ V}

/-- Positive coefficients commute across two operator series. -/
def Compatible (A C : ℕ → End ℂ V) : Prop :=
  ∀ r, 0 < r → ∀ s, 0 < s → ∀ x, A r (C s x) = C s (A r x)

private theorem step_square (A C : ℕ → End ℂ V) (f : ℕ → V) (d : ℕ) :
    step A (step C f) d = ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d,
      if r+1 + (s+1) ≤ d then A (r+1) (C (s+1) (f (d-(r+1)-(s+1)))) else 0 := by
  rw [step_apply]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [step_apply, map_sum]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le d (r+1))) (f := fun s =>
    if r+1 + (s+1) ≤ d then A (r+1) (C (s+1) (f (d-(r+1)-(s+1)))) else 0) (by
      intro s _ hs
      simp only [Finset.mem_range] at hs
      exact ite_eq_right (by omega))]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finset.mem_range] at hs
  exact ite_eq_left (by omega)

theorem Compatible.commute (h : Compatible A C) (f : ℕ → V) :
    step A (step C f) = step C (step A f) := by
  ext d
  rw [step_square, step_square, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [h _ (Nat.succ_pos _) _ (Nat.succ_pos _), Nat.sub_right_comm,
    add_comm (s+1) (r+1)]

theorem Compatible.apply_exp (h : Compatible A C) (f : ℕ → V) (d : ℕ) :
    exponential C d (step A f) = step A (fun n => exponential C n f) d := by
  have hp (j : ℕ) : (step C ^ j) (step A f) = step A ((step C ^ j) f) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, h.commute]
  have e : truncation C d (step A f) = step A (truncation C d f) := by
    simp only [truncation_apply, hp, map_sum, map_smul]
  rw [← stable C d d le_rfl, e, step_apply, step_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [stable C _ _ (Nat.sub_le d (r+1))]

/-- Multiplication of each coefficient by its degree. -/
def euler : End ℂ (ℕ → V) where
  toFun f d := (d:ℂ) • f d
  map_add' f g := by ext d; simp [smul_add]
  map_smul' c f := by ext d; simp [smul_comm c]

def weighted (C : ℕ → End ℂ V) (r : ℕ) := (r:ℂ) • C r

theorem euler_step (C : ℕ → End ℂ V) (f : ℕ → V) :
    euler (step C f) = step C (euler f) + step (weighted C) f := by
  ext d
  change (d:ℂ) • step C f d = step C (euler f) d + step (weighted C) f d
  rw [step_apply, step_apply, step_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  change _ = C (r+1) ((↑(d-(r+1):ℕ):ℂ) • _) + _
  simp only [weighted, LinearMap.smul_apply, map_smul, ← add_smul]
  rw [← Nat.cast_add, Nat.sub_add_cancel (Finset.mem_range.mp hr)]

theorem Compatible.weighted_left (h : Compatible C C) : Compatible (weighted C) C := by
  intro r hr s hs x
  rw [weighted, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h r hr s hs]

theorem Compatible.euler_power (h : Compatible C C) (f : ℕ → V) (j : ℕ) :
    euler ((step C ^ (j+1)) f) = (step C ^ (j+1)) (euler f) +
      ((j+1:ℕ):ℂ) • step (weighted C) ((step C ^ j) f) := by
  induction j with
  | zero => simpa using euler_step C f
  | succ j ih =>
    rw [pow_succ' _ (j+1), Module.End.mul_apply, Module.End.mul_apply, euler_step, ih,
      map_add, map_smul, ← h.weighted_left.commute,
      show step C ((step C ^ j) f) = (step C ^ (j+1)) f by rw [pow_succ']; rfl,
      add_assoc, Nat.cast_succ (j+1), add_smul, one_smul]

theorem Compatible.euler_truncation (h : Compatible C C) (f : ℕ → V) (D : ℕ) :
    euler (truncation C (D+1) f) = truncation C (D+1) (euler f) +
      step (weighted C) (truncation C D f) := by
  simp only [truncation_apply, map_sum, map_smul]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (n := D+1)]
  simp only [h.euler_power, smul_add, Finset.sum_add_distrib]
  rw [add_right_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  have hne : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

/-- The Euler derivative of the exponential acting on a vector series. -/
theorem Compatible.euler_exp (h : Compatible C C) (f : ℕ → V) (d : ℕ) :
    (d:ℂ) • exponential C d f = exponential C d (euler f) +
      step (weighted C) (fun n => exponential C n f) d := by
  have e := congrFun (h.euler_truncation f d) d
  change (d:ℂ) • truncation C (d+1) f d = truncation C (d+1) (euler f) d +
    step (weighted C) (truncation C d f) d at e
  rw [stable C _ d (by omega), stable C _ d (by omega)] at e
  rw [e, step_apply, step_apply]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [stable C _ _ (Nat.sub_le d (r+1))]

/-- The vector series supported in degree zero. -/
def constant (v : V) (d : ℕ) := if d = 0 then v else 0

theorem Compatible.solution (h : Compatible C C) (f : ℕ → V)
    (he : ∀ d : ℕ, (d:ℂ) • f d = step (weighted C) f d) (d : ℕ) :
    f d = exponential C d (constant (f 0)) := by
  have hz : euler (constant (f 0)) = 0 := by
    ext n
    change (n:ℂ) • constant (f 0) n = 0
    by_cases e : n = 0 <;> simp [constant, e]
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · simp [hd, constant]
    apply smul_right_injective V (by exact_mod_cast hd : (d:ℂ) ≠ 0)
    dsimp only
    rw [he, h.euler_exp, hz, map_zero, zero_add, step_apply, step_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ih (d-(r+1)) (by omega)]

end
end VOA.SeriesExponential
