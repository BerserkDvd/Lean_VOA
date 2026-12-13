/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.VertexAlgebra
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Exponentiating a series of creation operators

For a series of endomorphisms with no constant term, define its exponential
acting on vector-valued formal series. All operations are finite in each
degree. A coefficientwise action whose commutator with the exponent is scalar
times a monomial passes through the exponential with an explicit correction.
-/

namespace VOA.SeriesExponential
open Module (End)
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Multiplication by a formal monomial. -/
def delay (m : ℕ) : End ℂ (ℕ → V) where
  toFun f d := if m ≤ d then f (d-m) else 0
  map_add' f g := by ext d; simp [ite_add_ite]
  map_smul' c f := by ext d; simp

theorem delay_apply (m : ℕ) (f : ℕ → V) (d : ℕ) :
    delay m f d = if m ≤ d then f (d-m) else 0 := rfl

/-- Coefficientwise action. -/
def post (T : End ℂ V) : End ℂ (ℕ → V) where
  toFun f d := T (f d)
  map_add' f g := by ext d; simp
  map_smul' c f := by ext d; simp

variable (C : ℕ → End ℂ V)

/-- Multiplication by the series with positive coefficients C(1), C(2), ... -/
def step : End ℂ (ℕ → V) where
  toFun f d := ∑ r ∈ Finset.range d, C (r+1) (f (d-(r+1)))
  map_add' f g := by ext d; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext d; simp [Finset.smul_sum]

theorem step_apply (f : ℕ → V) (d : ℕ) :
    step C f d = ∑ r ∈ Finset.range d, C (r+1) (f (d-(r+1))) := rfl

theorem step_delay (m : ℕ) (f : ℕ → V) : step C (delay m f) = delay m (step C f) := by
  ext d
  rw [step_apply, delay_apply]
  by_cases h : m ≤ d
  · rw [ite_eq_left h, step_apply]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le d m)) (f := fun r =>
      C (r+1) (delay m f (d-(r+1)))) (by
        intro r hr hnot
        simp only [Finset.mem_range] at hr hnot
        rw [delay_apply, ite_eq_right (by omega), map_zero])]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    rw [delay_apply, ite_eq_left (by omega), Nat.sub_right_comm]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [delay_apply, ite_eq_right (by omega), map_zero]

theorem power_vanish (f : ℕ → V) (d j : ℕ) (h : d < j) : (step C ^ j) f d = 0 := by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, step_apply]
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [Finset.mem_range] at hr
    rw [ih _ (by omega), map_zero]

/-- A monomial commutator on individual coefficients. Setting a = 0
also covers actions commuting with every creation operator. -/
def Relation (T : End ℂ V) (m : ℕ) (a : ℂ) : Prop :=
  ∀ r, 0 < r → ∀ v, T (C r v) = C r (T v) + if m = r then a • v else 0

variable {C} {T : End ℂ V} {m : ℕ} {a : ℂ}

theorem Relation.step_comm (h : Relation C T m a) (hm : 0 < m ∨ a = 0) (f : ℕ → V) :
    post T (step C f) = step C (post T f) + a • delay m f := by
  ext d
  change T (step C f d) = step C (post T f) d + a • delay m f d
  simp only [step_apply, map_sum, h _ (Nat.succ_pos _), Finset.sum_add_distrib]
  congr 1
  by_cases hm' : 0 < m
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [delay_apply]
  · simp [hm.resolve_left hm']

theorem Relation.power_comm (h : Relation C T m a) (hm : 0 < m ∨ a = 0)
    (f : ℕ → V) (j : ℕ) :
    post T ((step C ^ (j+1)) f) = (step C ^ (j+1)) (post T f) +
      (((j+1 : ℕ) : ℂ) * a) • delay m ((step C ^ j) f) := by
  induction j with
  | zero => simpa using h.step_comm hm f
  | succ j ih =>
    rw [pow_succ' _ (j+1), Module.End.mul_apply, Module.End.mul_apply, h.step_comm hm, ih,
      map_add, map_smul, step_delay, ← Module.End.mul_apply, ← pow_succ',
      show step C ((step C ^ j) f) = (step C ^ (j+1)) f by rw [pow_succ']; rfl,
      add_assoc, ← add_smul, Nat.cast_succ ((j+1):ℕ), add_mul, one_mul]

variable (C)

/-- Truncation through the given power, inclusive. -/
def truncation (D : ℕ) : End ℂ (ℕ → V) :=
  ∑ j ∈ Finset.range (D+1), ((j.factorial : ℂ)⁻¹) • (step C ^ j)

theorem truncation_apply (D : ℕ) (f : ℕ → V) :
    truncation C D f = ∑ j ∈ Finset.range (D+1),
      ((j.factorial : ℂ)⁻¹) • ((step C ^ j) f) := by
  simp only [truncation, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Formal exponential acting on an arbitrary vector series. -/
def exponential (d : ℕ) : (ℕ → V) →ₗ[ℂ] V :=
  (LinearMap.proj d).comp (truncation C d)

theorem stable (D d : ℕ) (hd : d ≤ D) (f : ℕ → V) :
    truncation C D f d = exponential C d f := by
  change _ = truncation C d f d
  simp only [truncation_apply, Finset.sum_apply, Pi.smul_apply]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hj' => ?_
  simp only [Finset.mem_range] at hj'
  rw [power_vanish C f d j (by omega), smul_zero]

@[simp] theorem exponential_zero (f : ℕ → V) : exponential C 0 f = f 0 := by
  change truncation C 0 f 0 = _
  simp [truncation_apply]

theorem exponential_one (f : ℕ → V) : exponential C 1 f = f 1 + C 1 (f 0) := by
  change truncation C 1 f 1 = _
  simp [truncation_apply, Finset.sum_range_succ, step_apply]

variable {C}

theorem Relation.truncation_comm (h : Relation C T m a) (hm : 0 < m ∨ a = 0)
    (f : ℕ → V) (D : ℕ) :
    post T (truncation C (D+1) f) = truncation C (D+1) (post T f) +
      a • delay m (truncation C D f) := by
  simp only [truncation_apply, map_sum, map_smul]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (n := D+1)]
  simp only [h.power_comm hm, smul_add, Finset.sum_add_distrib]
  rw [add_right_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  have hne : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

theorem Relation.pass (h : Relation C T m a) (hm : 0 < m ∨ a = 0)
    (f : ℕ → V) (d : ℕ) :
    T (exponential C d f) = exponential C d (post T f) +
      a • (if m ≤ d then exponential C (d-m) f else 0) := by
  have e := congrFun (h.truncation_comm hm f d) d
  change T (truncation C (d+1) f d) =
    truncation C (d+1) (post T f) d + a • delay m (truncation C d f) d at e
  rwa [stable C _ d (by omega), stable C _ d (by omega), delay_apply,
    stable C _ _ (Nat.sub_le d m)] at e

theorem exponential_delay (C : ℕ → End ℂ V) (m d : ℕ) (f : ℕ → V) :
    exponential C d (delay m f) = if m ≤ d then exponential C (d-m) f else 0 := by
  have hp (j : ℕ) : (step C ^ j) (delay m f) = delay m ((step C ^ j) f) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, step_delay]
  have e : truncation C d (delay m f) = delay m (truncation C d f) := by
    simp only [truncation_apply, hp, map_sum, map_smul]
  change truncation C d (delay m f) d = _
  rw [e, delay_apply, stable C d _ (Nat.sub_le d m)]

/-- The exponential respects any grading shifted by its individual coefficients. -/
theorem exponential_mem (C : ℕ → End ℂ V) (P : ℕ → Submodule ℂ V)
    (hC : ∀ r, 0 < r → ∀ d v, v ∈ P d → C r v ∈ P (d + r))
    (f : ℕ → V) (hf : ∀ d, f d ∈ P d) (d : ℕ) : exponential C d f ∈ P d := by
  change truncation C d f d ∈ P d
  simp only [truncation_apply, Finset.sum_apply, Pi.smul_apply]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  clear hj
  induction j generalizing d with
  | zero => exact hf d
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, step_apply]
    refine Submodule.sum_mem _ fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have h := hC (r+1) (by omega) _ _ (ih (d-(r+1)))
    rwa [Nat.sub_add_cancel (by omega)] at h

end
end VOA.SeriesExponential
