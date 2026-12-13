/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixEndpointPair
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Expansion in rescaled affine creation operators

Work before imposing relations between words. A scalar probe assigns
any complex number to each ordered word. The same probe works at all
levels. At k = 1 / ε², evaluate each letter as ε times a negative
current mode to recover the original recursion. At ε = 0 the first
derivative is supported on words of length one.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear
open scoped TensorProduct
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "tr" => Matrix.trace

abbrev Word (ι : Type*) := List (ℕ × (ι × ι))

/-- The energy after clearing the double pole in the level. -/
def energy (ι : Type*) [Fintype ι] (d : ℕ) (ε : ℂ) : ℂ :=
  d * (1 + ε^2 * Fintype.card ι)

/-- Evaluation of the formal rescaled expansion against an arbitrary
linear functional on the free word space. -/
def expansion (ε : ℂ) (d : ℕ) (X : M) (b : Word ι → ℂ) : ℂ :=
  match d with
  | 0 => tr X * b []
  | n+1 =>
    -ε * (energy ι (n+1) ε - ε^2*N)⁻¹ *
      ∑ r ∈ Finset.range (n+1), ∑ p : ι × ι,
        (expansion ε (n-r) (X * unit p.swap) (fun w => b ((r+1,p)::w)) -
          (ε^2 * (energy ι (n+1) ε)⁻¹ * tr X) *
            expansion ε (n-r) (unit p.swap) (fun w => b ((r+1,p)::w)))
termination_by d
decreasing_by all_goals omega

@[simp] theorem expansion_origin (n : ℕ) (X : M) (b : Word ι → ℂ) :
    expansion 0 (n+1) X b = 0 := by rw [expansion]; simp

theorem expansion_smooth (d : ℕ) (X : M) (b : Word ι → ℂ) :
    DifferentiableAt ℂ (fun ε => expansion ε d X b) 0 := by
  induction d using Nat.strong_induction_on generalizing X b with
  | h d ih =>
    cases d with
    | zero =>
      simp only [expansion]
      exact differentiableAt_const _
    | succ n =>
      simp only [expansion]
      have h : DifferentiableAt ℂ (energy ι (n+1)) 0 := by unfold energy; fun_prop
      have ht : DifferentiableAt ℂ (fun ε => ε^2*N) 0 := by fun_prop
      have a : energy ι (n+1) 0 ≠ 0 := by simp [energy, -Nat.cast_add]
      have c : energy ι (n+1) 0 - 0^2*N ≠ 0 := by simpa using a
      refine ((differentiableAt_id.neg.mul ((h.sub ht).inv c))).mul ?_
      refine DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun p _ => ?_
      refine (ih (n-r) (by omega) _ _).sub (DifferentiableAt.mul ?_ (ih (n-r) (by omega) _ _))
      exact ((differentiableAt_id.pow 2).mul (h.inv a)).mul (differentiableAt_const _)

theorem expansion_first (n : ℕ) (X : M) (b : Word ι → ℂ) :
    HasDerivAt (fun ε => expansion ε (n+1) X b)
      (-(((n+1 : ℕ) : ℂ)⁻¹) * ∑ p : ι × ι, tr (X * unit p.swap) * b [(n+1,p)]) 0 := by
  let f (ε : ℂ) := (energy ι (n+1) ε - ε^2*N)⁻¹ *
    ∑ r ∈ Finset.range (n+1), ∑ p : ι × ι,
      (expansion ε (n-r) (X * unit p.swap) (fun w => b ((r+1,p)::w)) -
        (ε^2 * (energy ι (n+1) ε)⁻¹ * tr X) *
          expansion ε (n-r) (unit p.swap) (fun w => b ((r+1,p)::w)))
  have h : DifferentiableAt ℂ (energy ι (n+1)) 0 := by unfold energy; fun_prop
  have ht : DifferentiableAt ℂ (fun ε => ε^2*N) 0 := by fun_prop
  have a : energy ι (n+1) 0 ≠ 0 := by simp [energy, -Nat.cast_add]
  have c : energy ι (n+1) 0 - 0^2*N ≠ 0 := by simpa using a
  have hf : DifferentiableAt ℂ f 0 := by
    refine ((h.sub ht).inv c).mul (DifferentiableAt.fun_sum fun r _ =>
      DifferentiableAt.fun_sum fun p _ => ?_)
    exact (expansion_smooth _ _ _).sub ((((differentiableAt_id.pow 2).mul
      (h.inv a)).mul (differentiableAt_const _)).mul (expansion_smooth _ _ _))
  have eq : (fun ε => expansion ε (n+1) X b) = fun ε => -ε * f ε := by
    funext ε
    rw [expansion, mul_assoc]
  have val : f 0 = (((n+1 : ℕ) : ℂ)⁻¹) * ∑ p : ι × ι,
      tr (X * unit p.swap) * b [(n+1,p)] := by
    unfold f
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
    · simp [energy, expansion]
    · intro r hr hne
      have e : n-r = n-r-1+1 := by have := Finset.mem_range.mp hr; omega
      rw [e]
      simp
  rw [eq]
  simpa [val] using! (hasDerivAt_id' (0:ℂ)).neg.fun_mul hf.hasDerivAt

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V} {k : ℂ}
  (J : VacuumCurrents (form ι) k v) [Nonempty ι]

/-- Each letter acts by a rescaled negative mode. -/
def evaluate (ε : ℂ) : Word ι → V
  | [] => v
  | (r,p)::w => ε • J.op (-↑r) (proj (unit p)) (evaluate ε w)

omit [Nonempty ι] in
theorem scaled_unshift (d : ℕ) (X : M) (ε : ℂ) (he : ε ^ 2 * k = 1) :
    unshift (d*(k+N)) X =
      (ε^2 * (energy ι d ε - ε^2*N)⁻¹) • (X - (ε^2 * (energy ι d ε)⁻¹ * tr X) • 1) := by
  have hn : ε^2 ≠ 0 := left_ne_zero_of_mul_eq_one he
  have e : energy ι d ε = ε^2 * (d*(k+N)) := by
    unfold energy
    linear_combination -(d:ℂ) * he
  have f : energy ι d ε - ε^2*N = ε^2 * (d*(k+N) - N) := by rw [e, mul_sub]
  rw [f, e, mul_inv, mul_inv (ε^2), ← mul_assoc, ← mul_assoc (ε^2), mul_inv_cancel₀ hn,
    one_mul, one_mul]
  rfl

/-- Evaluation intertwines the free word recursion and the actual
matrix coefficients. No PBW independence is required of the module. -/
theorem expansion_evaluate (ε : ℂ) (he : ε ^ 2 * k = 1)
    (d : ℕ) (X : M) (f : V →ₗ[ℂ] ℂ) :
    expansion ε d X (fun w => f (evaluate J ε w)) = f (lift J d X) := by
  induction d using Nat.strong_induction_on generalizing X f with
  | h d ih =>
    cases d with
    | zero => rw [expansion, lift_zero, map_smul, smul_eq_mul, evaluate]
    | succ n =>
      rw [expansion, lift, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sum_apply,
        map_neg, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [step_apply, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      let g := f.comp (ε • J.op (-((r+1 : ℕ) : ℤ)) (proj (unit p)))
      have hY (Y : M) :
          expansion ε (n-r) Y (fun w => f (evaluate J ε ((r+1,p)::w))) =
          g (lift J (n-r) Y) := ih (n-r) (by omega) Y g
      rw [hY, hY, scaled_unshift _ _ ε he]
      simp only [g, LinearMap.comp_apply, LinearMap.smul_apply, smul_mul_assoc, sub_mul,
        one_mul, map_smul, map_sub, smul_eq_mul]
      ring

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  (F : ℕ → Matrix ι ι ℂ →ₗ[ℂ] U)

/-- Test the two-factor coefficient by a choice of linear functional
on the second module for each word in the first. -/
def tested (d : ℕ) (b : Word ι → U →ₗ[ℂ] ℂ) (ε : ℂ) : ℂ :=
  N⁻¹ * ∑ r ∈ Finset.range (d+1), ∑ p : ι × ι,
    expansion ε r (unit p) (fun w => b w (F (d-r) (unit p.swap)))

theorem tested_evaluate (ε : ℂ) (he : ε ^ 2 * k = 1)
    (d : ℕ) (f : V →ₗ[ℂ] U →ₗ[ℂ] ℂ) :
    tested F d (fun w => f (evaluate J ε w)) ε =
      TensorProduct.lift f (coefficient J F d) := by
  simp only [tested, coefficient, map_smul, smul_eq_mul, map_sum, pair, TensorProduct.lift.tmul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_)
  exact expansion_evaluate J ε he r _ (f.flip _)

omit [Nonempty ι] in
theorem tested_origin (d : ℕ) (b : Word ι → U →ₗ[ℂ] ℂ) :
    tested F d b 0 = b [] (N⁻¹ • F d 1) := by
  rw [tested, Finset.sum_range_succ']
  simp only [expansion_origin, Finset.sum_const_zero, zero_add, Nat.sub_zero]
  have e := congrArg ((b []).comp (F d)) (expand_dual (1 : M))
  simp only [map_sum, map_smul, one_mul, smul_eq_mul, LinearMap.comp_apply] at e
  simp only [expansion, map_smul, smul_eq_mul]
  rw [e]

omit [Nonempty ι] in
private theorem first_pair (n d : ℕ) (b : Word ι → U →ₗ[ℂ] ℂ) :
    HasDerivAt (fun ε => ∑ p : ι × ι,
      expansion ε (n+1) (unit p) (fun w => b w (F d (unit p.swap))))
      (-(((n+1 : ℕ) : ℂ)⁻¹) *
        ∑ p : ι × ι, b [(n+1,p)] (F d (unit p.swap))) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun (p : ι × ι) _ =>
    expansion_first n (unit p) (fun w => b w (F d (unit p.swap))))
  convert h using 1
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := congrArg ((b [(n+1,p)]).comp (F d)) (expand_dual (unit p.swap))
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply] at e
  simp_rw [Matrix.trace_mul_comm _ (unit p.swap)]
  exact e.symm

omit [Nonempty ι] in
/-- First-order correction at infinite level in the free word expansion.
Only a single creation mode occurs, with inverse mode number. -/
theorem tested_first (d : ℕ) (b : Word ι → U →ₗ[ℂ] ℂ) :
    HasDerivAt (tested F d b)
      (N⁻¹ * ∑ n ∈ Finset.range d, -(((n+1 : ℕ) : ℂ)⁻¹) *
        ∑ p : ι × ι, b [(n+1,p)] (F (d-(n+1)) (unit p.swap))) 0 := by
  unfold tested
  simp_rw [Finset.sum_range_succ']
  apply HasDerivAt.const_mul
  have h := HasDerivAt.fun_sum (u := Finset.range d) (fun n _ =>
    first_pair F n (d-(n+1)) b)
  simp only [show ∀ (ε : ℂ) (X : M) (g : Word ι → ℂ), expansion ε 0 X g = tr X * g []
    from fun ε X g => by rw [expansion]]
  exact h.add_const _

end
end VOA.AffineGeneral.MatrixCurrent
