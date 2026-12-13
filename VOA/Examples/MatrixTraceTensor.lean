/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.SlnSimple

/-!
# The trace tensor and the two channels in the defining representation

Use matrix units before projecting to the traceless summand. This avoids
choosing Cartan coordinates and works for any finite set of labels.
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

def unit (p : ι × ι) : M := Matrix.single p.1 p.2 1

theorem expand (X : M) : ∑ p : ι × ι, tr (unit p.swap * X) • unit p = X := by
  rw [Fintype.sum_prod_type]
  simp only [unit, Prod.swap_prod_mk, Matrix.trace_single_mul, one_mul, Matrix.smul_single,
    smul_eq_mul, mul_one]
  exact (Matrix.matrix_eq_sum_single X).symm

theorem expand_dual (X : M) : ∑ p : ι × ι, tr (X * unit p) • unit p.swap = X := by
  simp_rw [Matrix.trace_mul_comm X]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [unit, Prod.swap_prod_mk, Matrix.trace_single_mul, one_mul, Matrix.smul_single,
    smul_eq_mul, mul_one]
  exact (Matrix.matrix_eq_sum_single X).symm

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem slide (f : M → M → V) (hf : ∀ y, IsLinearMap ℂ fun x => f x y)
    (hg : ∀ x, IsLinearMap ℂ (f x)) (L R : M → M)
    (h : ∀ x y, tr (y * L x) = tr (R y * x)) :
    ∑ p : ι × ι, f (L (unit p)) (unit p.swap) =
      ∑ p : ι × ι, f (unit p) (R (unit p.swap)) := by
  have e (g : M → V) (a : IsLinearMap ℂ g) (X : M) :
      g X = ∑ p : ι × ι, tr (unit p.swap * X) • g (unit p) := by
    have ht := congrArg (a.mk' _) (expand X).symm
    simp only [map_sum, map_smul] at ht
    exact ht
  have d (g : M → V) (a : IsLinearMap ℂ g) (X : M) :
      g X = ∑ p : ι × ι, tr (X * unit p) • g (unit p.swap) := by
    have ht := congrArg (a.mk' _) (expand_dual X).symm
    simp only [map_sum, map_smul] at ht
    exact ht
  refine (Finset.sum_congr rfl (fun p _ => e _ (hf (unit p.swap)) (L (unit p)))).trans ?_
  rw [Finset.sum_comm]
  simp_rw [h]
  exact Finset.sum_congr rfl fun p _ => (d _ (hg (unit p)) _).symm

theorem sandwich (X : M) :
    ∑ p : ι × ι, unit p * X * unit p.swap = tr X • (1 : M) := by
  rw [Fintype.sum_prod_type]
  simp only [unit, Prod.swap_prod_mk, Matrix.single_mul_mul_single, one_mul, mul_one]
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.trace, Matrix.one_apply, ite_and]

theorem channel (x Y : M) (hx : tr x = 0) :
    ∑ p : ι × ι, ((x * unit p - unit p * x) * (Y * unit p.swap) -
      Y * unit p.swap * (x * unit p - unit p * x)) =
    tr Y • x - tr (Y*x) • (1 : M) + N • (Y*x) := by
  have e (Z : M) : ∑ p : ι × ι, unit p.swap * Z * unit p = tr Z • (1 : M) := by
    rw [← sandwich, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have ee : ∑ p : ι × ι, unit p.swap * unit p = N • (1 : M) := by
    simpa using e 1
  have step (a b : M) :
      (x*a-a*x)*(Y*b)-Y*b*(x*a-a*x) =
      x*(a*Y*b)-a*(x*Y)*b-(Y*(b*x*a)-Y*(b*a)*x) := by
    simp only [sub_mul, mul_sub, mul_assoc]
  simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sandwich, sandwich, e, ee, hx, Matrix.trace_mul_comm x Y]
  simp

/-- Scalar and adjoint channels of the shifted energy. -/
def shift (z : ℂ) : M →ₗ[ℂ] M where
  toFun X := (z - N) • X + tr X • (1 : M)
  map_add' := by intros; simp [smul_add, add_smul]; abel
  map_smul' := by intros; simp [smul_add]; module

def unshift (z : ℂ) : M →ₗ[ℂ] M where
  toFun X := (z - N)⁻¹ • (X - (z⁻¹ * tr X) • (1 : M))
  map_add' := by intros; simp [smul_add, mul_add, add_smul, smul_sub]; abel
  map_smul' := by intros; simp [smul_sub]; module

theorem shift_apply (z : ℂ) (X : M) :
    shift z X = (z-N) • X + tr X • (1 : M) := rfl

theorem trace_shift (z : ℂ) (X : M) : tr (shift z X) = z * tr X := by
  simp [shift_apply]
  ring

theorem unshift_shift {z : ℂ} (h : z ≠ 0) (g : z - N ≠ 0) (X : M) :
    unshift z (shift z X) = X := by
  change (z-N)⁻¹ • (shift z X - (z⁻¹ * tr (shift z X)) • (1 : M)) = X
  rw [trace_shift, inv_mul_cancel_left₀ h, shift_apply, add_sub_cancel_right,
    inv_smul_smul₀ g]

theorem shift_unshift {z : ℂ} (h : z ≠ 0) (g : z - N ≠ 0) (X : M) :
    shift z (unshift z X) = X := by
  change shift z ((z-N)⁻¹ • (X - (z⁻¹ * tr X) • (1 : M))) = X
  have hi : shift z (1 : M) = z • (1 : M) := by
    rw [shift_apply, Matrix.trace_one, ← add_smul, sub_add_cancel]
  rw [map_smul, map_sub, map_smul, hi, smul_smul, mul_comm _ z, ← mul_assoc,
    mul_inv_cancel₀ h, one_mul, shift_apply, add_sub_cancel_right, inv_smul_smul₀ g]

/-- The exceptional set for the recursion, independent of the target module. -/
def Regular (ι : Type*) [Fintype ι] (k : ℂ) : Prop :=
  ∀ d : ℕ, 0 < d → d * (k + (Fintype.card ι : ℂ)) ≠ 0 ∧
    d * (k + (Fintype.card ι : ℂ)) - Fintype.card ι ≠ 0

omit [DecidableEq ι] in
theorem regular_of_re_pos (k : ℂ) (hk : 0 < k.re) : Regular ι k := by
  intro d hd
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have i : (0 : ℝ) ≤ Fintype.card ι := by positivity
  constructor <;> intro e <;> have t := congrArg Complex.re e <;>
    simp [hd.ne'] at t <;> nlinarith

end
end VOA.AffineGeneral.MatrixCurrent
