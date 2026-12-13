/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TracePowerSeries
import VOA.Examples.SpecialLinearTrace

/-!
# Evaluation on a traceless diagonal

Contracting the projected matrix units multiplies the corresponding
diagonal entries. The inverse shift contributes the scalar correction.
-/

namespace VOA.AffineGeneral.MatrixCurrent.TraceSeries
open LieAlgebra.SpecialLinear
noncomputable section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℂ R]
  (k : ℂ) (j : ι → PowerSeries R)
local notation "N" => (Fintype.card ι : ℂ)
local notation "Z" => fun r : ℕ => (r : ℂ) * (k + N)
local notation "M" => Matrix ι ι ℂ
local notation "L" => sl ι ℂ

def evaluate : M →ₗ[ℂ] PowerSeries R where
  toFun X := ∑ i, X i i • j i
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, mul_smul]

theorem evaluate_one : evaluate j 1 = ∑ i, j i := by
  simp [evaluate]

def current : L →ₗ[ℂ] PowerSeries R where
  toFun x := evaluate j x.val
  map_add' := by intros; exact map_add (evaluate j) _ _
  map_smul' := by intros; exact map_smul (evaluate j) _ _

omit [DecidableEq ι] in
theorem evaluate_initial (X : M) : evaluate (entry k j 0) X =
    Matrix.trace X • (1 : PowerSeries R) := by
  simp [evaluate, entry, Matrix.trace, Finset.sum_smul]

theorem evaluate_step (r : ℕ) (X : M) :
    evaluate (entry k j (r+1)) X =
    -evaluate (fun i => j i * entry k j r i) (unshift ((Z) (r+1)) X) := by
  change _ = -evaluate _ (((Z) (r+1) - N)⁻¹ •
    (X - (((Z) (r+1))⁻¹ * Matrix.trace X) • (1 : M)))
  rw [map_smul, map_sub, map_smul, evaluate_one]
  simp only [evaluate, LinearMap.coe_mk, AddHom.coe_mk, entry, smul_sub, neg_smul,
    smul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag_apply]
  simp_rw [smul_comm (X _ _) (((Z) (r+1) - N)⁻¹ : ℂ),
    smul_comm (X _ _) (((Z) (r+1))⁻¹ : ℂ)]
  simp only [← Finset.smul_sum, ← Finset.sum_smul, mul_smul]
  abel

variable [Nonempty ι]

theorem current_unit (hj : ∑ i, j i = 0) (a b : ι) :
    current j (proj (unit (a,b))) = if b = a then j a else 0 := by
  change evaluate j (proj _).val = _
  rw [proj_val, map_sub, map_smul, evaluate_one, hj, smul_zero, sub_zero]
  change ∑ i, unit (a,b) i i • j i = _
  rw [Finset.sum_eq_single a]
  · simp [unit, Matrix.single_apply]
  · intro i _ hi
    simp [unit, Ne.symm hi]
  simp

theorem contract (hj : ∑ i, j i = 0) (f : ι → PowerSeries R) (X : M) :
    ∑ p : ι × ι, current j (proj (unit p)) * evaluate f (X * unit p.swap) =
      evaluate (fun i => j i * f i) X := by
  rw [Fintype.sum_prod_type]
  change _ = ∑ i, X i i • (j i * f i)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [current_unit j hj, ite_eq_left rfl, ← mul_smul_comm]
    congr 1
    change ∑ i, (X * Matrix.single a a (1 : ℂ)) i i • f i = _
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hi, zero_smul]
    simp
  · intro b _ hb
    rw [current_unit j hj, ite_eq_right hb, zero_mul]
  simp

end
end VOA.AffineGeneral.MatrixCurrent.TraceSeries
