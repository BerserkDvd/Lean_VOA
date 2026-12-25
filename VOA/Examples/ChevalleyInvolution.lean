/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MatrixRootCurrents

/-!
# The Chevalley involution of `𝔰𝔩_n`

The map `x ↦ −xᵀ` is an involution of the Lie algebra `𝔰𝔩_n` (`chevalley`).  It preserves the
invariant form (`form_chevalley`) and takes the traceless part of the matrix unit `E_ij` to minus
that of `E_ji` (`chevalley_proj`).

## Main declarations

* **`chevalley`**, `chevalley_chevalley`, `form_chevalley`, `chevalley_proj`, `chevalley_root`,
  `chevalley_axis`.
* `sl_ext` — a linear map on `𝔰𝔩_n` is determined by its values on the matrix units.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

variable (I) in
/-- **The Chevalley involution** `x ↦ −xᵀ` of `𝔰𝔩_n`. -/
def chevalley : sl I ℂ →ₗ⁅ℂ⁆ sl I ℂ where
  toFun x := ⟨-x.val.transpose, by
    change Matrix.trace (-x.val.transpose) = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, show Matrix.trace x.val = 0 from x.property,
      neg_zero]⟩
  map_add' x y := Subtype.ext (by
    change -(x.val + y.val).transpose = -x.val.transpose + -y.val.transpose
    rw [Matrix.transpose_add, neg_add])
  map_smul' c x := Subtype.ext (by
    change -(c • x.val).transpose = c • -x.val.transpose
    rw [Matrix.transpose_smul, smul_neg])
  map_lie' {x y} := Subtype.ext (by
    change -(x.val * y.val - y.val * x.val).transpose =
      -x.val.transpose * -y.val.transpose - -y.val.transpose * -x.val.transpose
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_mul_neg, neg_mul_neg,
      neg_sub])

theorem chevalley_val (x : sl I ℂ) : (chevalley I x).val = -x.val.transpose := rfl

theorem chevalley_chevalley (x : sl I ℂ) : chevalley I (chevalley I x) = x := Subtype.ext (by
  rw [chevalley_val, chevalley_val, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg])

theorem form_chevalley (x y : sl I ℂ) : form I (chevalley I x) (chevalley I y) = form I x y := by
  rw [form_apply, form_apply, chevalley_val, chevalley_val, neg_mul_neg, ← Matrix.transpose_mul,
    Matrix.trace_transpose, Matrix.trace_mul_comm]

/-- The Chevalley involution exchanges the matrix units with the opposite ones. -/
theorem chevalley_proj [Nonempty I] (p : I × I) :
    chevalley I (proj (unit p)) = -proj (unit (p.2, p.1)) := by
  refine Subtype.ext ?_
  change -(proj (unit p)).val.transpose = -(proj (unit (p.2, p.1))).val
  have h : (unit p : Matrix I I ℂ).transpose = unit (p.2, p.1) := by
    ext a b
    simp [unit, Matrix.transpose_apply, Matrix.single_apply, and_comm]
  rw [proj_val, proj_val, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, h,
    ← h, Matrix.trace_transpose]

/-- A linear statement on `𝔰𝔩_n` may be checked on the matrix units. -/
theorem sl_ext [Nonempty I] {X : Type*} [AddCommGroup X] [Module ℂ X] {f g : sl I ℂ →ₗ[ℂ] X}
    (h : ∀ p, f (proj (unit p)) = g (proj (unit p))) : f = g := by
  refine LinearMap.ext fun x => ?_
  rw [← proj_sl x, ← expand x.val, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, map_smul, h p]

theorem chevalley_root {n : ℕ} [NeZero n] (i j : Fin n) :
    chevalley _ (matrixRoot i j) = -matrixRoot j i := chevalley_proj (i, j)

theorem chevalley_axis {n : ℕ} [NeZero n] (i : Fin n) : chevalley _ (axis i) = -axis i :=
  chevalley_proj (i, i)

end

end VOA.AffineGeneral.MatrixCurrent
