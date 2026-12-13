/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixEndpointGrading

/-!
# The coefficient of degree two and the Sugawara difference

The scalar projection of the degree-one coefficient vanishes. For
two affine vacuum modules the degree-two coefficient is a multiple
of the coset conformal vector.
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

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V} {k : ℂ}
  (J : VacuumCurrents (form ι) k v)
local notation "A" => M →ₗ[ℂ] V

open scoped Matrix
variable [Nonempty ι]

open VacuumCurrents

@[simp] theorem proj_one : proj (1 : M) = 0 := by
  apply Subtype.ext
  rw [proj_val, Matrix.trace_one, div_self card_ne, one_smul, sub_self]
  rfl

omit [Nonempty ι] [DecidableEq ι] in
theorem regular_level (hk : Regular ι k) : k ≠ 0 := by
  simpa using (hk 1 (by decide)).2

omit [Nonempty ι] [DecidableEq ι] in
theorem regular_shift (hk : Regular ι k) : k + N ≠ 0 := by
  simpa using (hk 1 (by decide)).1

theorem step_seed (r : ℕ) (X : M) :
    step J r (lift J 0) X = J.op (-(r : ℤ)) (proj X) v := by
  rw [step_apply]
  conv_rhs => rw [← expand X]
  simp only [lift_zero, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp_rw [Matrix.trace_mul_comm X]

theorem lift_first (hk : Regular ι k) (X : M) :
    lift J 1 X = -(k⁻¹ • J.op (-1) (proj X) v) := by
  have e := equation J hk 1 (unshift (k+N) X)
  rw [Nat.cast_one, one_mul, shift_unshift (regular_shift hk)
    (by rw [add_sub_cancel_right]; exact regular_level hk)] at e
  simp only [Finset.sum_range_one, Nat.sub_self, Nat.zero_add, step_seed,
    Nat.cast_one] at e
  have p : proj (unshift (k+N) X) = k⁻¹ • proj X := by
    change proj ((k+N-N)⁻¹ • (X - _ • (1 : M))) = _
    rw [map_smul, map_sub, map_smul, proj_one, smul_zero, sub_zero, add_sub_cancel_right]
  rwa [p, map_smul, LinearMap.smul_apply] at e

theorem outer_proj (X : M) : outer (proj Xᵀ) = -proj X := by
  apply Subtype.ext
  rw [outer_val, proj_val, Matrix.trace_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.transpose_one]
  rfl

theorem companion_first (hk : Regular ι k) (X : M) :
    companion J 1 X = k⁻¹ • J.op (-1) (proj X) v := by
  rw [companion_apply, lift_first _ hk]
  change -(k⁻¹ • J.op (-1) (outer (proj Xᵀ)) v) = _
  rw [outer_proj, map_neg, LinearMap.neg_apply, smul_neg, neg_neg]

def square : V :=
  ∑ p : ι × ι, J.op (-1) (proj (unit p)) (J.op (-1) (proj (unit p.swap)) v)

theorem lift_second (hk : Regular ι k) :
    lift J 2 1 = (2*k*(k+N))⁻¹ • square J := by
  have a := equation J hk 2 1
  have e : shift ((2 : ℕ) * (k+N)) (1 : M) = (2*(k+N)) • (1 : M) := by
    rw [shift_apply, Matrix.trace_one, ← add_smul, sub_add_cancel]
    norm_num
  rw [e, map_smul, Finset.sum_range_succ, Finset.sum_range_one] at a
  change (2*(k+N)) • lift J 2 1 = -(step J 1 (lift J 1) 1 + step J 2 (lift J 0) 1) at a
  rw [step_seed, proj_one, map_zero, LinearMap.zero_apply, add_zero, step_apply] at a
  simp only [one_mul, Nat.cast_one, lift_first J hk, map_neg, map_smul,
    Finset.sum_neg_distrib, ← Finset.smul_sum, neg_neg] at a
  have t : (2*(k+N)) • lift J 2 1 = k⁻¹ • square J := a
  rw [← inv_smul_smul₀ (mul_ne_zero two_ne_zero (regular_shift hk)) (lift J 2 1), t,
    smul_smul, ← mul_inv, show 2*(k+N)*k = 2*k*(k+N) by ring]

theorem twist_square : square (twist J) = square J := by
  have eq (p : ι × ι) : outer (proj (unit p)) = -proj (unit p.swap) := by
    have h : (unit p.swap)ᵀ = unit p := by simp [unit]
    exact h ▸ outer_proj (unit p.swap)
  change ∑ p : ι × ι, J.op (-1) (outer (proj (unit p)))
    (J.op (-1) (outer (proj (unit p.swap))) v) = _
  simp only [eq, Prod.swap_swap, map_neg, LinearMap.neg_apply, neg_neg]
  rw [square, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem companion_second (hk : Regular ι k) :
    companion J 2 1 = (2*k*(k+N))⁻¹ • square J := by
  rw [companion_apply, Matrix.transpose_one, lift_second _ hk, twist_square]

variable {U : Type*} [AddCommGroup U] [Module ℂ U] {u : U} {l : ℂ}
  (B : VacuumCurrents (form ι) l u)

def mixed : V ⊗[ℂ] U :=
  ∑ p : ι × ι, J.op (-1) (proj (unit p)) v ⊗ₜ[ℂ] B.op (-1) (proj (unit p.swap)) u

theorem square_tensor :
    square (J.tensor B) = square J ⊗ₜ[ℂ] u + v ⊗ₜ[ℂ] square B + (2 : ℂ) • mixed J B := by
  have flip : (∑ p : ι × ι, J.op (-1) (proj (unit p.swap)) v ⊗ₜ[ℂ]
      B.op (-1) (proj (unit p)) u) = mixed J B := by
    rw [mixed, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  simp only [square, tensor_tmul, map_add, Finset.sum_add_distrib, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]
  rw [flip, two_smul]
  unfold mixed
  abel

theorem pair_initial (f : M →ₗ[ℂ] U) :
    pair (lift J 0) f = v ⊗ₜ[ℂ] f 1 := by
  have e := congrArg f (expand_dual (1 : M))
  simp only [map_sum, map_smul, one_mul] at e
  rw [← e]
  simp only [pair, lift_zero, TensorProduct.smul_tmul, TensorProduct.tmul_sum]

theorem pair_last (f : A) :
    pair f (companion B 0) = f 1 ⊗ₜ[ℂ] u := by
  have e := congrArg f (expand (1 : M))
  simp only [map_sum, map_smul, mul_one] at e
  rw [← e]
  simp only [pair, companion_apply, lift_zero, Matrix.trace_transpose, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul]

theorem pair_first (hk : Regular ι k) (hl : Regular ι l) :
    pair (lift J 1) (companion B 1) = -((k*l)⁻¹ • mixed J B) := by
  simp only [pair, lift_first J hk, companion_first B hl, TensorProduct.neg_tmul,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, Finset.sum_neg_distrib,
    ← Finset.smul_sum, mixed, mul_inv]
  rw [smul_neg, smul_smul, mul_comm]

theorem coefficient_initial :
    coefficient J (companion B) 0 = v ⊗ₜ[ℂ] u := by
  rw [coefficient, Finset.sum_range_one, pair_initial, companion_apply,
    Matrix.transpose_one, lift_zero, Matrix.trace_one, TensorProduct.tmul_smul,
    inv_smul_smul₀ card_ne]

theorem coefficient_first (hk : Regular ι k) (hl : Regular ι l) :
    coefficient J (companion B) 1 = 0 := by
  rw [coefficient, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    pair_initial, pair_last, lift_first J hk, companion_first B hl]
  simp

theorem coefficient_second (hk : Regular ι k) (hl : Regular ι l) :
    coefficient J (companion B) 2 = N⁻¹ •
      ((2*l*(l+N))⁻¹ • (v ⊗ₜ[ℂ] square B) + -((k*l)⁻¹ • mixed J B) +
        (2*k*(k+N))⁻¹ • (square J ⊗ₜ[ℂ] u)) := by
  rw [coefficient, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.sub_zero, Nat.sub_self, pair_initial, pair_last, companion_second B hl, lift_second J hk,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  rw [show (2:ℕ)-1 = 1 by decide, pair_first J B hk hl]

theorem sugawara_square {α : Type*} [Fintype α] [DecidableEq α] (D : LieData (form ι) α) :
    sugawara D J = (2*(k+D.h))⁻¹ • square J := by
  rw [sugawara, change_basis D (fun a b => J.op (-1) a (J.op (-1) b v))]
  · rfl
  · intro; constructor <;> intros <;> simp
  · intro; constructor <;> intros <;> simp

section
variable (Z : VertexOperatorAlgebra V) (W : VertexOperatorAlgebra U)
  (X : VacuumCurrents (form ι) k Z.vacuum) (Y : VacuumCurrents (form ι) l W.vacuum)

/-- The trace-normalized quadratic coefficient is the coset stress tensor
times a scalar determined by the two levels. -/
theorem coefficient_stress {α : Type*} [Fintype α] [DecidableEq α]
    (D : LieData (form ι) α) (hd : D.h = N)
    (hk : Regular ι k) (hl : Regular ι l) (hkl : k + l + N ≠ 0)
    (hx : Z.conformalVector = sugawara D X) (hy : W.conformalVector = sugawara D Y) :
    coefficient X (companion Y) 2 = ((k+l+N)/(N*k*l)) • cosetOmega D Z W X Y := by
  have h0 := regular_level hk
  have h1 := regular_level hl
  have h2 := regular_shift hk
  have h3 := regular_shift hl
  have h4 : N ≠ 0 := card_ne
  rw [coefficient_second X Y hk hl, cosetOmega, Sl2CosetConcrete.tensorConformal, hx, hy,
    sugawara_square, sugawara_square, sugawara_square, hd, square_tensor,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  match_scalars <;> field_simp <;> ring

end

end
end VOA.AffineGeneral.MatrixCurrent
