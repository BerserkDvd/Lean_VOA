/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.AffineMatrixLift

/-!
# Pairing two matrix families for diagonal currents

The two moving endpoints act on opposite sides of the matrix label.
The trace contraction of their convolution is a diagonal invariant.
Negative transpose produces the companion family at any regular level.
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

/-- The mode data required of the factor with a moving defining index. -/
structure Moving (F : ℕ → A) : Prop where
  initial : ∀ X, F 0 X = tr X • v
  zero : ∀ d, Equivariant J (F d)
  one : ∀ d x X, J.op 1 x (F (d+1) X) = F d (x.val * X)

def outer : S →ₗ[ℂ] S where
  toFun x := ⟨-x.valᵀ, by
    change tr (-x.valᵀ) = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, show tr x.val = 0 from x.property,
      neg_zero]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    change -(x.val+y.val)ᵀ = -x.valᵀ + -y.valᵀ
    simp [add_comm]
  map_smul' := by
    intro c x
    apply Subtype.ext
    change -(c • x.val)ᵀ = c • (-x.valᵀ)
    simp

@[simp] theorem outer_val (x : S) : (outer x).val = -x.valᵀ := rfl
@[simp] theorem outer_outer (x : S) : outer (outer x) = x := by
  apply Subtype.ext
  simp

theorem outer_lie (x y : S) : ⁅outer x,outer y⁆ = outer ⁅x,y⁆ := by
  apply Subtype.ext
  rw [sl_bracket, outer_val, outer_val, outer_val, sl_bracket]
  simp

theorem outer_isometry (x y : S) : form ι (outer x) (outer y) = form ι x y := by
  rw [form_apply, outer_val, outer_val, neg_mul_neg, ← Matrix.transpose_mul,
    Matrix.trace_transpose, Matrix.trace_mul_comm, form_apply]

def twist : VacuumCurrents (form ι) k v where
  op n := (J.op n).comp outer
  vacuum n hn x := J.vacuum n hn _
  comm m n x y u := by
    simp only [LinearMap.comp_apply, J.comm m n (outer x) (outer y), outer_isometry, outer_lie]

theorem twist_op (m : ℤ) (x : S) : (twist J).op m (outer x) = J.op m x := by
  change J.op m (outer (outer x)) = _
  rw [outer_outer]

section
variable [Nonempty ι]

def companion (d : ℕ) : A :=
  (lift (twist J) d).comp (Matrix.transposeLinearEquiv ι ι ℂ ℂ).toLinearMap

theorem companion_apply (d : ℕ) (X : M) :
    companion J d X = lift (twist J) d Xᵀ := rfl

theorem companion_moving (hk : Regular ι k) : Moving J (companion J) where
  initial X := by rw [companion_apply, lift_zero, Matrix.trace_transpose]
  zero d x X := by
    rw [companion_apply, ← twist_op J 0, lift_equivariant _ hk d (outer x), companion_apply]
    simp [orbit]; abel
  one d x X := by
    rw [companion_apply, ← twist_op J 1, lift_one _ hk, companion_apply]
    simp

end

variable {U : Type*} [AddCommGroup U] [Module ℂ U] {u : U} {l : ℂ}
  (B : VacuumCurrents (form ι) l u)
local notation "F₀" => M →ₗ[ℂ] U

def pair (f : A) (g : F₀) : V ⊗[ℂ] U :=
  ∑ p : ι × ι, f (unit p) ⊗ₜ[ℂ] g (unit p.swap)

theorem pair_zero (f : A) (g : F₀) (hf : Equivariant J f) (hg : Equivariant B g) (x : S) :
    (J.tensor B).op 0 x (pair f g) = 0 := by
  simp only [pair, map_sum, VacuumCurrents.tensor_tmul, hf _ _, hg _ _, Finset.sum_add_distrib]
  exact neg_eq_iff_add_eq_zero.mp (by
    rw [neg_eq_iff_eq_neg]
    exact orbit_slide x (fun a b => f a ⊗ₜ[ℂ] g b)
      (by intro; constructor <;> intros <;> simp [TensorProduct.add_tmul, TensorProduct.smul_tmul'])
      (by intro; constructor <;> intros <;> simp [TensorProduct.tmul_add]))

theorem pair_slide (f : A) (g : F₀) (x : S) :
    ∑ p : ι × ι, f (unit p*x.val) ⊗ₜ[ℂ] g (unit p.swap) =
      ∑ p : ι × ι, f (unit p) ⊗ₜ[ℂ] g (x.val * unit p.swap) := by
  exact slide (fun a b => f a ⊗ₜ[ℂ] g b)
    (by intro; constructor <;> intros <;> simp [TensorProduct.add_tmul, TensorProduct.smul_tmul'])
    (by intro; constructor <;> intros <;> simp [TensorProduct.tmul_add])
    (· * x.val) (x.val * ·)
    (by intro a b; rw [mul_assoc x.val, Matrix.trace_mul_comm x.val, mul_assoc])

variable (F : ℕ → Matrix ι ι ℂ →ₗ[ℂ] U)

section
variable [Nonempty ι]

/-- Degree d of the normalized, diagonally contracted series. -/
def coefficient (d : ℕ) : V ⊗[ℂ] U :=
  (Fintype.card ι : ℂ)⁻¹ • (∑ r ∈ Finset.range (d+1), pair (lift J r) (F (d-r)))

private theorem cancel_one (hk : Regular ι k) (hF : Moving B F) (d : ℕ) (x : S) :
    (J.tensor B).op 1 x (coefficient J F d) = 0 := by
  simp only [coefficient, pair, map_smul, map_sum, VacuumCurrents.tensor_tmul,
    Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun r => ∑ p : ι × ι,
      J.op 1 x (lift J r (unit p)) ⊗ₜ[ℂ] F (d-r) (unit p.swap)),
    Finset.sum_range_succ (fun r => ∑ p : ι × ι,
      lift J r (unit p) ⊗ₜ[ℂ] B.op 1 x (F (d-r) (unit p.swap)))]
  simp only [Nat.sub_self, hF.initial, lift_zero, map_smul, J.vacuum 1 (by decide),
    B.vacuum 1 (by decide), smul_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  suffices e : ∀ r ∈ Finset.range d,
      (∑ p : ι × ι, J.op 1 x (lift J (r+1) (unit p)) ⊗ₜ[ℂ] F (d-(r+1)) (unit p.swap)) +
      (∑ p : ι × ι, lift J r (unit p) ⊗ₜ[ℂ] B.op 1 x (F (d-r) (unit p.swap))) = 0 by
    rw [Finset.sum_eq_zero e, smul_zero]
  intro r hr
  have h : r < d := Finset.mem_range.mp hr
  rw [show d-r = d-(r+1)+1 by omega]
  simp only [lift_one J hk, hF.one, TensorProduct.neg_tmul, Finset.sum_neg_distrib]
  rw [pair_slide, neg_add_cancel]

end

/-- Every coefficient is in the joint kernel of all nonnegative diagonal modes. -/
theorem coefficient_mem [Nontrivial ι] (hk : Regular ι k) (hF : Moving B F) (d : ℕ) :
    coefficient J F d ∈ (J.tensor B).invariants := by
  rw [VacuumCurrents.mem_iff _ (data ι) card_ne]
  refine ⟨fun x => ?_, cancel_one J B F hk hF d⟩
  rw [coefficient, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
  exact fun r _ => pair_zero J B _ _ (lift_equivariant J hk r) (hF.zero _) x

end
end VOA.AffineGeneral.MatrixCurrent
