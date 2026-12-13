/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixTraceTensor
import VOA.Examples.AffineVacuumCurrents

/-!
# Special linear current algebras with the ordinary trace pairing

The traceless projections of the matrix units form a redundant dual
system. Its adjoint Casimir gives the normalization for all ranks.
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

def form (ι : Type*) [Fintype ι] [DecidableEq ι] : LinearMap.BilinForm ℂ (sl ι ℂ) where
  toFun x :=
    { toFun := fun y => tr (x.val * y.val)
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp }
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp

theorem form_apply (x y : S) : form ι x y = tr (x.val * y.val) := rfl

theorem invariant : (form ι).IsInvariant where
  symm x y := Matrix.trace_mul_comm x.val y.val
  invariant x y z := by
    simp only [form_apply, sl_bracket, sub_mul, mul_sub, Matrix.trace_sub]
    rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm y.val (x.val * z.val), mul_assoc]

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem card_ne : N ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := ι))

def proj : M →ₗ[ℂ] S where
  toFun X := ⟨X - (tr X / N) • 1, by
    change tr (X - (tr X / N) • (1 : M)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ card_ne, sub_self]⟩
  map_add' X Y := by
    apply Subtype.ext
    change X+Y - (tr (X+Y)/N) • (1 : M) = X - _ + (Y - _)
    rw [Matrix.trace_add, add_div, add_smul]
    abel
  map_smul' c X := by
    apply Subtype.ext
    change c • X - (tr (c • X)/N) • (1 : M) = c • (X - (tr X / N) • 1)
    rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]

theorem proj_val (X : M) : (proj X).val = X - (tr X / N) • (1 : M) := rfl

@[simp] theorem proj_sl (x : S) : proj x.val = x := by
  apply Subtype.ext
  simp [proj_val, show tr x.val = 0 from x.property]

theorem proj_lie (x : S) (Y : M) : ⁅x,proj Y⁆.val = x.val * Y - Y * x.val := by
  rw [sl_bracket, proj_val, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

theorem lie_proj (x : S) (Y : M) : ⁅x,proj Y⁆ = proj (x.val * Y - Y * x.val) := by
  rw [← proj_lie, proj_sl]

theorem pair_proj (x : S) (Y : M) : form ι x (proj Y) = tr (x.val * Y) := by
  rw [form_apply, proj_val, mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub,
    Matrix.trace_smul, show tr x.val = 0 from x.property, smul_zero, sub_zero]

theorem recover (x : S) :
    ∑ p : ι × ι, form ι x (proj (unit p)) • proj (unit p.swap) = x := by
  simp_rw [pair_proj]
  have e := congrArg proj (expand_dual x.val)
  simpa only [map_sum, map_smul, proj_sl] using e

theorem nondegenerate : LinearMap.BilinForm.Nondegenerate (form ι) := by
  have h : (form ι).SeparatingLeft := by
    intro x hx
    simpa only [hx, zero_smul, Finset.sum_const_zero] using (recover x).symm
  exact ⟨h, fun x hx => h x fun y => (invariant.symm x y).trans (hx y)⟩

theorem adjoint (x : S) :
    ∑ p : ι × ι, ⁅proj (unit p.swap),⁅proj (unit p),x⁆⁆ = (2*N) • x := by
  have step (a b : M) :
      ⁅proj b,⁅proj a,x⁆⁆.val =
      (x.val*a-a*x.val)*b - b*(x.val*a-a*x.val) := by
    rw [← lie_skew (proj a) x, lie_neg, ← lie_skew (proj b), neg_neg, proj_lie, proj_lie]
  have e := channel x.val 1 x.property
  simp only [one_mul, Matrix.trace_one, show tr x.val = 0 from x.property,
    zero_smul, sub_zero] at e
  let v : S →ₗ[ℂ] M := (sl ι ℂ).subtype
  apply Subtype.ext
  change v (∑ p : ι × ι, ⁅proj (unit p.swap),⁅proj (unit p),x⁆⁆) = v ((2*N) • x)
  rw [map_sum, map_smul]
  change (∑ p : ι × ι, ⁅proj (unit p.swap),⁅proj (unit p),x⁆⁆.val) = (2*N) • x.val
  simp_rw [step]
  rw [e, two_mul, add_smul]

/-- Contracting a bilinear map against the traceless matrix units
agrees with the ordinary dual-basis contraction. -/
theorem change_basis {α : Type*} [Fintype α] [DecidableEq α] (D : LieData (form ι) α)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (f : S → S → V)
    (hf : ∀ y, IsLinearMap ℂ fun a => f a y) (hg : ∀ a, IsLinearMap ℂ (f a)) :
    ∑ i, f (D.basis i) (D.dual i) =
      ∑ p : ι × ι, f (proj (unit p)) (proj (unit p.swap)) := by
  have e (a b : S) :
      f a b = ∑ i, form ι a (D.dual i) • f (D.basis i) b := by
    have t := congrArg ((hf b).mk' _) (D.reconstruct a)
    simp only [map_sum, map_smul, ← D.form_dual_coordinates,
      LieData.generator, LieData.dualGenerator] at t
    exact t.symm
  conv_rhs => arg 2; ext p; rw [e]
  rw [Finset.sum_comm (f := fun (p : ι × ι) i => form ι (proj (unit p))
    (D.dual i) • f (D.basis i) (proj (unit p.swap)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t := congrArg ((hg (D.basis i)).mk' _) (recover (D.dual i))
  simp only [map_sum, map_smul, invariant.symm (D.dual i)] at t
  exact t.symm

theorem casimir {α : Type*} [Fintype α] [DecidableEq α] (D : LieData (form ι) α) (x : S) :
    ∑ i, ⁅D.basis i,⁅D.dual i,x⁆⁆ = (2*N) • x := by
  rw [change_basis D (fun a b => ⁅a,⁅b,x⁆⁆), ← adjoint]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  · intro; constructor <;> intros <;> simp [add_lie, smul_lie]
  · intro; constructor <;> intros <;> simp [add_lie, smul_lie, lie_add, lie_smul]

/-- The normalization is definitionally the cardinality of the defining index. -/
def data (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    LieData (form ι) (Fin (Module.finrank ℂ (sl ι ℂ))) :=
  let D := simpleData (sl ι ℂ) (form ι) invariant nondegenerate
  { D with h := Fintype.card ι, casimir := casimir D }

end
end VOA.AffineGeneral.MatrixCurrent
