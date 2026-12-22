/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeTensor
import VOA.Examples.DiagonalCubic
import VOA.Examples.CosetStressTensor
import VOA.Examples.InvariantCubic

/-!
# The normalized difference and its Sugawara identity

The two matter factors carry realized actions at complementary levels.
The first factor can be a superalgebra. The inverse Gram matrix is
implemented by the dual basis already present in the Lie data.
-/

namespace VOA.AffineGeneral.Gauging
open Sl2SemiInfinite ComplexFermion VacuumCurrents
open Module (End)
open scoped TensorProduct
noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N R : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup R] [Module ℂ R] {k l : ℂ}

variable {U : Space M} {W : Space N} {B : Space R}
    (D : LieData κ ι) (X : Action U κ k) (Z : Action W κ l)
    (F : Family ι B.va) (hl : k + l = -(2 * D.h)) (hk : k + D.h ≠ 0)

local notation "T" => U.tensor W
local notation "A" => gauge D (X.tensor Z) B F hl


def difference : 𝔤 →ₗ[ℂ] M ⊗[ℂ] N where
  toFun x := X.state x ⊗ₜ[ℂ] W.va.vacuum - U.va.vacuum ⊗ₜ[ℂ] Z.state x
  map_add' := by
    intros
    simp only [Action.state, map_add, LinearMap.add_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  map_smul' := by
    intros
    simp only [Action.state, map_smul, LinearMap.smul_apply, RingHom.id_apply,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]

theorem difference_zero (x y : 𝔤) :
    (X.tensor Z).C.op 0 x (difference X Z y) = difference X Z ⁅x,y⁆ := by
  change (X.C.tensor Z.C).op 0 x (X.state y ⊗ₜ[ℂ] W.va.vacuum -
    U.va.vacuum ⊗ₜ[ℂ] Z.state y) = _
  rw [map_sub, tensor_tmul, tensor_tmul, X.zero, Z.zero, X.C.vacuum 0 le_rfl,
    Z.C.vacuum 0 le_rfl, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  rfl

theorem difference_one (x y : 𝔤) :
    (X.tensor Z).C.op 1 x (difference X Z y) = ((k-l) * κ x y) • (T).va.vacuum := by
  change (X.C.tensor Z.C).op 1 x (X.state y ⊗ₜ[ℂ] W.va.vacuum -
    U.va.vacuum ⊗ₜ[ℂ] Z.state y) = _
  rw [map_sub, tensor_tmul, tensor_tmul, X.one, Z.one, X.C.vacuum 1 (by omega),
    Z.C.vacuum 1 (by omega), TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← sub_smul, ← sub_mul]
  rfl

theorem coadjoint (a i : ι) :
    ⁅D.basis a, D.dual i⁆ = -(∑ j, D.structureConstant a j i • D.dual j) := by
  have e := InvariantCubic.dual_ad D (D.basis a) (D.dual i)
  simp only [D.form_dual_coordinates] at e
  rw [← lie_skew (D.basis a) (D.dual i), ← e]
  rfl

/-- The factor is the inverse level difference `1/(k-l) = 1/(2(k+h))`. -/
def dual (hl : k + l = -(2 * D.h)) (hk : k + D.h ≠ 0) :
    Gauge.Dual (gauge D (X.tensor Z) B F hl) where
  state i := ((2 * (k + D.h))⁻¹ • difference X Z (D.dual i)) ⊗ₜ[ℂ] B.va.vacuum
  wt i := by
    have h : difference X Z (D.dual i) ∈ (T).va.grading 1 := by
      apply Submodule.sub_mem
      · simpa only [add_zero] using!
          tmul_mem_tenGrading_add U.va W.va (X.wt (D.dual i)) W.va.vacuum_mem
      · simpa only [zero_add] using!
          tmul_mem_tenGrading_add U.va W.va U.va.vacuum_mem (Z.wt (D.dual i))
    simpa only [add_zero] using! tmul_mem_tenGrading_add (T).va B.va
      (Submodule.smul_mem _ (2 * (k + D.h))⁻¹ h) B.va.vacuum_mem
  even i := by
    have h : difference X Z (D.dual i) ∈ (T).va.parity 0 :=
      Submodule.sub_mem _
        (TensorVA.tmul_mem_tenParity U.va W.va (X.even _) W.va.vacuum_parity)
        (TensorVA.tmul_mem_tenParity U.va W.va U.va.vacuum_parity (Z.even _))
    exact TensorVA.tmul_mem_tenParity (T).va B.va (Submodule.smul_mem _ _ h) B.va.vacuum_parity
  bare _ := bare T B F _
  simple a i := by
    rw [K_tmul F D (X.tensor Z) hl, map_smul, difference_zero, coadjoint, map_neg,
      map_sum, smul_neg,
      Finset.smul_sum, TensorProduct.neg_tmul, TensorProduct.sum_tmul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_comm, ← TensorProduct.smul_tmul']
    rfl
  double a i := by
    have e : k-l = 2*(k+D.h) := by linear_combination -hl
    rw [K_tmul F D (X.tensor Z) hl, map_smul, difference_one, D.pair, e]
    split
    · rw [mul_one, inv_smul_smul₀ (mul_ne_zero two_ne_zero hk)]
      rfl
    · rw [mul_zero, zero_smul, smul_zero, TensorProduct.zero_tmul]

private theorem expand :
    (∑ i, (X.tensor Z).C.op (-1) (D.basis i) (difference X Z (D.dual i))) =
      (∑ i, X.C.op (-1) (D.basis i) (X.state (D.dual i))) ⊗ₜ[ℂ] W.va.vacuum -
      U.va.vacuum ⊗ₜ[ℂ] (∑ i, Z.C.op (-1) (D.basis i) (Z.state (D.dual i))) := by
  have cross : ∑ i, X.state (D.basis i) ⊗ₜ[ℂ] Z.state (D.dual i) =
      ∑ i, X.state (D.dual i) ⊗ₜ[ℂ] Z.state (D.basis i) := by
    apply InvariantCubic.dual_exchange D (fun x y => X.state x ⊗ₜ[ℂ] Z.state y)
    · intro y
      constructor <;> intros <;>
        simp [Action.state, TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
    · intro x
      constructor <;> intros <;> simp [Action.state, TensorProduct.tmul_add]
  have step (i : ι) :
      (X.tensor Z).C.op (-1) (D.basis i) (difference X Z (D.dual i)) =
      X.C.op (-1) (D.basis i) (X.state (D.dual i)) ⊗ₜ[ℂ] W.va.vacuum +
      X.state (D.dual i) ⊗ₜ[ℂ] Z.state (D.basis i) -
      (X.state (D.basis i) ⊗ₜ[ℂ] Z.state (D.dual i) +
       U.va.vacuum ⊗ₜ[ℂ] Z.C.op (-1) (D.basis i) (Z.state (D.dual i))) := by
    change (X.C.tensor Z.C).op (-1) _ (_ ⊗ₜ[ℂ] _ - _ ⊗ₜ[ℂ] _) = _
    rw [map_sub, tensor_tmul, tensor_tmul]
  simp only [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, cross]
  abel

theorem quad :
    (dual D X Z F hl hk).quad = (sugawara D X.C ⊗ₜ[ℂ] W.va.vacuum +
      U.va.vacuum ⊗ₜ[ℂ] sugawara D Z.C) ⊗ₜ[ℂ] B.va.vacuum := by
  have step (i : ι) : mode (((T).tensor B).va.Y ((A).K i)) (-1) ((dual D X Z F hl hk).state i) =
      ((2*(k+D.h))⁻¹ • (X.tensor Z).C.op (-1) (D.basis i) (difference X Z (D.dual i)))
        ⊗ₜ[ℂ] B.va.vacuum := by
    exact (K_tmul F D (X.tensor Z) hl i (-1)
      ((2 * (k + D.h))⁻¹ • difference X Z (D.dual i)) B.va.vacuum).trans
      (congrArg (fun z => z ⊗ₜ[ℂ] B.va.vacuum) (map_smul _ _ _))
  have e : 2*(l+D.h) = -(2*(k+D.h)) := by linear_combination 2*hl
  rw [Gauge.Dual.quad]
  simp only [step, ← TensorProduct.sum_tmul]
  congr 1
  rw [← Finset.smul_sum, expand, smul_sub, sugawara, sugawara, e, inv_neg, neg_smul,
    TensorProduct.tmul_neg, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, sub_eq_add_neg]

end
end VOA.AffineGeneral.Gauging
