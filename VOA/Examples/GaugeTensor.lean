/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeComparison
import VOA.Examples.DiagonalSugawara
import VOA.Examples.CosetStressTensor
import VOA.Examples.HorizontalProjection
import VOA.Examples.Sl2GhostGround

/-! # The charge on an actual tensor product with a ghost system -/

namespace VOA.AffineGeneral.Gauging
open Sl2SemiInfinite ComplexFermion VacuumCurrents
open Module (End)
open scoped TensorProduct
noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N R : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup R] [Module ℂ R] {k l : ℂ}

/-- The superalgebras used to form the tensor product. -/
structure Space (M : Type*) [AddCommGroup M] [Module ℂ M] where
  va : SuperVertexAlgebra M
  cov : TranslationCovariant va
  par : TensorVA.ParityCompatible va
  nat : DSMor.NatSupported va.grading

def Space.tensor (U : Space M) (W : Space N) : Space (M ⊗[ℂ] N) where
  va := TensorVA.tensorSVA U.va W.va U.par W.par
    (DSMor.tensorGradingHyp_of_natSupported _ _ U.nat W.nat)
  cov := translationCovariant_tensorSVA U.cov W.cov _ _ _
  par := parityCompatible_tensorSVA _ _ _ _ _
  nat := natSupported_tensorSVA _ _ _ _ _ U.nat W.nat

/-- A realized current action. Its image need not be a freely generated
affine vacuum algebra. -/
structure Action (U : Space M) (κ : LinearMap.BilinForm ℂ 𝔤) (k : ℂ) where
  C : VacuumCurrents κ k U.va.vacuum
  real : Realized U.va C
  even : ∀ x, C.op (-1) x U.va.vacuum ∈ U.va.parity 0
  wt : ∀ x, C.op (-1) x U.va.vacuum ∈ U.va.grading 1

variable {U : Space M} {W : Space N}

namespace Action
variable (X : Action U κ k) (Z : Action W κ l)

abbrev state (x : 𝔤) := X.C.op (-1) x U.va.vacuum

theorem zero (x y : 𝔤) : X.C.op 0 x (X.state y) = X.state ⁅x,y⁆ := by
  rw [state, X.C.comm, X.C.vacuum 0 le_rfl, map_zero, zero_add,
    ite_eq_right (by omega), zero_smul, add_zero, zero_add]

theorem one (x y : 𝔤) : X.C.op 1 x (X.state y) = (k * κ x y) • U.va.vacuum := by
  rw [state, X.C.comm, X.C.vacuum 1 (by omega), map_zero, zero_add,
    show (1 + -1 : ℤ) = 0 by omega, X.C.vacuum 0 le_rfl, zero_add, ite_eq_left rfl,
    Int.cast_one, one_mul]

def tensor : Action (U.tensor W) κ (k+l) where
  C := X.C.tensor Z.C
  real n x := by
    change mode (TensorVA.tenY U.va W.va ((X.C.tensor Z.C).op (-1) x
      (U.va.vacuum ⊗ₜ[ℂ] W.va.vacuum))) n = _
    rw [tensor_tmul, map_add, mode_add]
    apply TensorProduct.ext'
    intro a d
    erw [LinearMap.add_apply, tensor_tmul X.C Z.C n x a d, ← X.real n x, ← Z.real n x]
    exact congrArg₂ (· + ·) (tenY_left_unit U.va W.va _ a d (-n-1))
      (tenY_right_unit_even U.va W.va (Z.even x) a d (-n-1))
  even x := by
    erw [tensor_tmul X.C Z.C (-1) x U.va.vacuum W.va.vacuum]
    exact Submodule.add_mem _
      (TensorVA.tmul_mem_tenParity U.va W.va (X.even x) W.va.vacuum_parity)
      (TensorVA.tmul_mem_tenParity U.va W.va U.va.vacuum_parity (Z.even x))
  wt x := by
    erw [tensor_tmul X.C Z.C (-1) x U.va.vacuum W.va.vacuum]
    apply Submodule.add_mem
    · simpa only [add_zero] using!
        tmul_mem_tenGrading_add U.va W.va (X.wt x) W.va.vacuum_mem
    · simpa only [zero_add] using!
        tmul_mem_tenGrading_add U.va W.va U.va.vacuum_mem (Z.wt x)

end Action

variable (U W) (F : Family ι W.va)

/-- Ghosts on the right, with the Koszul sign supplied by the tensor field. -/
def ghosts : Family ι (U.tensor W).va where
  translation := (U.tensor W).cov
  gen i t := U.va.vacuum ⊗ₜ[ℂ] F.gen i t
  odd i t := TensorVA.tmul_mem_tenParity U.va W.va U.va.vacuum_parity (F.odd i t)
  weight i t := by simpa only [zero_add] using!
    tmul_mem_tenGrading_add U.va W.va U.va.vacuum_mem (F.weight i t)
  product i j t s n hn := by
    change TensorVA.tenY U.va W.va _ (-n-1) _ = _
    rw [tenY_right_unit]
    have e := F.product i j t s n hn
    rw [mode_apply] at e
    rw [e]
    split
    · rfl
    · exact TensorProduct.tmul_zero _ _

omit [Fintype ι] in
theorem bare (x : M) : Gauge.Bare (ghosts U W F) (x ⊗ₜ[ℂ] W.va.vacuum) := by
  intro i t m hm
  change TensorVA.tenY U.va W.va (U.va.vacuum ⊗ₜ[ℂ] F.gen i t) (-m-1) _ = _
  rw [tenY_right_unit_field U.va W.va (F.odd i t), TensorVA.rgtF, TensorProduct.map_tmul,
    TensorVA.Ycoeff_vacuum_neg W.va _ (by omega), TensorProduct.tmul_zero]

theorem stress_tensor :
    Gauge.stress (ghosts U W F) = U.va.vacuum ⊗ₜ[ℂ] Gauge.stress F := by
  rw [Gauge.stress, Gauge.stress, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun i _ => tenY_right_unit U.va W.va _ _ _

variable {U W} (D : LieData κ ι) (X : Action U κ k) (hl : k = -(2 * D.h))

def gauge (W : Space N) (F : Family ι W.va) (hl : k = -(2 * D.h)) :
    Gauge D (ghosts U W F) where
  nat := (U.tensor W).nat
  K a := X.state (D.basis a) ⊗ₜ[ℂ] W.va.vacuum
  even a := TensorVA.tmul_mem_tenParity U.va W.va (X.even _) W.va.vacuum_parity
  wt a := by simpa only [add_zero] using!
    tmul_mem_tenGrading_add U.va W.va (X.wt (D.basis a)) W.va.vacuum_mem
  free i t a := bare U W F _ i t
  simple a j := by
    change TensorVA.tenY U.va W.va _ (-0-1) _ = _
    rw [tenY_left_unit]
    have e := X.real 0 (D.basis a)
    rw [mode_apply] at e
    rw [e, X.zero, D.generator_bracket]
    simp only [Action.state, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  double a j := by
    change TensorVA.tenY U.va W.va _ (-1-1) _ = _
    rw [tenY_left_unit]
    have e := X.real 1 (D.basis a)
    rw [mode_apply] at e
    rw [e, X.one, ← TensorProduct.smul_tmul', hl, neg_mul]
    rfl

theorem K_tmul (hl : k = -(2 * D.h)) (a : ι) (m : ℤ) (x : M) (y : N) :
    mode ((U.tensor W).va.Y ((gauge D X W F hl).K a)) m (x ⊗ₜ[ℂ] y) =
      X.C.op m (D.basis a) x ⊗ₜ[ℂ] y := by
  rw [← X.real]
  exact tenY_left_unit U.va W.va _ _ _ _

end
end VOA.AffineGeneral.Gauging
