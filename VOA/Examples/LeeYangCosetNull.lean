/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2LevelOneQuadratic
import VOA.Examples.LeeYangRecognition
import VOA.Examples.Sl2CosetConcreteVOA

/-!
# Vacuum projection in the diagonal Lee–Yang coset

The projection is linear and injective. It intertwines translations, while
the minus-second Virasoro mode has a quadratic correction from the diagonal
Sugawara tensor.
-/

namespace VOA.Sl2CosetConcrete

open VacuumMoments DiagonalProjection Sl2DiagonalProjection Sl2Coset
open scoped TensorProduct

noncomputable section

private theorem first_vacuum_ne_zero : AVOA.vacuum ≠ 0 := aVacuum_ne_zero

/-- Vacuum contraction on the ambient tensor product. -/
def ambientProjection : ASpace ⊗[ℂ] BSpace →ₗ[ℂ] BSpace :=
  project (bra AVOA first_vacuum_ne_zero)

/-- The restriction to the existing coset carrier. -/
def cosetProjection : CosetSpace →ₗ[ℂ] BSpace :=
  ambientProjection.comp (cosetSubspace diagonalAction.toAffineSl2Action).subtype

theorem cosetProjection_injective : Function.Injective cosetProjection := by
  intro x y h
  apply projection_injective ALevel aNoncritical bAction.toAffineSl2Action
    bParityCompatible abTensorGrading
  exact Subtype.ext h

theorem cosetProjection_vacuum : cosetProjection cosetVOA.vacuum = BVOA.vacuum := by
  change project (bra AVOA first_vacuum_ne_zero) (AVOA.vacuum ⊗ₜ[ℂ] BVOA.vacuum) = _
  rw [project_tmul, bra_vacuum, one_smul]

private theorem ambient_negative (x : ASpace ⊗[ℂ] BSpace) {n : ℤ} (hn : n ≤ 0) :
    ambientProjection (mode (abSVA.Y ambientConformal) n x) =
      mode (BVOA.Y BVOA.conformalVector) n (ambientProjection x) := by
  change ambientProjection (mode (TensorVA.tenY ASVA BSVA (tensorConformal AVOA BVOA)) n x) = _
  rw [tensorConformal_mode]
  induction x using TensorProduct.inductionOn with
  | tmul v u =>
    have hz : bra AVOA first_vacuum_ne_zero (AVOA.smul AVOA.conformalVector n v) = 0 := by
      apply (RigidBridge.vacCoeff_eq_iff first_vacuum_ne_zero _ _).mpr
      have e := ModeCommutant.mode_piHom AVOA.conformal_mem n (n-1) v
      have hw := piHom_mem AVOA (n-1) v
      rw [AVOA.positivity _ (by omega), Submodule.mem_bot] at hw
      rw [hw, PreVertexAlgebra.smul_zero_right, show (2 : ℤ)+(n-1)-n-1=0 by omega] at e
      rw [zero_smul]
      exact e.symm
    change bra AVOA first_vacuum_ne_zero (mode (AVOA.Y AVOA.conformalVector) n v) = 0 at hz
    simp only [ambientProjection, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add, project_tmul, hz, zero_smul, zero_add, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem project_translation (x : CosetSpace) :
    cosetProjection (cosetVOA.L (-1) x) = BVOA.L (-1) (cosetProjection x) := by
  change ambientProjection (mode (abSVA.Y cosetOmega) 0 x.val) = _
  rw [cosetOmega_zero_mode _ x.property, ← ambientConformal_zero_mode]
  exact ambient_negative _ le_rfl

theorem project_minus_two (x : CosetSpace) :
    cosetProjection (cosetVOA.L (-2) x) =
      BVOA.L (-2) (cosetProjection x) -
      (3/10 : ℂ) • quadraticCreation bAction.toAffineSl2Action (cosetProjection x) := by
  change ambientProjection (mode (abSVA.Y cosetOmega) (-1) x.val) = _
  rw [cosetOmega, map_sub, mode_sub, LinearMap.sub_apply, map_sub,
    ambient_negative _ (by decide)]
  have h := project_sugawara bAction.toAffineSl2Action ALevel aNoncritical
    bParityCompatible abTensorGrading diagonalAction.translation (x := x.val) x.property
  have hs : (2 * (ALevel + 1 + 2))⁻¹ = (3/10 : ℂ) := by rw [aLevel_eq]; norm_num
  rw [hs] at h
  have hd : diagonalSugawara = sugawaraState
      (Sl2SemiInfinite.tensorAffineAction (simpleAction ALevel aNoncritical).toAffineSl2Action
      bAction.toAffineSl2Action aParityCompatible bParityCompatible abTensorGrading) := by
    change (2 * ((-4 / 3 : ℂ) + 1 + 2))⁻¹ • quadraticState diagonalAction.toAffineSl2Action =
      (2 * (ALevel + 1 + 2))⁻¹ • _
    conv_lhs => lhs; rw [← aLevel_eq]
    rfl
  rw [hd]
  exact congrArg (fun z => BVOA.L (-2) (cosetProjection x) - z) h

section Factorization

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
    {P : V →ₗ[ℂ] BSpace} {r : ℂ} (hv : P W.vacuum = BVOA.vacuum)
    (ht : ∀ x, P (W.L (-1) x) = BVOA.L (-1) (P x))
    (hm : ∀ x, P (W.L (-2) x) =
      BVOA.L (-2) (P x) - r • quadraticCreation bAction.toAffineSl2Action (P x))

include hv hm

theorem project_stress : P W.conformalVector = (1-6*r) • BVOA.conformalVector := by
  have e := hm W.vacuum
  rw [hv, show W.L (-2) W.vacuum = W.conformalVector from W.smul_vacuum_neg_one _,
    show BVOA.L (-2) BVOA.vacuum = BVOA.conformalVector from BVOA.smul_vacuum_neg_one _] at e
  have hq : quadraticCreation bAction.toAffineSl2Action BVOA.vacuum =
      (6 : ℂ) • BVOA.conformalVector := quadratic_vac bAction.toAffineSl2Action bAction_sugawara
  rw [e, hq]
  module

include ht

theorem project_fourth : P (W.L (-4) W.vacuum) = (1-6*r) • BVOA.L (-4) BVOA.vacuum := by
  have e := congrArg P (LeeYangRecognition.fourth W)
  rw [ht, ht, project_stress hv hm, map_smul, map_smul, map_smul,
    LeeYangRecognition.fourth BVOA] at e
  linear_combination (norm := module) (-1/2 : ℂ) • e

/-- Projection of the weight-four Virasoro quasiprimary for any quadratic correction
coefficient. At diagonal level k+1 the coefficient is r = 1/(2(k+3)). -/
theorem project_quasiprimary :
    P ((5 : ℂ) • W.L (-2) (W.L (-2) W.vacuum) - (3 : ℂ) • W.L (-4) W.vacuum) =
    ((1-6*r) * (1-10*r/3)) •
      ((5 : ℂ) • BVOA.L (-2) BVOA.conformalVector - (3 : ℂ) • BVOA.L (-4) BVOA.vacuum) := by
  rw [show W.L (-2) W.vacuum = W.conformalVector from W.smul_vacuum_neg_one _,
    map_sub, map_smul, map_smul, hm, project_stress hv hm, project_fourth hv ht hm,
    map_smul, map_smul]
  have e : (10 : ℂ) • BVOA.L (-2) BVOA.conformalVector - (6 : ℂ) • BVOA.L (-4) BVOA.vacuum =
      (3 : ℂ) • quadraticCreation bAction.toAffineSl2Action BVOA.conformalVector :=
    level_one_quadratic bNoncritical
  linear_combination (norm := module) (5*r*(1-6*r)/3) • e

end Factorization

/-- The weight-four singular vector vanishes in the commutant itself. -/
theorem coset_level_four_null :
    (5 : ℂ) • cosetVOA.L (-2) (cosetVOA.L (-2) cosetVOA.vacuum) =
      (3 : ℂ) • cosetVOA.L (-4) cosetVOA.vacuum := by
  apply cosetProjection_injective
  have h := project_quasiprimary cosetProjection_vacuum project_translation project_minus_two
  rw [map_sub, show (1-6*(3/10 : ℂ)) * (1-10*(3/10)/3) = 0 by norm_num, zero_smul] at h
  exact sub_eq_zero.mp h

end
end VOA.Sl2CosetConcrete
