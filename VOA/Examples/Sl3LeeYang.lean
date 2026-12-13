/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3Quadratic
import VOA.Examples.ProjectedSugawara
import VOA.Examples.Sl3CosetVOA
import VOA.Examples.LeeYangCosetIdentification

/-!
# The diagonal sl₃ coset at level −3/2 is the Lee–Yang VOA

Vacuum projection detects the level-four Virasoro relation without
normalizing a cubic field at the exceptional charge. The relation
implies generation and simplicity of the full commutant. It also
forces the unnormalized cubic to vanish.
-/

namespace VOA.LeeYangRecognition
open VacuumMoments VirasoroMoments
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {V : VertexOperatorAlgebra M} {W : VertexOperatorAlgebra N}

/-- Transfer the weight-four identity through a linear vacuum projection.
No compatibility of the projection with general vertex products is assumed. -/
theorem projected_relation (P : M →ₗ[ℂ] N) (hi : Function.Injective P)
    (hv : P V.vacuum = W.vacuum)
    (ht : ∀ x, P (V.L (-1) x) = W.L (-1) (P x))
    (Q : Module.End ℂ N) (r a : ℂ)
    (hm : ∀ x, P (V.L (-2) x) = W.L (-2) (P x) - r • Q (P x))
    (h0 : Q W.vacuum = a • W.conformalVector)
    (h4 : (5 * r) • Q W.conformalVector = (5 : ℂ) • W.L (-2) W.conformalVector -
      (3 : ℂ) • W.L (-4) W.vacuum) : Relation V := by
  have he : V.L (-2) V.vacuum = V.conformalVector := V.smul_vacuum_neg_one _
  have hs : P V.conformalVector = (1-r*a) • W.conformalVector := by
    rw [← he,hm,hv,h0,show W.L (-2) W.vacuum = W.conformalVector from W.smul_vacuum_neg_one _]
    module
  have hf : P (V.L (-4) V.vacuum) = (1-r*a) • W.L (-4) W.vacuum := by
    have e := congrArg P (fourth V)
    rw [ht,ht,hs,map_smul,map_smul,map_smul,fourth W] at e
    linear_combination (norm := module) (-1/2 : ℂ) • e
  unfold Relation
  apply hi
  rw [he,map_smul,map_smul,hm,hs,hf,map_smul,map_smul]
  linear_combination (norm := module) (r*a-1) • h4

theorem primary_zero (hr : Relation V) {d : ℤ} (hd : 0 < d) {x : M}
    (hx : V.L 0 x = (d : ℂ) • x) (hp : ∀ n : ℤ, 0 < n → V.L n x = 0) : x = 0 := by
  have hg : x ∈ V.grading d := by
    rw [Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff]
    exact hx
  apply (Submodule.mem_bot ℂ).mp
  refine lowest_mem hr hd hg ⊥ ?_ ?_
  · intro i y hy
    rw [Submodule.mem_bot] at hy
    rw [hy,PreVertexAlgebra.smul_zero_right]
    exact Submodule.zero_mem _
  intro i hi
  have e := hp (i-1) (by omega)
  rw [V.L_def,sub_add_cancel] at e
  exact (Submodule.mem_bot ℂ).mpr e

/-- A primary detected in an ambient algebra vanishes if the restricted
Virasoro action satisfies the Lee–Yang relation. -/
theorem restricted_primary_zero (U : SuperVertexAlgebra M) (ω : M) (S : Submodule ℂ M)
    (Z : VertexOperatorAlgebra S) (hm : ∀ m x, (Z.L m x).val = mode (U.Y ω) (m + 1) x.val)
    (hr : Relation Z) {x : M} (hx : x ∈ S)
    (hp : AffineGeneral.VacuumCurrents.PrimaryThree U ω x) : x = 0 := by
  have e : (⟨x,hx⟩ : S) = 0 := by
    apply primary_zero hr (by decide : (0 : ℤ) < 3)
    · apply Subtype.ext
      rw [hm,Int.cast_ofNat]
      exact hp.1
    · intro n hn
      apply Subtype.ext
      rw [hm]
      exact hp.2 n hn
  exact congrArg Subtype.val e

theorem unique_equiv (hv : V.vacuum ≠ 0) (hw : W.vacuum ≠ 0)
    (h : Relation V) (g : Relation W) (hc : V.centralCharge = W.centralCharge) :
    ∃! e : M ≃ₗ[ℂ] N, IsVOAHom V W e.toLinearMap ∧
      e V.conformalVector = W.conformalVector := by
  obtain ⟨e,⟨he,hm⟩,hu⟩ := reconstruct (cyclic h) (cyclic g) (simple hv h) (simple hw g)
    (stress_moments _ _ hc)
  exact ⟨e,⟨he,hm ()⟩,fun f hf => hu f ⟨hf.1,fun _ => hf.2⟩⟩

end
end VOA.LeeYangRecognition

namespace VOA.Sl3CubicCoset
open AffineGeneral AffineGeneral.VacuumCurrents
open Module (End finrank)
open scoped TensorProduct
noncomputable section

open VacuumMoments DiagonalProjection LeeYangRecognition LeeYangTransferAssembly
open VirModule VirSimple LeeYang
namespace Boundary

abbrev level : ℂ := -3/2
theorem regular : level + 3 ≠ 0 := by norm_num [level]
theorem diagonal_regular : level + 4 ≠ 0 := by norm_num [level]

local notation "V₀" => simpleVOA sl3Data level regular
local notation "W₁" => levelOneVOA
local notation "A" => simple sl3Data level regular
local notation "B" => levelOneAction
local notation "J" => VacuumCurrents.tensor A B
local notation "C" => simpleCoset level regular diagonal_regular
local notation "Q" => creationSquare sl3Data B
local notation "H" => Vacuum sl3Data 1 ⧸ maxIdeal sl3Data 1 level_one

abbrev Space := ↥((J).invariants)

private theorem left_nonzero : (V₀).vacuum ≠ 0 :=
  (simpleVOA_isSimple sl3Data level regular).vacuum_ne_zero

def projection : Space →ₗ[ℂ] H :=
  (project (bra V₀ left_nonzero)).comp (J).invariants.subtype

theorem projection_injective : Function.Injective projection :=
  simple_project_injective sl3Data W₁ B level regular

theorem projection_vacuum : projection (C).vacuum = (W₁).vacuum := by
  change project (bra V₀ left_nonzero) ((V₀).vacuum ⊗ₜ[ℂ] (W₁).vacuum) = _
  rw [project_tmul,bra_vacuum,one_smul]

theorem nonzero : (C).vacuum ≠ 0 := by
  intro h
  exact (simpleVOA_isSimple sl3Data 1 level_one).vacuum_ne_zero
    (projection_vacuum.symm.trans ((congrArg projection h).trans (map_zero _)))

set_option maxRecDepth 4096 in
theorem projection_modes :
    (∀ x, projection ((C).L (-1) x) = (W₁).L (-1) (projection x)) ∧
    (∀ x, projection ((C).L (-2) x) = (W₁).L (-2) (projection x) -
      (1/5 : ℂ) • Q (projection x)) :=
  projected_modes sl3Data V₀ W₁ A B (simple_realized sl3Data level regular)
    (simple_realized sl3Data 1 level_one) (simple_weightOne sl3Data level regular)
    left_nonzero C (fun _ _ => rfl) (1/5) (by norm_num [level,show sl3Data.h = 3 from rfl])

private theorem scaled {X : Type*} [AddCommGroup X] [Module ℂ X] {a b : X}
    (h : a = b) : (5 * (1/5) : ℂ) • a = b := by
  rw [show (5 : ℂ)*(1/5) = 1 by norm_num,one_smul,h]

theorem level_four_null : Relation C := by
  refine projected_relation (V := C) (W := W₁) projection projection_injective
    projection_vacuum projection_modes.1 Q (1/5) 8 projection_modes.2 ?_ ?_
  · rw [creationSquare_vacuum sl3Data B level_one, ← simple_sugawara sl3Data 1 level_one]
    norm_num [show sl3Data.h = 3 from rfl]
  · exact scaled level_one_quadratic

theorem central_charge : (C).centralCharge = leeYangC := by
  rw [simpleCoset_charge]
  norm_num [charge,level,leeYangC]

theorem coset_simple : (C).IsSimple := LeeYangRecognition.simple nonzero level_four_null

set_option maxRecDepth 4096 in
/-- The unscaled cubic already vanishes in the product of simple factors. -/
theorem cubic_zero :
    tensorCubic sl3Data (traceCubic (Fin 3)) A B = 0 := by
  have hd : sl3Data.h ≠ 0 := by change (3 : ℂ) ≠ 0; norm_num
  exact restricted_primary_zero (ambient V₀ W₁) (cosetOmega sl3Data V₀ W₁ A B)
    (J).invariants C (fun _ _ => rfl) level_four_null
    (tensorCubic_mem sl3Data (traceCubic (Fin 3)) hd A B)
    (tensorCubic_primary sl3Data (traceCubic (Fin 3)) V₀ W₁ A B hd
      (simple_realized sl3Data level regular) (simple_realized sl3Data 1 level_one)
      (simple_covariant sl3Data level regular) (simple_covariant sl3Data 1 level_one))

theorem spin_three_zero (r : ℂ) : simpleSpinThree level regular r = 0 := by
  apply Subtype.ext
  exact (congrArg (r • ·) cubic_zero).trans (smul_zero _)

theorem identification :
    ∃! e : Space ≃ₗ[ℂ] LeeYangSpace,
      IsVOAHom C (virasoroSimple leeYangC) e.toLinearMap ∧
      e (C).conformalVector = (virasoroSimple leeYangC).conformalVector :=
  LeeYangRecognition.identify nonzero level_four_null central_charge

theorem rank_two_to_one :
    ∃! e : Space ≃ₗ[ℂ] Sl2CosetConcrete.CosetSpace,
      IsVOAHom C Sl2CosetConcrete.cosetVOA e.toLinearMap ∧
      e (C).conformalVector = Sl2CosetConcrete.cosetVOA.conformalVector :=
  unique_equiv nonzero LeeYangTransferAssembly.coset_simple.vacuum_ne_zero
    level_four_null Sl2CosetConcrete.coset_level_four_null central_charge

end Boundary
end
end VOA.Sl3CubicCoset
