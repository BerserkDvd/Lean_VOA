/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Modularity.SubalgebraRestriction
import VOA.Examples.HeisenbergReconstruction
import VOA.Examples.HeisenbergMoments
import VOA.Examples.VirasoroMoments
import VOA.Classification.COne.HeisenbergCoset

#print axioms VOA.QuotVOA.homogeneous_mem_of_L0_stable
#print axioms VOA.piHom_mem_of_L0_stable
#print axioms VOA.IsVirasoroVector.self_product
#print axioms VOA.IsVirasoroVector.of_products
#print axioms VOA.heisenbergTensor_virasoro
#print axioms VOA.VOASubalgebra.toVOA_eq_restriction
#print axioms VOA.ModeCommutant.regular_iff_commute
#print axioms VOA.ModeCommutant.triple_commutant
#print axioms VOA.ModeCommutant.commutant_iterProdSpan
#print axioms VOA.ModeCommutant.simple_of_lowering_modes
#print axioms VOA.ModeCommutant.simple_of_currents
#print axioms VOA.ModeCommutant.Denominator.of_generators
#print axioms VOA.ModeCommutant.Denominator.coset
#print axioms VOA.ModeCommutant.Denominator.isVOAHom_subtype
#print axioms VOA.ModeCommutant.Denominator.grading_eq
#print axioms VOA.IsVOAHom.map_grading_of_conformal
#print axioms VOA.VacuumMoments.probe_injective
#print axioms VOA.VacuumMoments.reconstruct_with_probes
#print axioms VOA.VacuumMoments.reconstruct_conformal
#print axioms VOA.VacuumMoments.ker_probe_eq_maxGradedIdeal
#print axioms VOA.VacuumMoments.reconstruct_quotients
#print axioms VOA.VacuumMoments.moment_eq_of_mode_commutators
#print axioms VOA.VacuumMoments.stress_moments
#print axioms VOA.VacuumMoments.Family.moments_of_modes
#print axioms VOA.VacuumMoments.Family.reconstruct_conformal_at
#print axioms VOA.VacuumMoments.Family.reconstruct_quotients_at
#print axioms VOA.RationalFamily.determines_of_polynomials
#print axioms VOA.RationalFamily.determines_of_grid
#print axioms VOA.RationalFamily.determines_of_infinite
#print axioms VOA.heisenbergVOA_isSimple
#print axioms VOA.heisenbergVOA_strongly_generated
#print axioms VOA.HeisenbergMoments.rationalMoments
#print axioms VOA.HeisenbergMoments.rationalMoments_via_modes
#print axioms VOA.HeisenbergMoments.recognize
#print axioms VOA.HeisenbergCoset.denominator
#print axioms VOA.HeisenbergCoset.other_product
#print axioms VOA.HeisenbergCoset.reconstruct_coset
#print axioms VOA.VirasoroMoments.kernel
#print axioms VOA.VirasoroMoments.identify_quotient
#print axioms VOA.VirasoroMoments.simple_zero
#print axioms VOA.VirasoroMoments.invisible_stress
#print axioms VOA.ModeCommutant.commutant_singleton_eq
#print axioms VOA.Classification.COne.DMCOne.IsHeisVector.virasoro
#print axioms VOA.Classification.COne.DMCOne.IsHeisVector.denominator

/- Exercise both family comparison theorems on the charge-zero quotient.
A singleton base tests all hypotheses with no interpolation step. -/
namespace CosetReconstructionTests

open VOA VOA.VacuumMoments VOA.VirasoroMoments VOA.VirSimple VOA.VirModule VOA.QuotVOA

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def fibre (W : VertexOperatorAlgebra V) (hv : W.vacuum ≠ 0) :
    Family Unit (fun _ : Unit => V) where
  alg _ := W
  gen _ := mark W
  nonzero _ := hv

private theorem scalar_simple : trivialVOAℂ.IsSimple :=
  ⟨top_ne_bot, fun I _ => IsSimpleOrder.eq_bot_or_eq_top I⟩

private theorem scalar_cyclic : Cyclic trivialVOAℂ (mark trivialVOAℂ) := by
  obtain ⟨e, ⟨hh, hω⟩, _⟩ := simple_zero
  have hc := (simple_cyclic 0).map hh e.surjective
  have hm : e.toLinearMap ∘ mark (virasoroSimple 0) = mark trivialVOAℂ :=
    funext fun _ => hω
  rwa [hm] at hc

private abbrev scalars := fibre trivialVOAℂ scalar_simple.vacuum_ne_zero

private theorem agrees (W : VertexOperatorAlgebra V) (hv : W.vacuum ≠ 0) (hc : W.centralCharge = 0) :
    (fibre W hv).AgreeOnSamples scalars Set.univ :=
  fun w => ⟨_, determines_univ _, fun _ _ => stress_moments hv _ hc w⟩

example : ∃! e : (VirUniv 0 ⧸ maxIdealVir 0) ≃ₗ[ℂ] ℂ,
    IsVOAHom (virasoroSimple 0) trivialVOAℂ e.toLinearMap ∧
    (∀ i, e (mark (virasoroSimple 0) i) = mark trivialVOAℂ i) ∧
    e (virasoroSimple 0).conformalVector = trivialVOAℂ.conformalVector :=
  Family.reconstruct_conformal_at (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    (agrees (virasoroSimple 0) (virasoroSimple_vacuum_ne_zero 0) rfl) ()
    (simple_cyclic 0) scalar_cyclic (virasoroSimple_isSimple 0) scalar_simple () rfl rfl

example : ∃! e : (VirUniv 0 ⧸ maxIdealVir 0) ≃ₗ[ℂ] (ℂ ⧸ maxGradedIdeal trivialVOAℂ),
    IsVOAHom (virasoroSimple 0) (maxQuotientVOA trivialVOAℂ) e.toLinearMap ∧
    ∀ i, e (mark (virasoroSimple 0) i) = mark (maxQuotientVOA trivialVOAℂ) i :=
  Family.reconstruct_quotients_at (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    (agrees (virasoroVOA 0) (vacVec_ne_zero 0) rfl) () (cyclic 0).quotient scalar_cyclic.quotient

end
end CosetReconstructionTests

/- Also check the transitive dependencies of every declaration in the new modules. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let modules := [
    `VOA.Core.DeterminingSet,
    `VOA.Core.RationalFamily,
    `VOA.Core.VirasoroVector,
    `VOA.Core.HeisenbergVector,
    `VOA.Core.GradedVARestriction,
    `VOA.Core.ModeCommutant,
    `VOA.Core.CosetVOA,
    `VOA.Core.VacuumMoments,
    `VOA.Core.CurrentMoments,
    `VOA.Core.MomentQuotient,
    `VOA.Core.MomentFamily,
    `VOA.Modularity.SubalgebraRestriction,
    `VOA.Examples.HeisenbergCoset,
    `VOA.Examples.HeisenbergReconstruction,
    `VOA.Examples.HeisenbergMoments,
    `VOA.Examples.VirasoroMoments,
    `VOA.Classification.COne.HeisenbergCoset]
  let mut count : Nat := 0
  for mod in modules do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let extra := (← collectAxioms c).filter fun a => !allowed.contains a
      unless extra.isEmpty do
        throwError "{c} depends on {extra}"
      count := count + 1
  logInfo m!"Checked {count} declarations across {modules.length} modules."
