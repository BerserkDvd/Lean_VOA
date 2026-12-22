/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.BRSTCurrent
import VOA.Examples.ConstantFields
import VOA.Examples.FreeFieldCorrelators
import VOA.Modularity.SuperZhuCommutator
import VOA.SphereCorrelators

/-! Audit the public results on correlation functions on the sphere, and check every declaration in
the new modules. -/

#print axioms VOA.SphereCorrelators.VacuumFunctional.ofCharacter
#print axioms VOA.SphereCorrelators.VacuumFunctional.ofWeightZero
#print axioms VOA.SphereCorrelators.VacuumFunctional.ofVOA
#print axioms VOA.SphereCorrelators.VacuumFunctional.ofSuperVOA
#print axioms VOA.SphereCorrelators.VacuumFunctional.map_of_weight_preserving
#print axioms VOA.SphereCorrelators.VacuumFunctional.ofVOA_smul_zero
#print axioms VOA.SphereCorrelators.MobiusVacuumFunctional.map_of_mem_ne
#print axioms VOA.SphereCorrelators.MobiusVacuumFunctional.ofVOA
#print axioms VOA.SphereCorrelators.MobiusVacuumFunctional.ofSuperVOA
#print axioms VOA.SphereCorrelators.UniqueVacuum.vacuumFunctional
#print axioms VOA.SphereCorrelators.UniqueVacuum.eq_vacuumFunctional
#print axioms VOA.SphereCorrelators.UniqueVacuum.mobius
#print axioms VOA.SphereCorrelators.UniqueVacuum.L_one_eq_zero
#print axioms VOA.SphereCorrelators.laurentSlot_injective
#print axioms VOA.SphereCorrelators.laurentInf_injective
#print axioms VOA.SphereCorrelators.eq_zero_of_regular_everywhere
#print axioms VOA.SphereCorrelators.eq_zero_of_radialCoeff
#print axioms VOA.SphereCorrelators.crossing_local_identity
#print axioms VOA.SphereCorrelators.sphereCorr
#print axioms VOA.SphereCorrelators.sphereCorr_succ
#print axioms VOA.SphereCorrelators.sphereCorr_succ_homog
#print axioms VOA.SphereCorrelators.sphereCorr_two
#print axioms VOA.SphereCorrelators.sphereCorr_mem_confRing
#print axioms VOA.SphereCorrelators.sphereCorr_unique
#print axioms VOA.SphereCorrelators.sphereCorr_perm
#print axioms VOA.SphereCorrelators.sphereCorr_insert_vacuum
#print axioms VOA.SphereCorrelators.radialCoeff_sphereCorr
#print axioms VOA.SphereCorrelators.hasSum_radialCoeff
#print axioms VOA.SphereCorrelators.hasSum_sphereCorr
#print axioms VOA.SphereCorrelators.sphereCorr_eq_iff
#print axioms VOA.SphereCorrelators.sphereCorr_eq_zero_iff
#print axioms VOA.SphereCorrelators.sphereCorr_laurentSlot
#print axioms VOA.SphereCorrelators.sphereCorr_ward
#print axioms VOA.SphereCorrelators.sphereCorr_charge_conservation
#print axioms VOA.SphereCorrelators.sphereCorr_current
#print axioms VOA.SphereCorrelators.sphereCorr_derivation
#print axioms VOA.SphereCorrelators.sphereCorr_eq_zero_of_grading
#print axioms VOA.SphereCorrelators.exists_int_of_sphereCorr_ne_zero
#print axioms VOA.SphereCorrelators.sphereCorr_L_neg_one
#print axioms VOA.SphereCorrelators.sphereCorr_sum_pderiv
#print axioms VOA.SphereCorrelators.sphereCorr_dilation_homog
#print axioms VOA.SphereCorrelators.sphereCorr_specialConformal_quasiPrimary
#print axioms VOA.SphereCorrelators.MvRat.eval_mobius
#print axioms VOA.SphereCorrelators.sphereCorr_mobius
#print axioms VOA.SphereCorrelators.sphereCorr_conformalVector
#print axioms VOA.SphereCorrelators.sphereCorr_conformalVector_primary
#print axioms VOA.SphereCorrelators.sphereCorr_two_homog
#print axioms VOA.SphereCorrelators.sphereCorr_two_conformalVector
#print axioms VOA.SphereCorrelators.sphereCorr_two_quasiPrimary_of_ne
#print axioms VOA.SphereCorrelators.sphereCorr_two_ofVOA
#print axioms VOA.SphereCorrelators.sphereCorr_three_quasiPrimary
#print axioms VOA.SphereCorrelators.exists_int_of_sphereCorr_three_ne_zero
#print axioms VOA.SphereCorrelators.sphereCorr_three_current
#print axioms VOA.SphereCorrelators.sphereCorr_three_conformalVector
#print axioms VOA.SphereCorrelators.sphereCorr_eq_of_rel
#print axioms VOA.SphereCorrelators.sphereCorr_map
#print axioms VOA.SphereCorrelators.sphereCorr_wick
#print axioms VOA.SphereCorrelators.FreeFields.sphereCorr_congr
#print axioms VOA.SphereCorrelators.FreeFields.sphereCorr_four
#print axioms VOA.SphereCorrelators.BRSTInvariant.of_weightZero
#print axioms VOA.SphereCorrelators.BRSTInvariant.ofSuperVOA
#print axioms VOA.SphereCorrelators.sphereCorr_brst
#print axioms VOA.SphereCorrelators.sphereCorr_brst_exact
#print axioms VOA.SphereCorrelators.exists_sphereCorr_eq_algebraMap_of_conformalVector_mem_imQ
#print axioms VOA.SphereCorrelators.VacuumFunctional.toCohomology
#print axioms VOA.SphereCorrelators.sphereCorr_cohomology
#print axioms VOA.SphereCorrelators.sphereCorr_cohomology_ghost
#print axioms VOA.SphereCorrelators.VacuumFunctional.toRelative
#print axioms VOA.SphereCorrelators.sphereCorr_relative
#print axioms VOA.SphereCorrelators.IsolatesVacuum.vacuumFunctional
#print axioms VOA.SphereCorrelators.IsolatesVacuum.vacuumFunctional_map
#print axioms VOA.SphereCorrelators.IsolatesVacuum.brstInvariant
#print axioms VOA.SphereCorrelators.correlatorRadical
#print axioms VOA.SphereCorrelators.le_correlatorRadical
#print axioms VOA.SphereCorrelators.mem_correlatorRadical_iff_sphereCorr_two
#print axioms VOA.SphereCorrelators.isSimple_iff_correlatorRadical_eq_bot
#print axioms VOA.SphereCorrelators.isSimple_iff_sphereCorr_two
#print axioms VOA.SphereCorrelators.correlatorRadical_ofVOA_eq_leftRadical
#print axioms VOA.SphereCorrelators.exists_linearMap_of_sphereCorr_map
#print axioms VOA.SphereCorrelators.radialCoeff_sphereCorr_eq_moment
#print axioms VOA.SphereCorrelators.sphereCorr_ofVOA_map
#print axioms VOA.SphereCorrelators.sphereCorr_maxQuotient
#print axioms VOA.SphereCorrelators.existsUnique_linearEquiv_of_sphereCorr_eq
#print axioms VOA.SphereCorrelators.existsUnique_linearEquiv_maxQuotient_of_sphereCorr_eq
#print axioms VOA.SphereCorrelators.CorrelatorSystem.ofSuperNearVOA
#print axioms VOA.SphereCorrelators.CorrelatorSystem.corr_sum_pderiv
#print axioms VOA.SphereCorrelators.CorrelatorSystem.corr_dilation
#print axioms VOA.SphereCorrelators.CorrelatorSystem.toSuperVertexAlgebra
#print axioms VOA.SphereCorrelators.CorrelatorSystem.toSuperVertexAlgebra_Y_T
#print axioms VOA.SphereCorrelators.CorrelatorSystem.exists_linearEquiv
#print axioms VOA.SphereCorrelators.CorrelatorSystem.exists_linearEquiv_ofSuperNearVOA
#print axioms VOA.SphereCorrelators.ConformalCorrelatorSystem.ofSuperNearVOA
#print axioms VOA.SphereCorrelators.ConformalCorrelatorSystem.toSuperNearVOA
#print axioms VOA.SphereCorrelators.ConformalCorrelatorSystem.toVacuumFunctional
#print axioms VOA.SphereCorrelators.ConformalCorrelatorSystem.sphereCorr_toVacuumFunctional
#print axioms VOA.SphereCorrelators.ConformalCorrelatorSystem.correlatorRadical_toVacuumFunctional
#print axioms VOA.SuperNearVOA.superSkew_mode
#print axioms VOA.SuperNearVOA.superSmul_eq_skew_Lpow
#print axioms VOA.SuperNearVOA.smul_natCast_smul
#print axioms VOA.SuperNearVOA.smul_zero_smul
#print axioms VOA.Screening.isSuperScreening_of_primary
#print axioms VOA.BRST.ofCurrent
#print axioms VOA.BRST.ofCurrent_conformalVector
#print axioms VOA.FreeFieldCorrelators.heisenberg_freeFields
#print axioms VOA.FreeFieldCorrelators.heisenberg_four
#print axioms VOA.FreeFieldCorrelators.heisenberg_two_conformalVector
#print axioms VOA.FreeFieldCorrelators.bg_freeFields
#print axioms VOA.FreeFieldCorrelators.bg_four
#print axioms VOA.FreeFieldCorrelators.bg_two_conformalVector
#print axioms VOA.FreeFieldCorrelators.sf_freeFields
#print axioms VOA.FreeFieldCorrelators.sf_four
#print axioms VOA.FreeFieldCorrelators.sf_two_conformalVector
#print axioms VOA.SupercommutativeAlgebra.nearVOA
#print axioms VOA.SupercommutativeAlgebra.sphereCorr_eq
#print axioms VOA.SupercommutativeAlgebra.brstComplex
#print axioms VOA.KoszulComplex.brstComplex
#print axioms VOA.KoszulComplex.brstComplex_Q_ne_zero
#print axioms VOA.KoszulComplex.sphereCorr_cohomology_eq

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let modules := [
    `VOA.Core.BRSTCurrent,
    `VOA.Core.SuperSkewSymmetry,
    `VOA.Core.SuperZeroModes,
    `VOA.Examples.ConstantFields,
    `VOA.Examples.FreeFieldCorrelators,
    `VOA.Foundations.KoszulPermutation,
    `VOA.Foundations.LaurentCoefficients,
    `VOA.Foundations.OperatorInsertion,
    `VOA.Foundations.PartialFractions,
    `VOA.SphereCorrelators.BRST,
    `VOA.SphereCorrelators.ChargeGrading,
    `VOA.SphereCorrelators.ConfigurationRing,
    `VOA.SphereCorrelators.ConformalReconstruction,
    `VOA.SphereCorrelators.ConformalWard,
    `VOA.SphereCorrelators.Convergence,
    `VOA.SphereCorrelators.CorrelatorReconstruction,
    `VOA.SphereCorrelators.CorrelatorSystem,
    `VOA.SphereCorrelators.Crossing,
    `VOA.SphereCorrelators.CrossingIdentity,
    `VOA.SphereCorrelators.Evaluation,
    `VOA.SphereCorrelators.ExpansionAtInfinity,
    `VOA.SphereCorrelators.Functoriality,
    `VOA.SphereCorrelators.Generators,
    `VOA.SphereCorrelators.IteratedExpansion,
    `VOA.SphereCorrelators.KoszulSymmetry,
    `VOA.SphereCorrelators.LaurentExpansion,
    `VOA.SphereCorrelators.MobiusCovariance,
    `VOA.SphereCorrelators.ModeExpansion,
    `VOA.SphereCorrelators.OperatorProduct,
    `VOA.SphereCorrelators.Permutation,
    `VOA.SphereCorrelators.PolarSum,
    `VOA.SphereCorrelators.RadialExpansion,
    `VOA.SphereCorrelators.Radical,
    `VOA.SphereCorrelators.RationalFunctions,
    `VOA.SphereCorrelators.SphereCorrelator,
    `VOA.SphereCorrelators.TwoThreePoint,
    `VOA.SphereCorrelators.Uniqueness,
    `VOA.SphereCorrelators.VacuumFunctional,
    `VOA.SphereCorrelators.WardIdentities,
    `VOA.SphereCorrelators.Wick]
  for name in modules do
    let some i := env.getModuleIdx? name | throwError "missing {name}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let extra := (← collectAxioms c).filter fun a =>
        !([`propext, `Classical.choice, `Quot.sound].contains a)
      unless extra.isEmpty do throwError "{c} depends on {extra}"
      count := count + 1
  logInfo m!"Checked {count} declarations."
