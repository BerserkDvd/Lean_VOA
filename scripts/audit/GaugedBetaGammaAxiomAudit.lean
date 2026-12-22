/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Gauging

/-! Audit the public results and check every declaration in the new modules. -/

#print axioms VOA.SuperVertexSubalgebra.toSuperVertexAlgebra
#print axioms VOA.SuperVertexSubalgebra.ofModes
#print axioms VOA.BRST.BRSTComplex.restrict_mode
#print axioms VOA.AffineGeneral.Gauge.cohomology
#print axioms VOA.AffineGeneral.Gauge.cohomology_mode
#print axioms VOA.AffineGeneral.Gauge.cls_eq_zero
#print axioms VOA.AffineGeneral.Gauge.mode_mem_cohomologyDegree
#print axioms VOA.AffineGeneral.Gauge.cohomologySpace
#print axioms VOA.AffineGeneral.Gauging.Currents.gauge
#print axioms VOA.AffineGeneral.Gauging.Currents.level_eq
#print axioms VOA.AffineGeneral.Gauging.Currents.level_eq_of_complex
#print axioms VOA.AffineGeneral.Gauging.Currents.gauge_Q_ne_zero
#print axioms VOA.AffineGeneral.Gauging.Currents.gauge_weight_zero
#print axioms VOA.AffineGeneral.Gauging.Currents.commutantSubalgebra
#print axioms VOA.AffineGeneral.Gauging.Action.commutant_currents
#print axioms VOA.AffineGeneral.Gauging.Currents.toCohomology_mode
#print axioms VOA.AffineGeneral.Gauging.Currents.toCohomology_mem_degree
#print axioms VOA.AffineGeneral.Gauging.Currents.toCohomology_not_injective
#print axioms VOA.AffineGeneral.Gauging.Currents.descend
#print axioms VOA.AffineGeneral.Unimodular.of_form
#print axioms VOA.AffineGeneral.Gauge.Conformal.Q_stress_eq_zero_iff
#print axioms VOA.AffineGeneral.Gauge.Conformal.nearVOA
#print axioms VOA.AffineGeneral.Gauging.Currents.nearVOA_centralCharge
#print axioms VOA.AffineGeneral.Gauging.StressTensor.ofNearVOA
#print axioms VOA.AffineGeneral.Gauging.trace_mul_eq_zero_of_perfect
#print axioms VOA.AffineGeneral.Gauging.FreeFields.currents
#print axioms VOA.AffineGeneral.Gauging.FreeFields.Generates.exists_nat_two_mul
#print axioms VOA.AffineGeneral.Gauging.FreeFields.Generates.weight_zero
#print axioms VOA.AffineGeneral.Gauging.FreeFields.stressTensor
#print axioms VOA.AffineGeneral.Gauging.FreeFields.quadratic_primary
#print axioms VOA.AffineGeneral.Gauging.exists_symplecticBosonAlgebra
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.cotangent
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.copies
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.sum
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.cohomology
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.weight_zero
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.Q_ne_zero
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.half
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.nearVOA
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.nearVOA_centralCharge
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.flavor
#print axioms VOA.AffineGeneral.Gauging.SymplecticBosonAlgebra.couple
#print axioms VOA.AffineGeneral.Gauging.SymplecticBosonAlgebra.couple_weight_zero
#print axioms VOA.AffineGeneral.Gauging.SymplecticBosonAlgebra.coupleNearVOA_centralCharge
#print axioms VOA.AffineGeneral.Gauging.adjointMatter_centralCharge
#print axioms VOA.AffineGeneral.Gauging.adjointPair_centralCharge
#print axioms VOA.AffineGeneral.Gauging.adjointPairFlavor
#print axioms VOA.AffineGeneral.Gauging.fundamentalMatter_centralCharge
#print axioms VOA.AffineGeneral.Gauging.fundamentalFlavor
#print axioms VOA.AffineGeneral.Gauging.halfHypers_centralCharge
#print axioms VOA.AffineGeneral.Gauging.halfHypersFlavor
#print axioms VOA.AffineGeneral.Gauging.abelian_weight_zero
#print axioms VOA.AffineGeneral.Gauging.abelianNearVOA_centralCharge
#print axioms VOA.ComplexFermion.Family.weight_zero_of_mem_grading
#print axioms VOA.AffineGeneral.Gauge.Conformal.number_stress
#print axioms VOA.AffineGeneral.Gauge.Conformal.isolatesVacuum
#print axioms VOA.AffineGeneral.Gauge.Conformal.uniqueVacuum
#print axioms VOA.AffineGeneral.Gauge.Conformal.sphereCorr_cls
#print axioms VOA.AffineGeneral.Gauging.Currents.sphereCorr_two
#print axioms VOA.AffineGeneral.Gauging.Currents.sphereCorr_three
#print axioms VOA.AffineGeneral.Gauging.Currents.isolatesVacuum
#print axioms VOA.AffineGeneral.Gauging.Currents.uniqueVacuum
#print axioms VOA.AffineGeneral.Gauging.Currents.L_one_eq_zero
#print axioms VOA.AffineGeneral.Gauging.Currents.mobius
#print axioms VOA.AffineGeneral.Gauging.Currents.sphereCorr_toCohomology
#print axioms VOA.AffineGeneral.Gauging.SymplecticBosonAlgebra.uniqueVacuum
#print axioms VOA.AffineGeneral.Gauging.SymplecticBosonAlgebra.mobius
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.isolatesVacuum
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.uniqueVacuum
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.mobius
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.sphereCorr_cls
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.sphereCorr_flavor
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.sphereCorr_flavor_three
#print axioms VOA.AffineGeneral.Gauging.GaugedBetaGamma.freeFields

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let modules := [
    `VOA.Core.BRSTRestriction,
    `VOA.Core.SuperVertexSubalgebra,
    `VOA.Gauging.AbelianExamples,
    `VOA.Gauging.Closure,
    `VOA.Gauging.ConformalRelative,
    `VOA.Gauging.Correlators,
    `VOA.Gauging.Currents,
    `VOA.Gauging.DualPair,
    `VOA.Gauging.Flavor,
    `VOA.Gauging.FreeFieldStress,
    `VOA.Gauging.FreeFieldWeights,
    `VOA.Gauging.FreeFields,
    `VOA.Gauging.GaugedBetaGamma,
    `VOA.Gauging.GaugedExamples,
    `VOA.Gauging.Ghosts,
    `VOA.Gauging.NearVOA,
    `VOA.Gauging.PositiveEnergy,
    `VOA.Gauging.RelativeCohomology,
    `VOA.Gauging.Representation,
    `VOA.Gauging.Space,
    `VOA.Gauging.StressTensor,
    `VOA.Gauging.SymplecticBosons]
  for name in modules do
    let some i := env.getModuleIdx? name | throwError "missing {name}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let extra := (← collectAxioms c).filter fun a =>
        !([`propext, `Classical.choice, `Quot.sound].contains a)
      unless extra.isEmpty do throwError "{c} depends on {extra}"
      count := count + 1
  logInfo m!"Checked {count} declarations."
