/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.HeisenbergCoset
import VOA.Modularity.SubalgebraRestriction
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
#print axioms VOA.HeisenbergCoset.denominator
#print axioms VOA.HeisenbergCoset.other_product
#print axioms VOA.ModeCommutant.commutant_singleton_eq
#print axioms VOA.Classification.COne.DMCOne.IsHeisVector.virasoro
#print axioms VOA.Classification.COne.DMCOne.IsHeisVector.denominator

/- Also check the transitive dependencies of every declaration in the new modules. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let modules := [
    `VOA.Core.VirasoroVector,
    `VOA.Core.HeisenbergVector,
    `VOA.Core.GradedVARestriction,
    `VOA.Core.ModeCommutant,
    `VOA.Core.CosetVOA,
    `VOA.Modularity.SubalgebraRestriction,
    `VOA.Examples.HeisenbergCoset,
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
