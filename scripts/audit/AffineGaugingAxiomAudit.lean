/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeProducts
import VOA.Examples.GaugeVacuum

/-! Audit the public results and check every declaration in the new modules. -/

#print axioms VOA.ComplexFermion.Family.detect
#print axioms VOA.ComplexFermion.Family.grading_internal
#print axioms VOA.AffineGeneral.LieData.ghost_double
#print axioms VOA.AffineGeneral.Gauge.cartan
#print axioms VOA.AffineGeneral.Gauge.Q_sq
#print axioms VOA.AffineGeneral.Gauge.absolute
#print axioms VOA.AffineGeneral.Gauge.internal
#print axioms VOA.AffineGeneral.Gauge.Q_closed
#print axioms VOA.AffineGeneral.Gauge.Dual.transgression
#print axioms VOA.AffineGeneral.Gauge.Dual.relative
#print axioms VOA.AffineGeneral.Gauge.Dual.energy_identity
#print axioms VOA.AffineGeneral.Gauge.Insertion.comparison
#print axioms VOA.RelativeEnergy.GhostPower.stress_energy
#print axioms VOA.AffineGeneral.Gauging.quad
#print axioms VOA.AffineGeneral.Gauging.split_energy
#print axioms VOA.AffineGeneral.Gauging.comparison
#print axioms VOA.AffineGeneral.Gauging.map_mode
#print axioms VOA.AffineGeneral.Gauging.map_vacuum
#print axioms VOA.AffineGeneral.Gauging.map_translation
#print axioms VOA.AffineGeneral.Gauging.conformal_boundary
#print axioms VOA.AffineGeneral.Gauging.universal_comparison
#print axioms VOA.AffineGeneral.Gauging.simple_comparison

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let modules := [
    `VOA.Examples.AdjointGhost,
    `VOA.Examples.GaugeCharge,
    `VOA.Examples.GaugeComparison,
    `VOA.Examples.GaugeCurrent,
    `VOA.Examples.GaugeDiagonal,
    `VOA.Examples.GaugeMatter,
    `VOA.Examples.GaugeNilpotency,
    `VOA.Examples.GaugePrimitive,
    `VOA.Examples.GaugeProducts,
    `VOA.Examples.GaugeReduction,
    `VOA.Examples.GaugeRelative,
    `VOA.Examples.GaugeTensor,
    `VOA.Examples.GaugeVacuum,
    `VOA.Examples.GhostDetection,
    `VOA.Examples.GhostNumberGrading,
    `VOA.Examples.GhostPowerEnergy,
    `VOA.Examples.GhostPowers]
  for name in modules do
    let some i := env.getModuleIdx? name | throwError "missing {name}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let extra := (← collectAxioms c).filter fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)
      unless extra.isEmpty do throwError "{c} depends on {extra}"
      count := count + 1
  logInfo m!"Checked {count} declarations."
