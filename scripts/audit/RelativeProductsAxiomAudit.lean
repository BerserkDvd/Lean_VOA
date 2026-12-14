/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2RelativeProducts

/-! Audit the public results and check every declaration in the new modules. -/

#print axioms VOA.RelativeProducts.Stable.prod
#print axioms VOA.RelativeProducts.Stable.prod_mk
#print axioms VOA.RelativeEnergy.stable
#print axioms VOA.RelativeEnergy.map_mode
#print axioms VOA.RelativeEnergy.map_translation

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let modules := [
    `VOA.Core.RelativeProducts,
    `VOA.Examples.Sl2RelativeProducts]
  for name in modules do
    let some i := env.getModuleIdx? name | throwError "missing {name}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let extra := (← collectAxioms c).filter fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)
      unless extra.isEmpty do throwError "{c} depends on {extra}"
      count := count + 1
  logInfo m!"Checked {count} declarations."
