/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2VacuumReduction

/-! Audit the public results and check every declaration in the new modules. -/

namespace VOA.RelativeEnergy.LevelOneProbe
open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete
noncomputable section
theorem h : Sl2Sugawara.Nonresonant 1 :=
  Sl2Sugawara.nonresonant_of_pos (by norm_num)
local notation "A" => simpleAction 1 h.ne
local notation "V" => simpleSVA 1 h.ne
local notation "B" => universalAction (complement 1) (noncritical_complement h)
local notation "W" => universalSVA (complement 1) (noncritical_complement h)
local notation "pv" => simpleParityCompatible 1 h.ne
local notation "pw" => universalParityCompatible (complement 1) (noncritical_complement h)
local notation "nv" => simpleNatSupported 1 h.ne
local notation "nw" => universalNatSupported (complement 1) (noncritical_complement h)
local notation "g" => DSMor.tensorGradingHyp_of_natSupported V W nv nw
local notation "G" => DSMor.tensorGradingHyp_of_natSupported (TensorVA.tensorSVA V W pv pw g)
  sl2GhostSVA (natSupported_tensorSVA V W pv pw g nv nw) natSupported_sl2GhostSVA
local notation "f" => auxiliaryCosetToRelativeCohomology A B pv pw g (sum_complement 1) G
set_option maxHeartbeats 800000 in
theorem vacuum_ne_zero : Function.Bijective f ∧ f (cosetVacuum (A).toAffineSl2Action) ≠ 0 := by
  have e := (universal_comparison A pv nv h).1
  refine ⟨e, fun z => ?_⟩
  exact simpleVacuum_ne_zero 1 h.ne (congrArg Subtype.val (e.1 (z.trans (map_zero _).symm)))
end
end VOA.RelativeEnergy.LevelOneProbe

#print axioms VOA.RelativeEnergy.comparison
#print axioms VOA.RelativeEnergy.universal_comparison
#print axioms VOA.RelativeEnergy.conformal_difference
#print axioms VOA.RelativeEnergy.LevelOneProbe.vacuum_ne_zero

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let modules := [
    `VOA.Examples.GhostGround,
    `VOA.Examples.RelativeEnergy,
    `VOA.Examples.Sl2DualCurrent,
    `VOA.Examples.Sl2GhostEnergy,
    `VOA.Examples.Sl2GhostGround,
    `VOA.Examples.Sl2RelativeBridge,
    `VOA.Examples.Sl2RelativeComparison,
    `VOA.Examples.Sl2Transgression,
    `VOA.Examples.Sl2VacuumReduction,
    `VOA.RelativeCochain.Fitting,
    `VOA.RelativeCochain.SpectralRetract,
    `VOA.RelativeCochain.Cochain,
    `VOA.RelativeCochain.TensorEnergy,
    `VOA.RelativeCochain.TotalComparison,
    `VOA.RelativeCochain.VacuumComparison]
  for name in modules do
    let some i := env.getModuleIdx? name | throwError "missing {name}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let extra := (← collectAxioms c).filter fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)
      unless extra.isEmpty do throwError "{c} depends on {extra}"
      count := count + 1
  logInfo m!"Checked {count} declarations."
