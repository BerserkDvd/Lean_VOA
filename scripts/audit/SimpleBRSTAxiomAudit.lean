/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.AffineGeneral.SimpleComparison
import VOA.AffineGeneral.G2Lie

/-! Check the comparison on an explicit exceptional simple algebra and audit all new declarations. -/

namespace VOA.AffineGeneral.Gauging.Simple.G2Probe
open G2Deligne
noncomputable section

local notation "D" => g2Data'
local notation "k" => (-5 / 3 : ℂ)
local notation "X" => simpleAction D k g2_level_ne

theorem level : Nonresonant (D).h k := by
  rw [g2Data'_h]
  apply nonresonant_of_pos (by norm_num)
  norm_num [Complex.div_re, Complex.normSq_apply]

local notation "I" => universalMap D X (pairs D) (Nonresonant.ne level)

theorem exceptional : ComputesWithProducts X I ∧ (I).mapH (X).vacuum ≠ 0 := by
  have hc := comparison D X level
  refine ⟨hc, fun e => ?_⟩
  have eq := hc.computes.1.1 (e.trans (map_zero (I).mapH).symm)
  exact (simpleVOA_isSimple D k g2_level_ne).vacuum_ne_zero (congrArg Subtype.val eq)

local notation "J" => simpleMap D X (pairs D) (Nonresonant.ne level)

/-- The same concrete matter action also gives a nonzero class with a simple auxiliary. -/
theorem exceptional_simple : ComputesWithProducts X J ∧ (J).mapH (X).vacuum ≠ 0 := by
  have hc := comparison_simple D X level
  refine ⟨hc, fun e => ?_⟩
  have eq := hc.computes.1.1 (e.trans (map_zero (J).mapH).symm)
  exact (simpleVOA_isSimple D k g2_level_ne).vacuum_ne_zero (congrArg Subtype.val eq)

end
end VOA.AffineGeneral.Gauging.Simple.G2Probe

#print axioms VOA.RootTrace.square
#print axioms VOA.AffineGeneral.Gauging.Action.energy_comm
#print axioms VOA.AffineGeneral.Gauging.Action.high
#print axioms VOA.AffineGeneral.Gauging.Action.energy_primary
#print axioms VOA.AffineGeneral.SimpleTrace.exists_triple
#print axioms VOA.AffineGeneral.SimpleTrace.triple_trace
#print axioms VOA.AffineGeneral.SimpleTrace.proportional
#print axioms VOA.AffineGeneral.SimpleTrace.adjoint_trace
#print axioms VOA.AffineGeneral.SimpleTrace.h_ne
#print axioms VOA.AffineGeneral.SimpleTrace.trace_ratio
#print axioms VOA.AffineGeneral.SimpleTrace.commute
#print axioms VOA.AffineGeneral.SimpleTrace.eigen
#print axioms VOA.AffineGeneral.SimpleTrace.square_iff
#print axioms VOA.AffineGeneral.Gauging.Simple.nonresonant_iff
#print axioms VOA.AffineGeneral.Gauging.Simple.zero
#print axioms VOA.AffineGeneral.Gauging.Simple.negative
#print axioms VOA.AffineGeneral.Gauging.Simple.kernel
#print axioms VOA.AffineGeneral.Gauging.Simple.comparison_auxiliary
#print axioms VOA.AffineGeneral.Gauging.Simple.comparison
#print axioms VOA.AffineGeneral.Gauging.Simple.comparison_simple
#print axioms VOA.AffineGeneral.Gauging.Simple.G2Probe.exceptional
#print axioms VOA.AffineGeneral.Gauging.Simple.G2Probe.exceptional_simple

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let modules := [
    `VOA.AffineGeneral.SimpleCasimir,
    `VOA.AffineGeneral.SimpleComparison,
    `VOA.AffineGeneral.SimpleSpectrum,
    `VOA.AffineGeneral.SimpleTrace,
    `VOA.Examples.RootTrace,
    `VOA.Examples.SuperSugawara]
  for name in modules do
    let some i := env.getModuleIdx? name | throwError "missing {name}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let extra := (← collectAxioms c).filter fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)
      unless extra.isEmpty do throwError "{c} depends on {extra}"
      count := count + 1
  logInfo m!"Checked {count} declarations."
