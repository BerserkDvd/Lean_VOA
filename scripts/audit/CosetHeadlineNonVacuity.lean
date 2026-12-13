/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
/-
Non-vacuity witnesses for the headline results on commutants and diagonal cosets
(audit probe; not part of `lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met. Each headline with
nontrivial hypotheses is instantiated here at concrete parameters, with every hypothesis
discharged by a library theorem or a closed numerical proof, so that its conclusion is reached
unconditionally for at least one object. This rules out an unsatisfiable hypothesis bundle for
these headlines. It does not certify the strength of the conclusions.

NOT instantiated: `TraceFactor.admissible_presentation`. Its hypotheses `RootGenerator` and
`GroundTest` are OPEN inputs with no instance in the library, at any level. Only its conclusion
is witnessed, at r = 1, by `admissible_one` below.

The generic sl₃ presentation is witnessed by cardinality: its exceptional set is countable.
No explicit level outside that set is exhibited.

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/CosetHeadlineNonVacuity.lean
-/
import Mathlib.Analysis.Complex.Cardinality
import VOA.Examples.HeisenbergReconstruction
import VOA.Examples.Sl2VirasoroCoset
import VOA.Examples.Sl3CosetVOA
import VOA.Examples.Sl3ModelComparison
import VOA.Examples.Sl3AdmissibleBound
import VOA.Examples.AdmissibleIdeal

/-- `witness name := proof` declares `theorem name : type_of% proof := proof`, so that the
statement is exactly the instantiated headline. -/
local macro doc:(docComment)? "witness " n:ident " := " t:term : command =>
  `($[$doc]? theorem $n : type_of% $t := $t)

namespace VOA.CosetHeadlineNonVacuity

open VOA

/-- `ModeCommutant.Denominator.coset`: removing one current from the rank-two Heisenberg VOA at
level one leaves a vertex operator algebra of central charge one. -/
theorem heisenberg_coset :
    (HeisenbergCoset.denominator (r := 2) (k := 1) one_ne_zero 0).coset.centralCharge = 1 := by
  rw [HeisenbergCoset.charge]
  norm_num

/-- `VacuumMoments.reconstruct`: equal vacuum moments identify that coset with the rank-one
Heisenberg VOA, by a unique conformal isomorphism. -/
witness heisenberg_reconstruction :=
  HeisenbergCoset.reconstruct_coset (r := 1) (k := 1) one_ne_zero 0

/-- `Sl2CosetDescent.universal_realization` at k = 1. -/
witness sl2_universal :=
  Sl2CosetDescent.universal_realization 1 (by norm_num)
    (Sl2Sugawara.nonresonant_of_pos (by norm_num))

/-- `Sl2CosetDescent.simple_realization` at k = 1. -/
witness sl2_simple :=
  Sl2CosetDescent.simple_realization 1 (by norm_num)
    (Sl2Sugawara.nonresonant_of_pos (by norm_num))

/-- `Sl2CosetDescent.minimalModel_realization` at k = 1: labels (3, 4), central charge 1/2. -/
witness sl2_ising :=
  Sl2CosetDescent.minimalModel_realization 1 (by norm_num) 3 1 (by norm_num) (by norm_num)
    (by norm_num)

/-- A level outside the countable exceptional set of the cubic presentation exists. -/
theorem sl3_generic_level :
    ∃ k : ℂ, k + 3 ≠ 0 ∧ k + 4 ≠ 0 ∧ k ∉ Sl3CubicCoset.presentationExceptions := by
  by_contra h
  apply not_countable_complex
  refine (Sl3CubicCoset.presentationExceptions_countable.union
    ((Set.countable_singleton (-3 : ℂ)).union (Set.countable_singleton (-4 : ℂ)))).mono ?_
  intro k _
  by_cases h3 : k + 3 = 0
  · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h3))
  by_cases h4 : k + 4 = 0
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4))
  · exact Or.inl (by_contra fun he => h ⟨k, h3, h4, he⟩)

/-- `Sl3CubicCoset.exists_presentation` at such a level: the W₃ relations and an ordered basis
in every weight. -/
theorem sl3_cubic_presentation :
    ∃ (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0), ∃ w,
      SpinThree.Relations (Sl3CubicCoset.wThree k hk hd) w ∧
        ∀ n : ℕ, Sl3CubicCoset.OrderedBasis (Sl3CubicCoset.wThree k hk hd) w n := by
  have hl := sl3_generic_level
  obtain ⟨k, hk, hd, he⟩ := hl
  exact ⟨k, hk, hd, Sl3CubicCoset.exists_presentation k hk hd he⟩

open AffineGeneral AffineGeneral.MatrixCurrent AffineGeneral.MatrixCurrent.TraceFactor

/-- `Sl3Comparison.affineVOA_eq` at level one, with the two noncriticality proofs used by the
cubic and the trace constructions. -/
witness sl3_models :=
  Sl3Comparison.affineVOA_eq 1 Sl3CubicCoset.level_one (levelOne_shift (Fin 3))

/-- `TraceFactor.positive_model` for N = 3 at k = 1: free universal coset, strong generation,
simplicity, the conformal quotient and the two kernel tests. -/
witness trace_positive := positive_model 1 1 (by norm_num)

/-- `TraceFactor.integral_presentation` for N = 3 at k = 1: one relation of weight six. -/
witness trace_integral := integral_presentation 1 1 (by decide)

/-- `TraceFactor.integral_presentation_at` for N = 3 at k = 1. -/
witness trace_integral_at := integral_presentation_at 1 1 (by decide)

/-- `TraceFactor.simple_fractional` for N = 3 at k + 3 = 4/3. -/
witness trace_fractional :=
  simple_fractional (n := 1) (p := 4) (r := 3) (by decide) (by decide) (by decide)

/-- `TraceFactor.charge_fractional` for N = 3 at k + 3 = 4/3. -/
witness trace_fractional_charge :=
  charge_fractional (n := 1) (p := 4) (r := 3) (by decide) (by decide) (by decide)

/-- `TraceFactor.sl3_admissible_basis` at labels (4, 7), in weight nine. -/
witness sl3_admissible :=
  sl3_admissible_basis (p := 4) (r := 3) (d := 9) (Or.inl rfl) (by decide) (by decide) (by decide)

/-- The conclusion of `TraceFactor.admissible_presentation` at r = 1, for N = 3 and p = 4.
The two OPEN inputs of that theorem are not used. -/
witness admissible_one := admissible_presentation_one (n := 1) (p := 4) (by decide)

end VOA.CosetHeadlineNonVacuity

#print axioms VOA.CosetHeadlineNonVacuity.heisenberg_coset
#print axioms VOA.CosetHeadlineNonVacuity.heisenberg_reconstruction
#print axioms VOA.CosetHeadlineNonVacuity.sl2_universal
#print axioms VOA.CosetHeadlineNonVacuity.sl2_simple
#print axioms VOA.CosetHeadlineNonVacuity.sl2_ising
#print axioms VOA.CosetHeadlineNonVacuity.sl3_generic_level
#print axioms VOA.CosetHeadlineNonVacuity.sl3_cubic_presentation
#print axioms VOA.CosetHeadlineNonVacuity.sl3_models
#print axioms VOA.CosetHeadlineNonVacuity.trace_positive
#print axioms VOA.CosetHeadlineNonVacuity.trace_integral
#print axioms VOA.CosetHeadlineNonVacuity.trace_integral_at
#print axioms VOA.CosetHeadlineNonVacuity.trace_fractional
#print axioms VOA.CosetHeadlineNonVacuity.trace_fractional_charge
#print axioms VOA.CosetHeadlineNonVacuity.sl3_admissible
#print axioms VOA.CosetHeadlineNonVacuity.admissible_one
