/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
/-
Non-vacuity witnesses for the identification of the diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`
with the Miura algebra `W_N` and with the Drinfeld–Sokolov reduction (audit probe; not part of
`lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met.  The
identification of `W_N` with the kernel of the screening operators assumes that `1/(α + 1)` is
not exceptional; it is instantiated at `α = 0`, where `1/(α + 1) = 1` is not exceptional, for
every `N = n + 2`.  The coset headlines assume that `1 + 1/(k + N)` is not one of finitely many
exceptional parameters, a set that is not made explicit.  As for the generic `𝔰𝔩₃`
presentation in `CosetHeadlineNonVacuity.lean`, these witnesses are by cardinality: for every
`N = n + 2`, a level that is not rational and lies outside that finite set exists, because the
complex numbers are not countable, and the headlines are instantiated there with every
hypothesis discharged.  No explicit level is exhibited.  This rules out an unsatisfiable
hypothesis bundle.  It does not certify the strength of the conclusions.

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/TypeACosetNonVacuity.lean
-/
import Mathlib.Analysis.Complex.Cardinality
import VOA.Examples.TypeACosetWAlgebra

/-- `witness name := proof` declares `theorem name : type_of% proof := proof`, so that the
statement is exactly the instantiated headline. -/
local macro doc:(docComment)? "witness " n:ident " := " t:term : command =>
  `($[$doc]? theorem $n : type_of% $t := $t)

namespace VOA.TypeACosetNonVacuity

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent
open AffineGeneral.MatrixCurrent.TraceFactor DSSln HeisenbergN

/-- For every `N = n + 2` there is a level that is not rational and lies outside the finite set
of `DSSln.exceptionalLevels_finite`. -/
theorem exists_generic_level (n : ℕ) :
    ∃ z : ℂ, (∀ a : ℚ, z ≠ a) ∧
      1 + (z + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2) := by
  by_contra h
  apply not_countable_complex
  refine ((Set.countable_range ((↑) : ℚ → ℂ)).union
    (exceptionalLevels_finite n).countable).mono ?_
  intro z _
  by_cases hz : ∃ a : ℚ, z = a
  · obtain ⟨a, rfl⟩ := hz
    exact Or.inl ⟨a, rfl⟩
  · exact Or.inr (by_contra fun he => h ⟨z, fun a e => hz ⟨a, e⟩, he⟩)

/-- For every `N = n + 2` there is a level of `TraceLevel n` that is not rational and lies outside
the finite set of `DSSln.exceptionalLevels_finite`; the trace fields give a basis at it in every
weight. -/
theorem exists_level (n : ℕ) :
    ∃ k : TraceLevel n, (∀ a : ℚ, k.val ≠ a) ∧
      1 + (k.val + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2) ∧ ∀ d, Both k d := by
  obtain ⟨z, hz, hβ⟩ := exists_generic_level n
  obtain ⟨k, rfl, hb⟩ := nonrational_basis n hz
  exact ⟨k, hz, hβ, hb⟩

/-- Such a level, chosen. -/
noncomputable def level (n : ℕ) : TraceLevel n := (exists_level n).choose

theorem level_nonrational (n : ℕ) : ∀ a : ℚ, (level n).val ≠ a :=
  (exists_level n).choose_spec.1

theorem level_notMem (n : ℕ) :
    1 + ((level n).val + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2) :=
  (exists_level n).choose_spec.2.1

/-- The hypothesis of injectivity of `DSSln.exists_cosetEquivDS` at this level, by
`DSSln.lowInjective_of_complete`. -/
theorem level_lowInjective (n : ℕ) : LowInjective (level n) := by
  have hc : (Fintype.card (Fin (n + 2)) : ℂ) = (n : ℂ) + 2 := by
    rw [Fintype.card_fin]
    push_cast
    ring
  have hp : Nonresonant ((level n).val + 1 + (Fintype.card (Fin (n + 2)) : ℂ)) :=
    nonresonant_of_nonrational fun a e => level_nonrational n (a - 1 - ((n + 2 : ℕ) : ℚ)) (by
      push_cast
      linear_combination e - hc)
  exact lowInjective_of_complete (level n) hp fun d _ => ((exists_level n).choose_spec.2.2 d).1

/-- The parameter `α = −1/(k + N + 1)` of the coset satisfies `α (k + N + 1) = −1`. -/
theorem cosetAlpha_mul {n : ℕ} (k : TraceLevel n) :
    cosetAlpha k * (k.val + ((n + 2 : ℕ) : ℂ) + 1) = -1 := by
  rw [cosetAlpha, neg_mul, inv_mul_cancel₀ (traceLevel_shift_one k)]

/-- The Drinfeld–Sokolov level `ℓ = α + 1 − N` of the coset, with `α = −1/(k + N + 1)`. -/
noncomputable def dsLevel {n : ℕ} (k : TraceLevel n) : ℂ := cosetAlpha k + 1 - ((n + 2 : ℕ) : ℂ)

theorem dsLevel_ne {n : ℕ} (k : TraceLevel n) : dsLevel k + (slD n).h ≠ 0 := by
  rw [dsLevel, slD_h]
  push_cast
  simpa using cosetAlpha_ne k

/-- `(ℓ + N)(k + N + 1) = k + N`. -/
theorem dsLevel_rel {n : ℕ} (k : TraceLevel n) :
    (dsLevel k + ((n + 2 : ℕ) : ℂ)) * (k.val + ((n + 2 : ℕ) : ℂ) + 1) =
      k.val + ((n + 2 : ℕ) : ℂ) := by
  rw [dsLevel, sub_add_cancel]
  exact cosetAlpha_rel k

/-- **Witness.** `DSSln.screeningKernel_eq_wSubmodule` at `α = 0`: for every `N = n + 2` and
every weight, the polynomials without the sum of the bosons that the screening operators at
`β = 1` kill are the states of `W_N` at `α = 0`. -/
witness screening_level_one := fun n : ℕ =>
  screeningKernel_eq_wSubmodule 0 (by norm_num) n
    (by rw [zero_add, inv_one]; exact one_notMem_exceptional (n + 2))

/-- **Witness.** `DSSln.exists_cosetEquivW_of_nonrational` at that level: for every `N = n + 2`,
the diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Miura algebra `W_N` at
`α = −1/(k + N + 1)`. -/
witness coset_generic := fun n : ℕ =>
  exists_cosetEquivW_of_nonrational (level n) (level_nonrational n) (level_notMem n)
    (cosetAlpha (level n)) (cosetAlpha_ne (level n)) (cosetAlpha_mul (level n))

/-- **Witness.** `DSSln.exists_cosetEquivDS` at that level: for every `N = n + 2`, the diagonal
coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` at
`(ℓ + N)(k + N + 1) = k + N`. -/
witness coset_reduction_generic := fun n : ℕ =>
  exists_cosetEquivDS (level n) (level_lowInjective n) (level_notMem n) (dsLevel (level n))
    (dsLevel_ne (level n)) (dsLevel_rel (level n))

end VOA.TypeACosetNonVacuity

#print axioms VOA.TypeACosetNonVacuity.screening_level_one
#print axioms VOA.TypeACosetNonVacuity.coset_generic
#print axioms VOA.TypeACosetNonVacuity.coset_reduction_generic
