/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
/-
Non-vacuity witnesses for the modules of `W_N` on free fields (audit probe; not part of
`lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met.  The witnesses are
stated for every `N = n + 2` and every dominant weight.

* `generic_irreducible`: the irreducibility of the degenerate modules at generic parameters assumes
  that `α` lies outside a countable set, which is not made explicit.  By cardinality there is a
  parameter outside of this set with `α + 1` irrational.  No explicit parameter is exhibited.
* `level_one_irreducible`: at `α = 0` the module `T_ν` is irreducible.
* `character_witness`: there is a representation that satisfies the hypotheses of the character
  formulas.
* `dual_witness`: there is an irrational parameter at which the module `T^∨_ν` of the second family
  is irreducible, and is the module `T_{0,ν}` with two labels.

The theorems of `Examples.WNTwoLabelGeneration` and `Examples.WNTwoLabelIrreducible` assume the bound
`Miura.FundamentalBound` for the modules of the fundamental weights.  It is not verified here.

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/WNModulesNonVacuity.lean
-/
import VOA.Examples.MatrixHighestVectors
import VOA.Examples.SpectralFlowSln
import VOA.Examples.WNTwoLabelCount
import VOA.Examples.WNTwoLabelIrreducible

namespace VOA.WNModulesNonVacuity

open HeisenbergN Miura TypeAWeyl TypeAWeyl.Action AffineGeneral.MatrixCurrent
open Module (finrank)

/-- **Witness** for `Miura.exists_countable_irreducible`, at an irrational parameter. -/
theorem generic_irreducible (n : ℕ) {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    ∃ (α : ℂ) (hα : α + 1 ≠ 0), (∀ x : ℚ, α + 1 ≠ x) ∧
      (degenerateModule α hα n ν).IsIrreducible ∧
      ∀ d : ℕ, finrank ℂ (degenerate α ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) =
        finrank ℂ (degenerate 0 ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) := by
  obtain ⟨α, hx, h⟩ := exists_generic_parameter hν
  have hα : α + 1 ≠ 0 := fun h0 => hx 0 (by rw [h0, Rat.cast_zero])
  exact ⟨α, hα, hx, degenerateModule_irreducible hν hα h, finrank_degenerate_eq hα h⟩

/-- The module `T_ν` is irreducible at `α = 0`, if `ν` is dominant. -/
theorem level_one_irreducible (n : ℕ) {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    (degenerateModule 0 zero_add_one_ne n ν).IsIrreducible := by
  obtain ⟨E, -, h0, h⟩ := exists_countable_irreducible hν
  exact (h 0 zero_add_one_ne h0).1

/-- **Witness** for `Miura.finrank_degenerate_eq_character`: for every dominant weight `μ` there is a
representation as in the character formulas. -/
theorem character_witness (n : ℕ) {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ i j : Fin (n + 2), i < j → μ j ≤ μ i) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module ℂ F) (_ : FiniteDimensional ℂ F)
      (A : Action (n + 2) F) (v : F), A.Irreducible ∧ A.IsHighest μ v ∧ v ≠ 0 ∧
      ∀ d : ℕ, (finrank ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d :
        Submodule ℂ (FockN (n + 2))) : ℤ) = ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
          genCount n (d - (Action.height η - Action.height μ)) := by
  obtain ⟨F, i1, i2, ρ, e, h1, h2, h3⟩ := DSSln.exists_irreducible_rep hμ
  exact ⟨F, i1, i2, h1, (repAction ρ).shift (mean μ), e, irreducible_shift h2 _, h3.isHighest,
    h3.ne_zero, fun d => finrank_degenerate_eq_character (irreducible_shift h2 _) h3.isHighest
      h3.ne_zero d⟩

/-- **Witness** for `Miura.dualDegenerateModule_irreducible` and `Miura.twoLabelSub_zero_left`, at an
irrational parameter. -/
theorem dual_witness (n : ℕ) {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    ∃ (α : ℂ) (hα : α + 1 ≠ 0), (∀ x : ℚ, α + 1 ≠ x) ∧
      (dualDegenerateModule α hα n ν).IsIrreducible ∧
      (twoLabelSub α hα n 0 ν).carrier = dualDegenerate α ν := by
  obtain ⟨β, hβ, hx, h1, -⟩ := generic_irreducible n hν
  have h2 : ∀ γ (hγ : γ + 1 ≠ 0), γ = β → (degenerateModule γ hγ n ν).IsIrreducible := by
    rintro _ _ rfl
    exact h1
  have h3 := dualDegenerateModule_irreducible (dualParam β) (dualParam_ne hβ) n (ν := ν)
    (h2 _ _ (dualParam_dualParam β))
  exact ⟨dualParam β, dualParam_ne hβ, dualParam_irrational hx, h3,
    twoLabelSub_zero_left _ _ n ν hν h3⟩

end VOA.WNModulesNonVacuity

#print axioms VOA.WNModulesNonVacuity.generic_irreducible
#print axioms VOA.WNModulesNonVacuity.level_one_irreducible
#print axioms VOA.WNModulesNonVacuity.character_witness
#print axioms VOA.WNModulesNonVacuity.dual_witness
