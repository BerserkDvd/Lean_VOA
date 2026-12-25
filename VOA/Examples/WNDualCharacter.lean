/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnShiftedCount
import VOA.Examples.MiuraDuality
import VOA.Examples.WNCharacter

/-!
# The characters of the degenerate modules at every irrational parameter

Let `N = n + 2`, let `μ` be a dominant weight, `ν = −μ ∘ rev`, and let `F` be the irreducible
representation of the matrix units of highest weight `μ`.

**Theorem** (`Miura.finrank_degenerate_eq_character_of_irrational`,
`Miura.finrank_dualDegenerate_eq_character`).  At every irrational parameter the characters of the
degenerate modules `T_ν` and `T^∨_ν` of the two families are the product of the character of `W_N`
and of the character of `F`, graded by the height of the weights above `μ`.

For `T_ν` the graded dimensions are those at `α = 0` (`Examples.DSSlnShiftedCount`), which are
computed in `Examples.WNCharacter`.  The scaling of the bosons that gives the duality of `W_N`
preserves the weights (`HeisenbergN.scaleN_mem_gradingWN`), so the graded dimensions of `T^∨_ν` at
the parameter `α` are those of `T_ν` at the dual parameter `−α/(α + 1)`
(`Miura.finrank_dualDegenerate`).

## Main declarations

* `HeisenbergN.scaleN_mem_gradingWN`, `Miura.finrank_dualDegenerate`.
* **`Miura.finrank_degenerate_eq_character_of_irrational`**,
  **`Miura.finrank_dualDegenerate_eq_character`**.
-/

namespace VOA.HeisenbergN
open MvPolynomial
noncomputable section
variable {N : ℕ}

/-- A monomial is an eigenvector of the scaling. -/
theorem exists_scaleN_monomial (c : ℂ) (d : (ℕ × Fin N) →₀ ℕ) (r : ℂ) :
    ∃ a : ℂ, scaleN N c (monomial d r) = a • monomial d r := by
  refine ⟨∏ i ∈ d.support, c ^ d i, ?_⟩
  rw [scaleN, aeval_monomial, monomial_eq, algebraMap_eq, Finsupp.prod, Finsupp.prod,
    ← mul_smul_comm, ← Finset.prod_smul]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => smul_pow _ _ _)

/-- **The scaling of the bosons preserves the weights.** -/
theorem scaleN_mem_gradingWN (c : ℂ) {w : ℕ} {p : FockN N} (hp : p ∈ gradingWN N w) :
    scaleN N c p ∈ gradingWN N w := by
  rw [mem_gradingWN] at hp
  have h1 : p = ∑ d ∈ p.support, monomial d (p.coeff d) := p.support_sum_monomial_coeff.symm
  rw [h1, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨a, ha⟩ := exists_scaleN_monomial c d (p.coeff d)
  rw [ha]
  exact Submodule.smul_mem _ _ (mem_gradingWN.mpr (isWeightedHomogeneous_monomial _ _ _
    (hp (mem_support_iff.mp hd))))

end
end VOA.HeisenbergN

namespace VOA.Miura
open AffineGeneral.MatrixCurrent DSSln TypeAWeyl HeisenbergN MvPolynomial WeakModule
open Module (End finrank)
noncomputable section
variable {n : ℕ}

/-- The homogeneous pieces of the modules of the two families are isomorphic. -/
theorem finrank_dualDegenerate {α : ℂ} (hα : α + 1 ≠ 0) (ν : Fin (n + 2) → ℤ) (d : ℕ) :
    finrank ℂ (dualDegenerate α ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) =
      finrank ℂ (degenerate (dualParam α) ν ⊓ gradingWN (n + 2) d :
        Submodule ℂ (FockN (n + 2))) := by
  have hc := dualScale_ne hα
  have h : (degenerate (dualParam α) ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))).map
      (scaleEquiv (n + 2) hc).toLinearMap = dualDegenerate α ν ⊓ gradingWN (n + 2) d := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨P, ⟨hP, hw⟩, rfl⟩
      exact ⟨(scaleN_mem_dualDegenerate hα ν P).mpr hP, scaleN_mem_gradingWN _ hw⟩
    · rintro Q ⟨hQ, hw⟩
      have h1 : scaleN (n + 2) (-(α + 1)⁻¹) ((scaleEquiv (n + 2) hc).symm Q) = Q :=
        (scaleEquiv (n + 2) hc).apply_symm_apply Q
      exact ⟨(scaleEquiv (n + 2) hc).symm Q, ⟨(scaleN_mem_dualDegenerate hα ν _).mp (h1.symm ▸ hQ),
        scaleN_mem_gradingWN _ hw⟩, h1⟩
  rw [← h]
  exact LinearEquiv.finrank_map_eq (scaleEquiv (n + 2) hc) _

section Irrational

variable {α : ℂ} (hκ : ∀ x : ℚ, α + 1 ≠ x) {F : Type*} [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] {A : Action (n + 2) F} (hA : A.Irreducible) {μ : Fin (n + 2) → ℤ} {v : F}
  (hv : A.IsHighest μ v) (h0 : v ≠ 0)

include hκ hA hv h0

/-- **The character of a degenerate module of the first family**, at every irrational parameter: the
product of the character of `W_N` and of the character of the irreducible representation of highest
weight `μ`, graded by the height of the weights above `μ`. -/
theorem finrank_degenerate_eq_character_of_irrational (d : ℕ) :
    (finrank ℂ (degenerate α (dualWeight μ) ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) : ℤ) = ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
        genCount n (d - (Action.height η - Action.height μ)) := by
  rw [finrank_degenerate_of_irrational hκ (dualWeight_dominant fun _ _ hij =>
    hv.dominant (G := ⊤) (fun _ _ _ _ => Submodule.mem_top) Submodule.mem_top h0 hij),
    finrank_degenerate_eq_character hA hv h0]

/-- **The character of a degenerate module of the second family**, at every irrational parameter:
the product of the character of `W_N` and of the character of the irreducible representation of
highest weight `μ`, graded by the height of the weights above `μ`. -/
theorem finrank_dualDegenerate_eq_character (d : ℕ) :
    (finrank ℂ (dualDegenerate α (dualWeight μ) ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) : ℤ) = ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
        genCount n (d - (Action.height η - Action.height μ)) := by
  rw [finrank_dualDegenerate fun h => hκ 0 (by rw [h, Rat.cast_zero]),
    finrank_degenerate_eq_character_of_irrational (dualParam_irrational hκ) hA hv h0]

end Irrational

end
end VOA.Miura
