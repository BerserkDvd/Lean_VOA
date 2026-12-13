/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.SlnSimple
import VOA.Examples.HorizontalLowWeights
import VOA.Examples.Sl3CosetPBW

/-!
# Character bounds for the diagonal sl₃ coset

Projection onto the first vacuum gives the upper bound by level-one
horizontal invariants at all but finitely many levels in a fixed grade.
Projection onto the second vacuum gives sharp results through grade two
at every level at which the two stress tensors are defined.
-/

namespace VOA.Sl3CubicCoset

open AffineGeneral AffineGeneral.VacuumCurrents
open scoped TensorProduct
noncomputable section

variable (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)

local notation "V" => affineVOA sl3Data k hk
local notation "A" => universal sl3Data k
local notation "U" => ambient (affineVOA sl3Data k hk) levelOneVOA

/-- The upper bound is independent of the first level. -/
abbrev singlets (n : ℕ) := horizontal levelOneVOA levelOneAction n

/-- The grade-dependent set of possible resonances. -/
abbrev exceptional (n : ℕ) := resonances sl3Data levelOneVOA levelOneAction n

theorem exceptional_finite (n : ℕ) : (exceptional n).Finite :=
  resonances_finite sl3Data levelOneVOA levelOneAction n

theorem exceptional_countable : (⋃ n, exceptional n).Countable :=
  resonances_countable sl3Data levelOneVOA levelOneAction

/-- At fixed grade this also gives an upper bound for large positive real levels. -/
theorem beyond_resonances (n : ℕ) : ∃ R : ℝ, ∀ r : ℂ, R < r.re → r ∉ exceptional n := by
  obtain ⟨R, hR⟩ := ((exceptional_finite n).image Complex.re).bddAbove
  exact ⟨R, fun r hr he => hr.not_ge (hR ⟨r, he, rfl⟩)⟩

/-- First vacuum coefficient of a diagonal invariant. -/
def toSinglets (n : ℕ) : grade k hk n →ₗ[ℂ] singlets n :=
  horizontalMap V levelOneVOA A levelOneAction (universal_realized sl3Data k hk)
    (universal_weightOne sl3Data k hk) (vacuumA_ne_zero sl3Data k) n

theorem toSinglets_injective (n : ℕ) (hn : k ∉ exceptional n) :
    Function.Injective (toSinglets k hk n) :=
  horizontalMap_injective sl3Data V levelOneVOA A levelOneAction
    (universal_realized sl3Data k hk) (universal_weightOne sl3Data k hk)
    (vacuumA_ne_zero sl3Data k) (universal_sugawara sl3Data k) hk n hn

theorem character_upper_bound (n : ℕ) (hn : k ∉ exceptional n) :
    Module.finrank ℂ (grade k hk n) ≤ Module.finrank ℂ (singlets n) :=
  LinearMap.finrank_le_finrank_of_injective (toSinglets_injective k hk n hn)

/-- The same upper bound for a simple first factor, without any claim
about independence of the images of the creation words. -/
theorem simple_character_upper_bound (n : ℕ) (hn : k ∉ exceptional n) :
    Module.finrank ℂ (piece (ambient (simpleVOA sl3Data k hk) levelOneVOA)
      ((simple sl3Data k hk).tensor levelOneAction) n) ≤ Module.finrank ℂ (singlets n) :=
  horizontal_upper_bound sl3Data (simpleVOA sl3Data k hk) levelOneVOA
    (simple sl3Data k hk) levelOneAction (simple_realized sl3Data k hk)
    (simple_weightOne sl3Data k hk) (simpleVOA_isSimple sl3Data k hk).vacuum_ne_zero
    (simple_sugawara sl3Data k hk) hk n hn

/-- For every grade, the singlet space itself contains at least the
two-tower number of independent states. Choose the level separately
in each grade and project the independent words. -/
theorem singlet_lower_bound (n : ℕ) :
    Nat.card (Partitions n) ≤ Module.finrank ℂ (singlets n) := by
  obtain ⟨r, hr⟩ := (((exceptional_finite n).insert (-3)).insert (-4)).exists_notMem
  simp only [Set.mem_insert_iff, not_or] at hr
  have hk' : r + 3 ≠ 0 := fun he => hr.2.1 (eq_neg_of_add_eq_zero_left he)
  have hd' : r + 4 ≠ 0 := fun he => hr.1 (eq_neg_of_add_eq_zero_left he)
  exact (character_lower_bound r hk' hd' n).trans (character_upper_bound r hk' n hr.2.2)

theorem ordered_span_of_le (n : ℕ)
    (h : Module.finrank ℂ (grade k hk n) ≤ Nat.card (Partitions n)) :
    Submodule.span ℂ (Set.range (gradedWord k hk hd n)) = ⊤ := by
  let : FiniteDimensional ℂ (grade k hk n) := piece_finite U ((A).tensor levelOneAction) n
  have hi := graded_independent k hk hd n
  let : Fintype (Partitions n) := @Fintype.ofFinite _ hi.finite
  exact hi.span_eq_top_of_card_eq_finrank' (by
    rw [← Nat.card_eq_fintype_card]
    exact le_antisymm (character_lower_bound k hk hd n) h)

/-- An upper estimate for the horizontal multiplicity alone suffices for
both spanning and surjectivity of the vacuum projection in that grade. -/
theorem complete_of_injective (n : ℕ) (hi : Function.Injective (toSinglets k hk n))
    (h : Module.finrank ℂ (singlets n) ≤ Nat.card (Partitions n)) :
    Submodule.span ℂ (Set.range (gradedWord k hk hd n)) = ⊤ ∧
      Function.Bijective (toSinglets k hk n) := by
  let : FiniteDimensional ℂ (grade k hk n) := piece_finite U ((A).tensor levelOneAction) n
  have hu := LinearMap.finrank_le_finrank_of_injective hi
  refine ⟨ordered_span_of_le k hk hd n (hu.trans h), hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm hu (h.trans (character_lower_bound k hk hd n)))).mp hi

theorem complete_of_singlet_bound (n : ℕ) (hn : k ∉ exceptional n)
    (h : Module.finrank ℂ (singlets n) ≤ Nat.card (Partitions n)) :
    Submodule.span ℂ (Set.range (gradedWord k hk hd n)) = ⊤ ∧
      Function.Bijective (toSinglets k hk n) :=
  complete_of_injective k hk hd n (toSinglets_injective k hk n hn) h

private theorem nonzero_h : sl3Data.h ≠ 0 := by change (3 : ℂ) ≠ 0; norm_num

/-- Project onto the level-one vacuum instead. Even the case k = 0
is included, since it is the projected factor that must have nonzero level. -/
theorem low_upper (n : ℕ) (hn : n ≤ 2) :
    Module.finrank ℂ (grade k hk n) ≤ Module.finrank ℂ (horizontal V A n) := by
  apply (swap_bound V levelOneVOA A levelOneAction n).trans
  exact horizontal_upper_bound sl3Data levelOneVOA V levelOneAction A
    (simple_realized sl3Data 1 level_one) (simple_weightOne sl3Data 1 level_one)
    (simpleVOA_isSimple sl3Data 1 level_one).vacuum_ne_zero
    (simple_sugawara sl3Data 1 level_one) level_one n
    (not_resonant_low sl3Data V A (universal_spansOne sl3Data k hk) 1 one_ne_zero level_one hn)

private theorem low_horizontal {M : Type*} [AddCommGroup M] [Module ℂ M]
    (X : VertexOperatorAlgebra M) (r : ℂ) (Y : VacuumCurrents AffineSl3.form r X.vacuum)
    (hr : r + sl3Data.h ≠ 0) (hy : Realized X.toPreVertexAlgebra.toSuper Y)
    (h1 : WeightOne X Y) (hs : SpansOne X Y) (hω : X.conformalVector = sugawara sl3Data Y)
    (n : ℕ) (hn : n ≤ 2) :
    Module.finrank ℂ (horizontal X Y n) ≤ if n = 1 then 0 else 1 := by
  interval_cases n
  · exact horizontal_zero X Y
  · exact (horizontal_one sl3Data X Y nonzero_h hs).le
  · exact horizontal_two sl3Data X Y nonzero_h hr hy h1 hs hω

private theorem low_card (n : ℕ) (hn : n ≤ 2) :
    (if n = 1 then 0 else 1) ≤ Nat.card (Partitions n) := by
  have hk' : (0 : ℂ) + 3 ≠ 0 := by norm_num
  have hd' : (0 : ℂ) + 4 ≠ 0 := by norm_num
  have : Finite (Partitions n) := by
    let : FiniteDimensional ℂ (grade 0 hk' n) := piece_finite
      (ambient (affineVOA sl3Data 0 hk') levelOneVOA)
      ((universal sl3Data 0).tensor levelOneAction) n
    exact (graded_independent 0 hk' hd' n).finite
  split
  · exact Nat.zero_le _
  · apply Nat.card_pos_iff.mpr
    refine ⟨?_, this⟩
    interval_cases n
    · exact ⟨⟨0, rfl⟩⟩
    · contradiction
    · exact ⟨⟨{(0, 0)}, by simp [weight]⟩⟩

theorem low_singlet_character (n : ℕ) (hn : n ≤ 2) :
    Module.finrank ℂ (singlets n) = Nat.card (Partitions n) :=
  le_antisymm ((low_horizontal levelOneVOA 1 levelOneAction level_one
    (simple_realized sl3Data 1 level_one) (simple_weightOne sl3Data 1 level_one)
    (simple_spansOne sl3Data 1 level_one) (simple_sugawara sl3Data 1 level_one) n hn).trans
    (low_card n hn)) (singlet_lower_bound n)

include hd in
/-- Exact dimensions 1, 0, 1 at all noncritical pairs of levels. -/
theorem low_character (n : ℕ) (hn : n ≤ 2) :
    Module.finrank ℂ (grade k hk n) = if n = 1 then 0 else 1 :=
  le_antisymm ((low_upper k hk n hn).trans (low_horizontal V k A hk
    (universal_realized sl3Data k hk) (universal_weightOne sl3Data k hk)
    (universal_spansOne sl3Data k hk) (universal_sugawara sl3Data k) n hn))
    ((low_card n hn).trans (character_lower_bound k hk hd n))

/-- The ordered vectors are a basis in these grades even at resonances. -/
theorem low_ordered_span (n : ℕ) (hn : n ≤ 2) :
    Submodule.span ℂ (Set.range (gradedWord k hk hd n)) = ⊤ :=
  ordered_span_of_le k hk hd n ((low_character k hk hd n hn).le.trans (low_card n hn))

end
end VOA.Sl3CubicCoset
