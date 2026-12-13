/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3Companion
import VOA.Examples.CubicCreationWords
import VOA.Examples.Sl3CubicCoset

/-!
# The two-tower lower bound in the diagonal sl₃ coset

The first factor is universal. The second is the simple level-one VOA.
The ordered descendants of the stress tensor and the symmetric cubic
are independent at every level with both Sugawara denominators nonzero.
-/

namespace VOA.Sl3CubicCoset

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.CubicWords
open scoped TensorProduct
noncomputable section

variable (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)

local notation "T₃" => traceCubic (Fin 3)
local notation "V" => affineVOA sl3Data k hk
local notation "A" => universal sl3Data k
local notation "U" => ambient (affineVOA sl3Data k hk) levelOneVOA

/-- Universal first factor, simple second factor. -/
abbrev word := descendant sl3Data k T₃ hk levelOneVOA levelOneAction

private theorem diagonal_level (h : k + 4 ≠ 0) : k + 1 + sl3Data.h ≠ 0 := by
  change k + 1 + 3 ≠ 0
  rwa [show k + 1 + 3 = k + 4 by ring]

include hk hd in
/-- The only restrictions on k come from the two conformal denominators.
The words may be ordered in any way that selects one per multiset. -/
theorem words_independent {τ : Type*} (w : τ → List CubicWords.Letter)
    (hi : Function.Injective fun j => (w j : Multiset CubicWords.Letter)) :
    LinearIndependent ℂ (fun j => word k hk (w j)) := by
  have hq : (2 * (k + sl3Data.h))⁻¹ - (2 * (k + 1 + sl3Data.h))⁻¹ ≠ 0 := by
    rw [show sl3Data.h = 3 from rfl, show k + 1 + 3 = k + 4 by ring]
    rw [show (2 * (k + 3))⁻¹ - (2 * (k + 4))⁻¹ =
      (2 * (k + 3) * (k + 4))⁻¹ by field_simp; ring]
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk) hd)
  have hc : (1 : ℂ) * (2 * 1 + sl3Data.h) * (1 + sl3Data.h) ≠ 0 := by
    rw [show sl3Data.h = 3 from rfl]
    norm_num
  obtain ⟨J, hj⟩ := independent_section hq hc
  exact CubicWords.independent sl3Data k J T₃ hk levelOneVOA levelOneAction
    (simple_realized sl3Data 1 level_one) (simple_sugawara sl3Data 1 level_one)
    (simpleVOA_isSimple sl3Data 1 level_one).vacuum_ne_zero hj w hi

/-- A partition has two colours. The r-th letter in colour zero costs r+2,
and in colour one it costs r+3. -/
def weight (a : CubicWords.Letter) : ℕ := (if a.1 = 0 then 2 else 3) + a.2

abbrev Partitions (n : ℕ) := {m : Multiset CubicWords.Letter // (m.map weight).sum = n}

/-- Sort first by field, then by derivative order. -/
def ordered (m : Multiset CubicWords.Letter) : List CubicWords.Letter :=
  ((m.map toLex).sort (· ≤ ·)).map ofLex

theorem ordered_coe (m : Multiset CubicWords.Letter) :
    (ordered m : Multiset CubicWords.Letter) = m := by
  rw [ordered, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  exact Multiset.map_id m

theorem ordered_energy (n : ℕ) (m : Partitions n) : energy (ordered m.val) = n := by
  have h := m.property
  rw [← ordered_coe m.val, Multiset.map_coe, Multiset.sum_coe] at h
  exact h

theorem ordered_injective (n : ℕ) :
    Function.Injective fun m : Partitions n => (ordered m.val : Multiset CubicWords.Letter) := by
  intro a b e
  simp only [ordered_coe] at e
  exact Subtype.ext e

/-- Grade n inside the actual current commutant. -/
abbrev grade (n : ℕ) := piece U ((A).tensor levelOneAction) n

include hd in
theorem word_mem (w : List CubicWords.Letter) : word k hk w ∈ grade k hk (energy w) := by
  constructor
  · exact CubicWords.graded sl3Data k T₃ hk levelOneVOA levelOneAction
      (simple_sugawara sl3Data 1 level_one) (simple_covariant sl3Data 1 level_one) w
  · exact CubicWords.mem sl3Data k T₃ hk levelOneVOA levelOneAction
      (simple_realized sl3Data 1 level_one) (simple_sugawara sl3Data 1 level_one)
      (by change (3 : ℂ) ≠ 0; norm_num) level_one (diagonal_level k hd) w

def gradedWord (n : ℕ) (m : Partitions n) : grade k hk n :=
  ⟨word k hk (ordered m.val), by
    simpa only [ordered_energy n m] using word_mem k hk hd (ordered m.val)⟩

theorem graded_independent (n : ℕ) :
    LinearIndependent ℂ (gradedWord k hk hd n) := by
  apply LinearIndependent.of_comp (grade k hk n).subtype
  exact words_independent k hk hd _ (ordered_injective n)

include hd in
/-- In every grade, the commutant has dimension at least the coefficient
of the product of the free spin-two and spin-three vacuum characters. -/
theorem character_lower_bound (n : ℕ) :
    Nat.card (Partitions n) ≤ Module.finrank ℂ (grade k hk n) := by
  let : FiniteDimensional ℂ (grade k hk n) :=
    piece_finite U ((A).tensor levelOneAction) n
  have h := graded_independent k hk hd n
  let : Fintype (Partitions n) := @Fintype.ofFinite _ h.finite
  rw [Nat.card_eq_fintype_card]
  exact h.fintype_card_le_finrank

private theorem single_word {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : SuperVertexAlgebra M) (u : Fin 2 → M) :
    CreationWord.state B u [(1, 0)] = u 1 := by
  rw [CreationWord.state, CreationWord.state]
  simp only [Nat.cast_zero, neg_zero, zero_sub, (B.creation _).1]

include hk hd in
/-- In particular, the cubic in the universal coset survives even when
the three-positive-mode test vanishes. -/
theorem cubic_nonzero :
    tensorCubic sl3Data T₃ A levelOneAction ≠ 0 := by
  have h := words_independent k hk hd (fun _ : Unit => [((1 : Fin 2), 0)])
    (fun _ _ _ => Subsingleton.elim ..)
  have e := h.ne_zero ()
  unfold word descendant at e
  rw [single_word] at e
  simp only [CubicWords.fields, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at e
  exact e

include hd in
/-- The universal pair exists without either of the exceptional zeros of
the three-mode test as a restriction. -/
theorem universal_pair_noncritical :
    SpinThreePair (ambient V levelOneVOA) ((A).tensor levelOneAction).invariants
      (cosetOmega sl3Data V levelOneVOA A levelOneAction)
      (tensorCubic sl3Data T₃ A levelOneAction) (charge k) :=
  spin_three_of_ne_zero k V levelOneVOA A levelOneAction hk hd (cubic_nonzero k hk hd)
    (universal_sugawara sl3Data k) (simple_sugawara sl3Data 1 level_one)
    (universal_realized sl3Data k hk) (simple_realized sl3Data 1 level_one)
    (universal_covariant sl3Data k hk) (simple_covariant sl3Data 1 level_one)

end
end VOA.Sl3CubicCoset
