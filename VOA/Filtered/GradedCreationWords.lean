/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.IndependentCreationWords
import VOA.Core.LieAlgebraV1
import VOA.Commutative.OscillatorTowers

/-!
# Creation words in graded subspaces

Count independent words by the sum of generator weights and derivative
orders. Zero modes that annihilate the generators annihilate all words.
-/

namespace VOA.CreationWord
noncomputable section

variable {V L : Type*} [AddCommGroup V] [Module ℂ V] (W : VertexOperatorAlgebra V)
local notation "U" => W.toPreVertexAlgebra.toSuper

/-- A zero mode killing all the generators kills every creation word. -/
theorem state_zero_mode (u : L → V) (a : V) (h : ∀ i, W.smul a 0 (u i) = 0)
    (w : List (L × ℕ)) : W.smul a 0 (state U u w) = 0 := by
  induction w with
  | nil => exact ((U).creation a).2 0 le_rfl
  | cons b w ih =>
    have e := W.zeroMode_isDerivation a (u b.1) (state U u w) (-(b.2:ℤ)-1)
    rw [h, ih, PreVertexAlgebra.smul_zero_right, PreVertexAlgebra.smul_zero_left, sub_zero] at e
    exact e

open OscillatorTowers

theorem parts_weight (s : L → ℕ) {d : ℕ} (p : Parts s d) :
    weight (fun i => (↑(s i + 1 : ℕ):ℂ)) p.val.toList = d := by
  have e := p.property
  rw [← Multiset.coe_toList p.val, Multiset.map_coe, Multiset.sum_coe] at e
  exact (show weight (fun i => (↑(s i + 1 : ℕ):ℂ)) p.val.toList =
      ((p.val.toList.map (OscillatorTowers.weight s)).sum : ℂ) by
    simp only [weight, Nat.cast_list_sum, List.map_map, Function.comp_def,
      OscillatorTowers.weight, Nat.cast_add, Nat.cast_one]).trans (congrArg Nat.cast e)

/-- Any subspace containing an independent family of creation words
has at least the corresponding oscillator multiplicities in each grade. -/
theorem parts_bound [Finite L] (A : SuperVertexAlgebra V) (u : L → V) (s : L → ℕ)
    (hu : ∀ i, u i ∈ A.grading ((s i + 1 : ℕ) : ℂ)) (H : Submodule ℂ V)
    (hm : ∀ w, state A u w ∈ H) (d : ℕ)
    (hi : LinearIndependent ℂ (fun p : Parts s d => state A u p.val.toList)) :
    Nat.card (Parts s d) ≤ Module.finrank ℂ ↥(H ⊓ A.grading d) := by
  let K := H ⊓ A.grading d
  have hg (p : Parts s d) : state A u p.val.toList ∈ K := by
    refine ⟨hm _, ?_⟩
    rw [← parts_weight s p]
    exact state_mem_grading A u _ hu _
  let v : Parts s d → K := fun p => ⟨_, hg p⟩
  have hl : LinearIndependent ℂ v := LinearIndependent.of_comp K.subtype hi
  let := Fintype.ofFinite (Parts s d)
  have := A.finrank d
  have : Module.Finite ℂ K := Module.Finite.of_injective (Submodule.inclusion inf_le_right)
    (Submodule.inclusion_injective _)
  rw [Nat.card_eq_fintype_card]
  exact hl.fintype_card_le_finrank

end
end VOA.CreationWord
