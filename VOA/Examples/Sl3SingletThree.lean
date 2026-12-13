/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.HorizontalCurrentTest
import VOA.Examples.Sl3RootPair
import VOA.Examples.Sl3CosetBounds

/-!
# The weight-three singlets of sl₃

Apply the highest-root current of index one, followed by the lowest-root
current of index one. On horizontal singlets of weight three the result
lies in the Cartan at weight one. At level one this map is injective, so
the two independent creation words account for the whole grade away from
the finite set of resonances.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open AffineSl3
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ}
  (V : VertexOperatorAlgebra M) (A : VacuumCurrents form k V.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (hs : SpansOne V A) (hω : V.conformalVector = sugawara sl3Data A)
  (hv : V.vacuum ≠ 0) (hk : k ≠ 0) (hc : k + 3 ≠ 0) (he : 2 * k + 3 ≠ 0)

local notation "G" => V.toPreVertexAlgebra.toSuper.grading

/-- The two current modes lower weight three to weight one. -/
def rootPairMap : horizontal V A 3 →ₗ[ℂ] M :=
  A.op 1 f12 ∘ₗ A.op 1 e12 ∘ₗ (horizontal V A 3).subtype

include hr hw hs hv hk in
theorem rootPairMap_range : LinearMap.range (rootPairMap V A) ≤
    Submodule.span ℂ {currentMap A h1, currentMap A h2} := by
  rintro _ ⟨x, rfl⟩
  have h : A.op 1 f12 (A.op 1 e12 x.val) ∈ G 1 := by
    have e := current_shift V A hr hw 1 f12 _ _
      (current_shift V A hr hw 1 e12 (3 : ℕ) x.val x.property.1)
    norm_num at e
    exact e
  obtain ⟨a, ha⟩ := hs h
  have hz : ⁅h1 + h2, a⁆ = 0 := by
    apply currentMap_injective sl3Data V A hk hv
    rw [map_zero, ← currentMap_lie V A, ha, A.comm 0 1, one_intertwines V A x.property,
      highest_weights.1, highest_weights.2]
    simp only [zero_add, map_smul, LinearMap.smul_apply, Int.cast_zero, zero_mul,
      ite_self, zero_smul, add_zero, neg_smul, map_neg, LinearMap.neg_apply, add_neg_cancel]
  change A.op 1 f12 (A.op 1 e12 x.val) ∈ _
  rw [← ha]
  have hm := Submodule.mem_map_of_mem (f := currentMap A) (centralizer_highest_coroot a hz)
  rwa [Submodule.map_span, Set.image_insert_eq, Set.image_singleton] at hm

include hr hw hω hc he in
theorem rootPairMap_injective : Function.Injective (rootPairMap V A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hd : sl3Data.h ≠ 0 := by change (3 : ℂ) ≠ 0; norm_num
  have hne : 2 * (k + sl3Data.h) * (((3 : ℕ) : ℂ) - 1) ≠ 2 * sl3Data.h := by
    rw [show sl3Data.h = 3 by rfl]
    push_cast
    intro h
    apply he
    linear_combination h / 2
  apply Subtype.ext
  apply eq_zero_of_one sl3Data V A hr hω hd (by decide : (3 : ℕ) ≠ 0)
    x.property highest_ne_zero
  apply one_eq_zero_of_primary sl3Data V A hr hw hω hd hc hne x.property
  apply lowest_cyclic ((A.op 1).flip (A.op 1 e12 x.val)) hx
  intro a b ha hb
  change A.op 1 b (A.op 1 e12 x.val) = 0 at hb
  change A.op 1 ⁅a, b⁆ (A.op 1 e12 x.val) = 0
  have e := A.comm 0 1 a b (A.op 1 e12 x.val)
  rw [one_intertwines V A x.property, ha, hb] at e
  simpa using e.symm

include hr hw hs hω hv hk hc he in
theorem sl3_horizontal_three : Module.finrank ℂ (horizontal V A 3) ≤ 2 := by
  classical
  rw [← LinearMap.finrank_range_of_inj (rootPairMap_injective V A hr hw hω hc he)]
  have := Module.Finite.span_of_finite ℂ
    ((Set.finite_singleton (currentMap A h2)).insert (currentMap A h1))
  apply (Submodule.finrank_mono (rootPairMap_range V A hr hw hs hv hk)).trans
  apply (finrank_span_le_card _).trans
  rw [Set.toFinset_insert, Set.toFinset_singleton]
  exact (Finset.card_insert_le _ _).trans (by simp)

end
end VOA.AffineGeneral.VacuumCurrents

namespace VOA.Sl3CubicCoset

open AffineGeneral AffineGeneral.VacuumCurrents
noncomputable section

theorem singlet_three_upper : Module.finrank ℂ (singlets 3) ≤ 2 :=
  sl3_horizontal_three levelOneVOA levelOneAction (simple_realized sl3Data 1 level_one)
    (simple_weightOne sl3Data 1 level_one) (simple_spansOne sl3Data 1 level_one)
    (simple_sugawara sl3Data 1 level_one) (simpleVOA_isSimple sl3Data 1 level_one).vacuum_ne_zero
    one_ne_zero level_one (by norm_num)

private theorem three_card : 2 ≤ Nat.card (Partitions 3) := by
  let f : Fin 2 → Partitions 3 := fun i =>
    ⟨{(i, if i = 0 then 1 else 0)}, by fin_cases i <;> simp [weight]⟩
  have hi : Function.Injective f := by
    intro i j e
    have h := congrArg Subtype.val e
    simp only [f, Multiset.singleton_inj, Prod.mk.injEq] at h
    exact h.1
  have hk : (0 : ℂ) + 3 ≠ 0 := by norm_num
  have hd : (0 : ℂ) + 4 ≠ 0 := by norm_num
  let : FiniteDimensional ℂ (grade 0 hk 3) := piece_finite
    (ambient (affineVOA sl3Data 0 hk) levelOneVOA)
    ((universal sl3Data 0).tensor levelOneAction) 3
  have : Finite (Partitions 3) := (graded_independent 0 hk hd 3).finite
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem singlet_three : Module.finrank ℂ (singlets 3) = 2 :=
  le_antisymm singlet_three_upper (three_card.trans (singlet_lower_bound 3))

variable (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)

include hd in
theorem character_three (hn : k ∉ exceptional 3) :
    Module.finrank ℂ (grade k hk 3) = 2 :=
  le_antisymm ((character_upper_bound k hk 3 hn).trans singlet_three_upper)
    (three_card.trans (character_lower_bound k hk hd 3))

/-- In weight three, the derivative of the stress tensor and the cubic
primary exhaust the commutant. Projection onto level-one singlets is bijective. -/
theorem complete_three (hn : k ∉ exceptional 3) :
    Submodule.span ℂ (Set.range (gradedWord k hk hd 3)) = ⊤ ∧
      Function.Bijective (toSinglets k hk 3) :=
  complete_of_singlet_bound k hk hd 3 hn (singlet_three_upper.trans three_card)

/-- Explicit level conditions through the first higher-spin grade. In
particular these hold at every positive real level. -/
theorem complete_through_three (h0 : k ≠ 0) (h2 : 2 * k + 3 ≠ 0)
    (n : ℕ) (hn : n ≤ 3) :
    Submodule.span ℂ (Set.range (gradedWord k hk hd n)) = ⊤ ∧
      Function.Bijective (toSinglets k hk n) := by
  have hi : Function.Injective (toSinglets k hk n) :=
    injective_through_three sl3Data (affineVOA sl3Data k hk) (universal sl3Data k)
      levelOneVOA levelOneAction (universal_realized sl3Data k hk)
      (universal_weightOne sl3Data k hk) (vacuumA_ne_zero sl3Data k)
      (universal_sugawara sl3Data k) (universal_spansOne sl3Data k hk)
      (simple_spansOne sl3Data 1 level_one) hk h0 h2 n hn
  apply complete_of_injective k hk hd n hi
  rcases hn.eq_or_lt with rfl | h
  · exact singlet_three_upper.trans three_card
  · exact (low_singlet_character n (by omega)).le

end
end VOA.Sl3CubicCoset
