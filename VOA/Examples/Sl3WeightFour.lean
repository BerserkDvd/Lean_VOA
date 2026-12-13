/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3CosetCharacter

/-!
# Low horizontal multiplicities for the level-one sl₃ algebra
-/

namespace VOA.Sl3CubicCoset
open AffineGeneral AffineGeneral.VacuumCurrents
noncomputable section

private theorem parts_four : Nat.card (Partitions 4) ≤ 3 := by
  let f : Fin 3 → Partitions 4 :=
    ![⟨{(0,2)}, by simp [weight]⟩, ⟨{(1,1)}, by simp [weight]⟩,
      ⟨{(0,0), (0,0)}, by simp [weight]⟩]
  have h : Function.Surjective f := by
    rintro ⟨m, hm⟩
    induction m using Multiset.induction_on with
    | empty => simp at hm
    | @cons x m _ =>
      rcases x with ⟨i,r⟩
      induction m using Multiset.induction_on with
      | empty =>
        fin_cases i <;> simp [weight] at hm
        · have : r = 2 := by omega
          subst r
          exact ⟨0, rfl⟩
        · have : r = 1 := by omega
          subst r
          exact ⟨1, rfl⟩
      | @cons y m _ =>
        rcases y with ⟨j,s⟩
        induction m using Multiset.induction_on with
        | empty =>
          fin_cases i <;> fin_cases j <;> simp [weight] at hm <;> try omega
          have hr : r = 0 := by omega
          have hs : s = 0 := by omega
          subst r s
          exact ⟨2, rfl⟩
        | @cons z m _ =>
          simp only [Multiset.map_cons, Multiset.sum_cons, weight] at hm
          split_ifs at hm <;> omega
  simpa using Nat.card_le_card_of_surjective f h

theorem singlet_four_upper : Module.finrank ℂ (singlets 4) ≤ 3 :=
  (singlet_count 4).le.trans parts_four

theorem small_singlet_upper (n : ℕ) (hn : n ≤ 2) :
    Module.finrank ℂ (singlets n) ≤ if n = 1 then 0 else 1 := by
  have e := low_character 0 (by norm_num) (by norm_num) n hn
  rw [singlet_count, ← e]
  exact character_lower_bound 0 (by norm_num) (by norm_num) n

end
end VOA.Sl3CubicCoset
