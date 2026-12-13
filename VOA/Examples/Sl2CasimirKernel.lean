/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.ZeroEigenspace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The small Casimir eigenspaces of a locally finite sl₂ action

A direct raising and lowering argument isolates the trivial representations.
It applies also when the ambient representation is infinite dimensional.
-/

namespace VOA.Sl2Casimir

open Module (End)

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  (E F H : End K M)
  (ef : ∀ x, E (F x) - F (E x) = H x)
  (hf : ∀ x, H (F x) - F (H x) = (-2 : K) • F x)

include ef hf in
theorem raising_lowering (x : M) (s : ℕ) :
    E ((F ^ (s + 1)) x) = (F ^ (s + 1)) (E x) +
      ((s : K) + 1) • (H ((F ^ s) x) + (s : K) • (F ^ s) x) := by
  induction s with
  | zero => simpa using sub_eq_iff_eq_add'.mp (ef x)
  | succ s ih =>
    rw [pow_succ' F (s + 1), Module.End.mul_apply, Module.End.mul_apply,
      sub_eq_iff_eq_add.mp (ef _), ih, map_add, map_smul, map_add, map_smul,
      pow_succ' F s, Module.End.mul_apply, Nat.cast_succ]
    linear_combination (norm := module) (-((s : K) + 1)) • hf ((F ^ s) x)

include ef hf in
private theorem lowest_weight {x : M} {s : ℕ}
    (hfe : F (E x) = 0) (hs : (F ^ (s + 1)) x = 0) :
    H ((F ^ s) x) = -(s : K) • (F ^ s) x := by
  have he := raising_lowering E F H ef hf x s
  rw [hs, map_zero, pow_succ, Module.End.mul_apply, hfe, map_zero, zero_add] at he
  have hn : (s : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  have e := (smul_eq_zero.mp he.symm).resolve_left hn
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left e

include ef hf in
/-- A stable subspace where twice the normalized Casimir is scalar, with
all positive integral highest weights excluded, consists of invariants.
Local nilpotence of the root operators suffices. -/
theorem trivial_of_casimir
    (he : ∀ x, H (E x) - E (H x) = (2 : K) • E x)
    (P : M → Prop) (hE : ∀ x, P x → P (E x)) (hF : ∀ x, P x → P (F x))
    (nilE : ∀ x, P x → ∃ n : ℕ, (E ^ n) x = 0)
    (nilF : ∀ x, P x → ∃ n : ℕ, (F ^ n) x = 0)
    {c : K} (avoid : ∀ s : ℕ, s ≠ 0 → (s : K) * (s + 2) ≠ c)
    (cas : ∀ x, P x → (2 : K) • (E (F x) + F (E x)) + H (H x) = c • x)
    {x : M} (hx : P x) :
    E x = 0 ∧ F x = 0 ∧ H x = 0 ∧ c • x = 0 := by
  obtain ⟨n, hn⟩ := nilE x hx
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Module.End.one_apply] at hn
    simp [hn]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    obtain ⟨_, hfe, hhe, _⟩ := ih (hE x hx) hn
    by_cases hz : x = 0
    · simp [hz]
    obtain ⟨s, hy, hs⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (p := fun i => (F ^ i) x = 0) (by simpa using hz) (nilF x hx)
    let y := (F ^ s) x
    have hfy : F y = 0 := by rw [pow_succ', Module.End.mul_apply] at hs; exact hs
    have hhy : H y = -(s : K) • y := lowest_weight E F H ef hf hfe hs
    have hp (i : ℕ) : P ((F ^ i) x) := by
      induction i with
      | zero => exact hx
      | succ i hi => rw [pow_succ', Module.End.mul_apply]; exact hF _ hi
    have hfy' : F (E y) = (s : K) • y := by
      have e := ef y
      rw [hfy, map_zero, hhy, zero_sub, neg_smul] at e
      exact neg_injective e
    have hc : (s : K) * (s + 2) = c := by
      have hcy := cas y (hp s)
      rw [hfy, map_zero, hfy', hhy, map_smul, hhy] at hcy
      apply sub_eq_zero.mp
      apply (smul_eq_zero.mp (show ((s : K) * (s + 2)-c) • y = 0 from ?_)).resolve_right hy
      linear_combination (norm := module) hcy
    have hs0 : s = 0 := by by_contra h; exact avoid s h hc
    subst s
    have hfx : F x = 0 := by simpa using hs
    have hhx : H x = 0 := by simpa [y] using hhy
    have hex := he x
    rw [hhe, hhx, map_zero, sub_zero] at hex
    exact ⟨(smul_eq_zero.mp hex.symm).resolve_left two_ne_zero, hfx, hhx, by simp [← hc]⟩

end VOA.Sl2Casimir
