/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixWeightBounds

/-!
# Root strings and the extremal weights of a matrix action

The matrix-unit commutators give the full string starting at a vector
killed by a raising operator. In particular the weights of maximal
squared norm are closed under interchanging any two coordinates.
-/

namespace VOA.TypeAWeyl
open Finset
noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

namespace Action

variable {A : Action n M} {G : Submodule ℂ M} {x : M} {w : Fin n → ℤ}
  {i j : Fin n}

theorem Stable.string_mem (h : A.Stable G) (hx : x ∈ A.space G w) (i j : I) (r : ℕ) :
    (A.E j i)^[r] x ∈ A.space G (w + r • root j i) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Function.iterate_succ_apply', add_smul, one_smul, ← add_assoc]
    exact h.move j i ih

theorem Stable.string_raise (h : A.Stable G) (hx : x ∈ A.space G w) (hne : i ≠ j)
    (he : A.E i j x = 0) (r : ℕ) :
    A.E i j ((A.E j i)^[r + 1] x) =
      (((r : ℂ) + 1) * (w i - (w j : ℂ) - r)) • (A.E j i)^[r] x := by
  have step (s : ℕ) : A.E i j ((A.E j i)^[s + 1] x) =
      A.E j i (A.E i j ((A.E j i)^[s] x)) +
        ((w i : ℂ) - w j - 2 * s) • (A.E j i)^[s] x := by
    have hv := h.string_mem hx i j s
    rw [Function.iterate_succ_apply', A.comm, ite_eq_left rfl, ite_eq_left rfl, hv.2, hv.2,
      ← sub_smul]
    congr 2
    simp [root, hne, hne.symm]
    ring
  induction r with
  | zero => rw [step 0]; simp [he]
  | succ r ih =>
    rw [step (r + 1), ih, map_smul, ← Function.iterate_succ_apply' (A.E j i) r x,
      ← add_smul, Nat.cast_succ]
    congr 1
    ring

theorem Stable.string_nonzero (h : A.Stable G) (hx : x ∈ A.space G w) (hx' : x ≠ 0)
    (hne : i ≠ j) (he : A.E i j x = 0) (r : ℕ) (hr : (r : ℤ) ≤ w i - w j) :
    (A.E j i)^[r] x ≠ 0 := by
  induction r with
  | zero => exact hx'
  | succ r ih =>
    intro hz
    have hs := h.string_raise hx hne he r
    rw [hz, map_zero] at hs
    have ha : (w i : ℂ) - w j - r ≠ 0 := by
      exact_mod_cast (show w i - w j - r ≠ 0 by omega)
    have hb : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast (show r + 1 ≠ 0 by omega)
    exact smul_ne_zero (mul_ne_zero hb ha) (ih (by omega)) hs.symm

def Occurs (A : Action n M) (G : Submodule ℂ M) (w : Wt) : Prop :=
  ∃ x ∈ A.space G w, x ≠ 0

theorem Stable.extreme_swap (h : A.Stable G) (hw : A.Occurs G w)
    (hm : ∀ u, A.Occurs G u → normSq u ≤ normSq w) (i j : I) :
    A.Occurs G (w ∘ Equiv.swap i j) := by
  have aux (a b : I) (hle : w b ≤ w a) (hab : a ≠ b) :
      A.Occurs G (w ∘ Equiv.swap a b) := by
    obtain ⟨v,hv,hv'⟩ := hw
    have he : A.E a b v = 0 := by
      by_contra hne
      have c := hm _ ⟨_,h.move a b hv,hne⟩
      rw [normSq_step w a b hab] at c
      omega
    let r := (w a - w b).toNat
    have hr : (r : ℤ) = w a - w b := Int.toNat_of_nonneg (by omega)
    have eq : w ∘ Equiv.swap a b = w + r • root b a := by
      ext s
      by_cases ha : s = a
      · subst s
        simp [root, hab, hr]
      by_cases hb : s = b
      · subst s
        simp [root, hab.symm, hr]
      simp [Equiv.swap_apply_of_ne_of_ne ha hb, root, ha, hb]
    rw [eq]
    exact ⟨_,h.string_mem hv a b r,h.string_nonzero hv hv' hab he r hr.le⟩
  by_cases e : i = j
  · subst j
    simpa using hw
  rcases le_total (w j) (w i) with hl | hl
  · exact aux i j hl e
  rw [Equiv.swap_comm]
  exact aux j i hl (Ne.symm e)

end Action

end
end VOA.TypeAWeyl
