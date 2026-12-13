/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixStrings

/-!
# Saturating the matrix Casimir bound

At the largest possible Casimir for a sum of at most q roots, one
coordinate is q and another is -q. The root strings then detect
every specified multiple of a root in the same stable subspace.
-/

namespace VOA.TypeAWeyl
open Finset
noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

variable {q : ℕ} {w : Fin n → ℤ}

theorem WeightBound.saturation (h : WeightBound q w) (hq : 0 < q)
    (he : 2 * (q : ℤ) ^ 2 ≤ normSq w) (hz : ∑ i, w i = 0) :
    (∃ i, w i = q) ∧ (∃ j, w j = -(q : ℤ)) := by
  have hb (i : I) (_ : i ∈ univ) : w i ^ 2 ≤ (q : ℤ) * |w i| := by
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right (h.coord i) (abs_nonneg (w i))
  have hall : normSq w = ∑ i, (q : ℤ) * |w i| := by
    refine le_antisymm (sum_le_sum hb) ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left h.total (by positivity)).trans (by nlinarith)
  have extremal (i : I) : w i = 0 ∨ |w i| = (q : ℤ) := by
    have eq := (sum_eq_sum_iff_of_le hb).mp hall i (mem_univ i)
    rw [← sq_abs, sq] at eq
    by_cases e : w i = 0
    · exact Or.inl e
    exact Or.inr (mul_right_cancel₀ (abs_ne_zero.mpr e) eq)
  have ne : w ≠ 0 := by
    rintro rfl
    have : 0 < 2 * (q : ℤ) ^ 2 := by positivity
    simpa [normSq] using this.trans_le he
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
  change w a ≠ 0 at ha
  constructor
  · by_contra! e
    have hn (i : I) : w i ≤ 0 := by
      by_contra! hi
      exact e i ((abs_of_pos hi).symm.trans ((extremal i).resolve_left hi.ne'))
    exact (sum_neg' (fun i _ => hn i) ⟨a,mem_univ a,lt_of_le_of_ne (hn a) ha⟩).ne hz
  · by_contra! e
    have hn (i : I) : 0 ≤ w i := by
      by_contra! hi
      have t := (extremal i).resolve_left hi.ne
      rw [abs_of_neg hi] at t
      exact e i (by omega)
    exact (sum_pos' (fun i _ => hn i) ⟨a,mem_univ a,lt_of_le_of_ne (hn a) ha.symm⟩).ne' hz

theorem WeightBound.root_of_pair (h : WeightBound q w) {i j : I} (hij : i ≠ j)
    (hi : w i = (q : ℤ)) (hj : w j = -(q : ℤ)) : w = q • root i j := by
  ext a
  by_cases ei : a = i
  · subst a
    simp [root, hij, hi]
  by_cases ej : a = j
  · subst a
    simp [root, hij.symm, hj]
  have hb : ∑ x ∈ ({a,i,j} : Finset I), |w x| ≤ 2 * (q : ℤ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans h.total
  simp [ei, ej, hij, hi, hj] at hb
  have hw : w a = 0 := abs_eq_zero.mp (by have := abs_nonneg (w a); omega)
  simp [root, ei, ej, hw]

namespace Action

variable {A : Action n M} {G : Submodule ℂ M}

private theorem move_pair (h : A.Stable G) (hb : ∀ u, A.Occurs G u → WeightBound q u)
    (hw : A.Occurs G w) (he : 2 * (q : ℤ) ^ 2 ≤ normSq w)
    (hzero : ∑ i, w i = 0) (hq : 0 < q) {i j : I} (hij : i ≠ j) :
    A.Occurs G (q • root i j) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb'⟩⟩ := (hb w hw).saturation hq he hzero
  have hm (u) (hu : A.Occurs G u) := (hb u hu).norm.trans he
  let σ := Equiv.swap i a
  let c := σ.symm b
  have hi : (w ∘ σ) i = q := by simp [σ,ha]
  have hc : (w ∘ σ) c = -(q : ℤ) := by simp [c,hb']
  have hne : i ≠ c := by
    intro e
    rw [e] at hi
    omega
  have hs := h.extreme_swap hw hm i a
  have hn : normSq (w ∘ σ) = normSq w := Equiv.sum_comp σ (fun i => w i ^ 2)
  have ht := h.extreme_swap hs (fun u hu => (hm u hu).trans_eq hn.symm) j c
  have hw' : (w ∘ σ) ∘ Equiv.swap j c = q • root i j :=
    (hb _ ht).root_of_pair hij (by rw [Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hij hne, hi]) (by rw [Function.comp_apply,
        Equiv.swap_apply_left, hc])
  exact hw' ▸ ht

theorem Integral.root_of_casimir [NeZero n] [FiniteDimensional ℂ G]
    (hi : A.Integral) (h : A.Stable G) (hn : G ≠ ⊥)
    (hb : ∀ u, A.Occurs G u → WeightBound q u)
    (hz : ∀ u, A.Occurs G u → ∑ i, u i = 0)
    (hq : 0 < q)
    (hc : ∀ v ∈ G, A.cas v = (2 * ((q : ℂ) - 1 + n) * q) • v)
    {i j : I} (hij : i ≠ j) : A.Occurs G (q • root i j) := by
  obtain ⟨w,hw,he⟩ := hi.max_weight h hn hc
  have e : 2 * ((q : ℤ) - 1 + n) * q = (∑ a, ∑ b ∈ Ioi a, |w a - w b|) + normSq w := by
    apply Int.cast_injective (α := ℂ)
    push_cast at he ⊢
    exact he
  exact move_pair h hb hw (by linarith [(hb _ hw).differences]) (hz _ hw) hq hij

end Action

end
end VOA.TypeAWeyl
