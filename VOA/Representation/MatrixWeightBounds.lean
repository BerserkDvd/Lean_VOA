/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixSpectrum

/-!
# Weight bounds for sums of at most q roots

The coordinate and total variation bounds control the two terms of
the Casimir separately. This also bounds the degree of an eigenvector
when the second module satisfies the level-one energy bound.
-/

namespace VOA.TypeAWeyl
open Finset
noncomputable section
variable {n q : ℕ} {w : Fin n → ℤ}
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

structure WeightBound (q : ℕ) (w : Fin n → ℤ) : Prop where
  coord : ∀ i, |w i| ≤ (q : ℤ)
  total : ∑ i, |w i| ≤ 2 * (q : ℤ)

namespace WeightBound

theorem zero : WeightBound 0 (0 : Wt) := by
  constructor <;> simp

theorem neg (h : WeightBound q w) : WeightBound q (-w) := by
  constructor
  · simpa using h.coord
  · simpa using h.total

theorem step (h : WeightBound q w) (i j : I) {r : ℕ} (hr : q < r) :
    WeightBound r (w + root i j) := by
  have hd (a : I) : |root i j a| ≤ 1 := by
    simp only [root, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have ht : ∑ a, |root i j a| ≤ 2 := by
    calc
      _ ≤ ∑ a, ((if a = i then (1 : ℤ) else 0) + (if a = j then 1 else 0)) := by
        apply sum_le_sum
        intro a _
        simp only [root, Pi.sub_apply, Pi.single_apply]
        split_ifs <;> norm_num
      _ = _ := by simp [sum_add_distrib]
  constructor
  · intro a
    refine (abs_add_le _ _).trans ?_
    have := hd a
    have := h.coord a
    omega
  · simp only [Pi.add_apply]
    refine (sum_le_sum fun a _ => abs_add_le (w a) (root i j a)).trans ?_
    rw [sum_add_distrib]
    have := h.total
    omega

theorem norm (h : WeightBound q w) : normSq w ≤ 2 * (q : ℤ)^2 := by
  calc
    _ ≤ ∑ i, (q : ℤ) * |w i| := by
      apply sum_le_sum
      intro i _
      simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right (h.coord i) (abs_nonneg (w i))
    _ ≤ (q : ℤ) * (2 * q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h.total (by positivity)
    _ = _ := by ring

theorem differences (h : WeightBound q w) [NeZero n] :
    ∑ i, ∑ j ∈ Ioi i, |w i - w j| ≤ ((n : ℤ) - 1) * (2 * q) := by
  have e := sum_pairs (fun i (_ : I) => |w i|)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at e
  calc
    _ ≤ ∑ i, ∑ j ∈ Ioi i, (|w i| + |w j|) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_sub _ _
    _ = ((n : ℤ) - 1) * ∑ i, |w i| := by rw [sub_mul, one_mul, e, add_sub_cancel_right]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.total (by have := NeZero.pos n; omega)

theorem degree [NeZero n] (h : WeightBound q w) {k d : ℕ} (hq : 0 < q)
    (he : 2 * ((k : ℤ) + n) * q = (∑ i, ∑ j ∈ Ioi i, |w i - w j|) + normSq w)
    (hd : (d : ℤ) - q ≥ normSq w / 2) :
    k + 1 ≤ q ∧ q * (k + 2) ≤ d ∧ (k + 1) * (k + 2) ≤ d := by
  have lo : 2 * (q : ℤ) * (k + 1) ≤ normSq w := by linarith [h.differences]
  have hq' : (k : ℤ) + 1 ≤ q := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (q : ℤ) by positivity)
    nlinarith [h.norm]
  have hd' : (q : ℤ) * (k + 2) ≤ d := by
    have : normSq w ≤ 2 * ((d : ℤ) - q) + 1 := by omega
    linarith
  have a : k + 1 ≤ q := by exact_mod_cast hq'
  have b : q * (k + 2) ≤ d := by exact_mod_cast hd'
  exact ⟨a, b, (Nat.mul_le_mul_right _ a).trans b⟩

end WeightBound

/-- A weight detecting the common Casimir eigenvalue on a finite submodule. -/
theorem Action.Integral.max_weight {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A : Action n M} (hi : A.Integral) {G : Submodule ℂ M} [FiniteDimensional ℂ G]
    (h : A.Stable G) (hn : G ≠ ⊥) {c : ℂ} (hc : ∀ v ∈ G, A.cas v = c • v) :
    ∃ u : Wt, (∃ x ∈ A.space G u, x ≠ 0) ∧
      c = (↑((∑ i, ∑ j ∈ Ioi i, |u i - u j|) + normSq u) : ℂ) := by
  classical
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨f,hf,he⟩ := hi.decompose h hv
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (he.symm ▸ hne :
    ∑ a ∈ f.support, f a ≠ 0)
  have hs := h.finite_weights
  obtain ⟨u,hu,hm⟩ := exists_max_image hs.toFinset normSq
    ⟨a, hs.mem_toFinset.mpr ⟨_,hf a,ha⟩⟩
  obtain ⟨x,hx,hx'⟩ := hs.mem_toFinset.mp hu
  have ann (i j : I) (hij : i ≠ j) (hl : u j ≤ u i) : A.E i j x = 0 := by
    by_contra hx''
    have e := hm _ (hs.mem_toFinset.mpr ⟨_, h.move i j hx, hx''⟩)
    rw [normSq_step u i j hij] at e
    omega
  exact ⟨u, ⟨x,hx,hx'⟩, smul_left_injective ℂ hx'
    ((hc _ hx.1).symm.trans (Action.cas_at_max hx ann))⟩

end
end VOA.TypeAWeyl
