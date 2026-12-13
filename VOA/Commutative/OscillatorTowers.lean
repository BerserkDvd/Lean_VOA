/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Commutative.JacobiTripleCore

/-!
# Counting oscillator towers with arbitrary starting weights

For each colour i, the modes have weights s i + 1, s i + 2, … .
Separate multisets according to whether they contain the lowest mode
of a chosen colour. This yields both finiteness of every grade and a
coefficient formula over any commutative ring.
-/

namespace VOA.OscillatorTowers

open PowerSeries QSeries QSeries.JTP Finset
noncomputable section

variable {ι R : Type*} [CommRing R]

/-- Delete the first b oscillators from the ordinary partition series. -/
def tower (b : ℕ) : PowerSeries R := qFactorial X b * reciprocalEuler

@[simp] theorem tower_zero : (tower 0 : PowerSeries R) = reciprocalEuler := by
  simp [tower]

theorem tower_succ (b : ℕ) :
    (tower (b + 1) : PowerSeries R) = (1 - X ^ (b + 1)) * tower b := by
  rw [tower, tower, qFactorial_succ]
  ring

theorem tower_agrees (b : ℕ) : AgreeTo (b + 1) (tower b : PowerSeries R) 1 := by
  have h : AgreeTo (b + 1) (qFactorial (X : PowerSeries R) b) euler :=
    AgreeTo.of_coeff fun d hd => (coeff_euler d b (by omega)).symm
  simpa only [tower, euler_mul_reciprocal] using h.mul_right reciprocalEuler

variable (s : ι → ℕ)

/-- A letter comprises a colour and a derivative order. -/
def weight (a : ι × ℕ) : ℕ := s a.1 + 1 + a.2

abbrev Parts (d : ℕ) := {m : Multiset (ι × ℕ) // (m.map (weight s)).sum = d}

section Split

variable [DecidableEq ι] (i : ι)

def advance (j : ι) : ℕ := if j = i then s j + 1 else s j

private def bump (a : ι × ℕ) : ι × ℕ := (a.1, if a.1 = i then a.2 + 1 else a.2)
private def lower (a : ι × ℕ) : ι × ℕ := (a.1, if a.1 = i then a.2 - 1 else a.2)

private theorem weight_bump (a : ι × ℕ) :
    weight s (bump i a) = weight (advance s i) a := by
  simp only [weight, bump, advance]
  split <;> omega

private theorem lower_bump (a : ι × ℕ) : lower i (bump i a) = a := by
  rcases a with ⟨j, r⟩
  by_cases h : j = i <;> simp [lower, bump, h]

private theorem bump_lower {a : ι × ℕ} (ha : a ≠ (i, 0)) : bump i (lower i a) = a := by
  rcases a with ⟨j, r⟩
  by_cases h : j = i
  · subst j
    simp only [ne_eq, Prod.mk.injEq, true_and] at ha
    simp [lower, bump, Nat.sub_add_cancel (show 1 ≤ r by omega)]
  · simp [lower, bump, h]

/-- Multisets without the lowest mode have a shifted starting weight. -/
private def skip (d : ℕ) :
    Parts (advance s i) d ≃ {m : Parts s d // (i, 0) ∉ m.val} where
  toFun m := ⟨⟨m.val.map (bump i), by
    rw [Multiset.map_map, show weight s ∘ bump i = weight (advance s i) from
      funext (weight_bump s i)]
    exact m.property⟩, by
      intro h
      obtain ⟨⟨j, r⟩, _, e⟩ := Multiset.mem_map.mp h
      simp [bump] at e
      simp [e.1] at e⟩
  invFun m := ⟨m.val.val.map (lower i), by
    rw [Multiset.map_map]
    refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl ?_)) m.val.property
    intro a ha
    have h : a ≠ (i, 0) := fun e => m.property (e ▸ ha)
    exact (weight_bump s i (lower i a)).symm.trans (congrArg (weight s) (bump_lower i h))⟩
  left_inv m := Subtype.ext (by
    change (m.val.map (bump i)).map (lower i) = m.val
    rw [Multiset.map_map, show lower i ∘ bump i = id from funext (lower_bump i),
      Multiset.map_id])
  right_inv m := Subtype.ext (Subtype.ext (by
    change (m.val.val.map (lower i)).map (bump i) = m.val.val
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id m.val.val)
    exact fun a ha => bump_lower i (fun e => m.property (e ▸ ha))))

/-- Remove a single occurrence of the lowest mode. -/
private def takeOne (d : ℕ) (h : s i < d) :
    Parts s (d - (s i + 1)) ≃ {m : Parts s d // (i, 0) ∈ m.val} where
  toFun m := ⟨⟨(i, 0) ::ₘ m.val, by
    rw [Multiset.map_cons, Multiset.sum_cons, m.property]
    simp only [weight]
    omega⟩, Multiset.mem_cons_self _ _⟩
  invFun m := ⟨m.val.val.erase (i, 0), by
    have e := m.val.property
    rw [← Multiset.cons_erase m.property, Multiset.map_cons, Multiset.sum_cons] at e
    rw [show weight s (i, 0) = s i + 1 by simp [weight]] at e
    omega⟩
  left_inv m := Subtype.ext (Multiset.erase_cons_head _ _)
  right_inv m := Subtype.ext (Subtype.ext (Multiset.cons_erase m.property))

private def splitParts (d : ℕ) (h : s i < d) :
    Parts s (d - (s i + 1)) ⊕ Parts (advance s i) d ≃ Parts s d :=
  (Equiv.sumCongr (takeOne s i d h) (skip s i d)).trans
    (Equiv.sumCompl (fun m : Parts s d => (i, 0) ∈ m.val))

end Split

section
variable [Fintype ι]

theorem shift_product [DecidableEq ι] (i : ι) :
    (∏ j, tower (advance s i j) : PowerSeries R) =
      (1 - X ^ (s i + 1)) * ∏ j, tower (s j) := by
  have e (j : ι) : (tower (advance s i j) : PowerSeries R) =
      (if j = i then 1 - X ^ (s j + 1) else 1) * tower (s j) := by
    by_cases h : j = i <;> simp [advance, h, tower_succ]
  simp_rw [e]
  rw [prod_mul_distrib, prod_ite_eq' _ i (fun j => 1 - X ^ (s j + 1)), ite_eq_left (mem_univ i)]

private theorem large (d : ℕ) (h : ∀ i, d ≤ s i) :
    Finite (Parts s d) ∧
      coeff d (∏ i, tower (s i) : PowerSeries R) = (Nat.card (Parts s d) : R) := by
  have e (m : Parts s d) : m.val = 0 := by
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro a ha
    have hh := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (weight s) ha)
    rw [m.property, weight] at hh
    have := h a.1
    omega
  have : Subsingleton (Parts s d) := ⟨fun a b => Subtype.ext ((e a).trans (e b).symm)⟩
  refine ⟨inferInstance, ?_⟩
  have he : AgreeTo (d + 1) (∏ i, tower (s i) : PowerSeries R) (∏ _ : ι, 1) :=
    AgreeTo.finset_prod _ fun i _ => (tower_agrees (s i)).mono (Nat.succ_le_succ (h i))
  rw [he.coeff_eq (Nat.lt_succ_self d), prod_const_one, coeff_one]
  split
  next hd =>
    subst d
    have : Nonempty (Parts s 0) := ⟨⟨0, rfl⟩⟩
    rw [Nat.card_unique, Nat.cast_one]
  next hd =>
    have : IsEmpty (Parts s d) := ⟨fun m => hd (by rw [← m.property, e m]; simp)⟩
    simp

private theorem count_aux (d : ℕ) (s : ι → ℕ) :
    Finite (Parts s d) ∧
      coeff d (∏ i, tower (s i) : PowerSeries R) = (Nat.card (Parts s d) : R) := by
  classical
  by_cases h : ∃ i, s i < d
  · obtain ⟨i, hi⟩ := h
    have lt : d - (s i + 1) < d := by omega
    have dec : ∑ j, (d - advance s i j) < ∑ j, (d - s j) := by
      apply sum_lt_sum
      · intro j _
        unfold advance
        split <;> omega
      · exact ⟨i, mem_univ _, by simp [advance]; omega⟩
    obtain ⟨hl, el⟩ := count_aux (d - (s i + 1)) s
    obtain ⟨hr, er⟩ := count_aux d (advance s i)
    let E := splitParts s i d hi
    refine ⟨Finite.of_equiv _ E, ?_⟩
    rw [← Nat.card_congr E, Nat.card_sum, Nat.cast_add, ← el, ← er, shift_product,
      sub_mul, one_mul, map_sub, coeff_X_pow_mul', ite_eq_left (show s i + 1 ≤ d from hi)]
    abel
  · exact large s d (fun i => le_of_not_gt (not_exists.mp h i))
termination_by (d, ∑ i, (d - s i))
decreasing_by
  · exact Prod.Lex.left _ _ lt
  · exact Prod.Lex.right _ dec


/-- The coefficient is the number of coloured multisets with the specified
total weight. The colours can have arbitrary positive starting weights. -/
theorem coeff_product (d : ℕ) :
    coeff d (∏ i, tower (s i) : PowerSeries R) = (Nat.card (Parts s d) : R) :=
  (count_aux d s).2
end

instance parts_finite [Finite ι] (d : ℕ) : Finite (Parts s d) := by
  let := Fintype.ofFinite ι
  exact (count_aux (R := ℤ) d s).1

end


/-- Any dimension function satisfying the oscillator recurrence has
the same coefficients. -/
theorem of_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℕ → (ι → ℕ) → ℤ)
    (hstep : ∀ d s i, s i < d →
      f d s = f (d - (s i + 1)) s + f d (advance s i))
    (hbase : ∀ d s, (∀ i, d ≤ s i) → f d s = if d = 0 then 1 else 0)
    (d : ℕ) (s : ι → ℕ) :
    f d s = coeff d (∏ i, tower (s i) : PowerSeries ℤ) := by
  by_cases h : ∃ i, s i < d
  · obtain ⟨i, hi⟩ := h
    have lt : d - (s i + 1) < d := by omega
    have dec : ∑ j, (d - advance s i j) < ∑ j, (d - s j) := by
      apply sum_lt_sum
      · intro j _
        unfold advance
        split <;> omega
      · exact ⟨i, mem_univ _, by simp [advance]; omega⟩
    rw [hstep d s i hi, of_recurrence f hstep hbase (d - (s i + 1)) s,
      of_recurrence f hstep hbase d (advance s i), shift_product, sub_mul, one_mul,
      map_sub, coeff_X_pow_mul', ite_eq_left (show s i + 1 ≤ d from hi)]
    abel
  · have he : AgreeTo (d + 1) (∏ i, tower (s i) : PowerSeries ℤ) (∏ _ : ι, 1) :=
      AgreeTo.finset_prod _ fun i _ => (tower_agrees (s i)).mono
        (Nat.succ_le_succ (le_of_not_gt (not_exists.mp h i)))
    rw [he.coeff_eq (Nat.lt_succ_self d), prod_const_one, coeff_one]
    exact hbase d s (fun i => le_of_not_gt (not_exists.mp h i))
termination_by (d, ∑ i, (d - s i))
decreasing_by
  · exact Prod.Lex.left _ _ lt
  · exact Prod.Lex.right _ dec

end VOA.OscillatorTowers
