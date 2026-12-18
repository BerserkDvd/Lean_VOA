/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.KoszulSlots
import Mathlib.Data.Prod.Lex

/-!
# Ordered lists of letters as products over slots

`Core.KoszulSlots` writes monomials as products over ordered slots.  Here an ordered list of
letters is brought to that form.

* A *paired* slot `c` has an even letter `(c, 0)`, with operator `a c`, and an odd letter
  `(c, 1)`, with operator `f c` of square zero; the letters are ordered by slot, the even one
  first.  The product of the operators of an ordered list of such letters either vanishes, when
  an odd letter is repeated, or is the product over the slots of the operators
  `(a c)ᵏ (f c)^ε` (`paired_exists`).
* For slots with a single even letter, the product of the operators of an ordered list is the
  product over the slots of the powers `(a c)ᵏ` (`unpaired_exists`).

In both cases the rank of the list, the sum of the ranks of its letters, is the rank of the
states of the slots (`pairRank`, `powRank`).

## Main declarations

* `KoszulSlots.letterOp`, `letterRank`, `pairRank`, `pairRank_single_add` — paired slots.
* `KoszulSlots.powOp`, `powRank`, `powRank_single_add` — slots with one letter.
* `KoszulSlots.paired_exists`, `unpaired_exists` — **ordered lists are products over slots.**
* `KoszulSlots.prod_map_eq_zero` — a product with a vanishing factor.
-/

namespace VOA.KoszulSlots

open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {Λ : Type*} [LinearOrder Λ]

/-! ## §1  Ranks -/

/-- The operator of a letter of a paired slot. -/
def letterOp (a f : Λ → End ℂ M) (l : Λ ×ₗ Fin 2) : End ℂ M :=
  if (ofLex l).2 = 0 then a (ofLex l).1 else f (ofLex l).1

/-- The rank of a letter of a paired slot. -/
def letterRank (ra rf : Λ → ℕ) (l : Λ ×ₗ Fin 2) : ℕ :=
  if (ofLex l).2 = 0 then ra (ofLex l).1 else rf (ofLex l).1

/-- The rank of the states of paired slots. -/
def pairRank (ra rf : Λ → ℕ) (κ : Λ →₀ ℕ × Fin 2) : ℕ :=
  ∑ c ∈ κ.support, ((κ c).1 * ra c + (κ c).2.val * rf c)

omit [LinearOrder Λ] in
@[simp] theorem pairRank_zero (ra rf : Λ → ℕ) : pairRank ra rf 0 = 0 := by
  rw [pairRank, Finsupp.support_zero, Finset.sum_empty]

theorem pairRank_single_add (ra rf : Λ → ℕ) {a : Λ} (t : ℕ × Fin 2) {f : Λ →₀ ℕ × Fin 2}
    (hf : ∀ c ∈ f.support, a < c) :
    pairRank ra rf (Finsupp.single a t + f) = t.1 * ra a + t.2.val * rf a + pairRank ra rf f := by
  by_cases ht : t = 0
  · rw [ht, Finsupp.single_zero, zero_add]
    simp
  · have ha : a ∉ f.support := fun h => lt_irrefl a (hf a h)
    rw [pairRank, Finsupp.support_single_add ha ht, Finset.sum_cons, single_add_apply_self hf,
      pairRank]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [single_add_apply_of_mem hf hc]

/-- The powers of the operator of a slot with one letter. -/
def powOp (a : Λ → End ℂ M) (l : Λ) (k : ℕ) : End ℂ M := a l ^ k

omit [LinearOrder Λ] in
theorem powOp_zero (a : Λ → End ℂ M) (l : Λ) : powOp a l 0 = 1 := pow_zero _

/-- The rank of the states of slots with one letter. -/
def powRank (ra : Λ → ℕ) (ω : Λ →₀ ℕ) : ℕ := ∑ c ∈ ω.support, ω c * ra c

omit [LinearOrder Λ] in
@[simp] theorem powRank_zero (ra : Λ → ℕ) : powRank ra 0 = 0 := by
  rw [powRank, Finsupp.support_zero, Finset.sum_empty]

theorem powRank_single_add (ra : Λ → ℕ) {a : Λ} (k : ℕ) {f : Λ →₀ ℕ}
    (hf : ∀ c ∈ f.support, a < c) :
    powRank ra (Finsupp.single a k + f) = k * ra a + powRank ra f := by
  by_cases hk : k = 0
  · rw [hk, Finsupp.single_zero, zero_add, Nat.zero_mul, Nat.zero_add]
  · have ha : a ∉ f.support := fun h => lt_irrefl a (hf a h)
    rw [powRank, Finsupp.support_single_add ha hk, Finset.sum_cons, single_add_apply_self hf,
      powRank]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [single_add_apply_of_mem hf hc]

omit [LinearOrder Λ] in
/-- A product over a list with a vanishing factor vanishes. -/
theorem prod_map_eq_zero {ι : Type*} (A : ι → End ℂ M) {l : List ι} {i : ι} (hi : i ∈ l)
    (h0 : A i = 0) : (l.map A).prod = 0 := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · rw [h0, zero_mul]
    · rw [ih h, mul_zero]

theorem erase_support_lt {T : Type*} [AddZeroClass T] {κ : Λ →₀ T} {a : Λ}
    (hge : ∀ c ∈ κ.support, a ≤ c) : ∀ c ∈ (κ.erase a).support, a < c := by
  intro c hc
  rw [Finsupp.support_erase, Finset.mem_erase] at hc
  exact lt_of_le_of_ne (hge c hc.2) (Ne.symm hc.1)

omit [LinearOrder Λ] in
theorem single_add_erase_apply_ne {T : Type*} [AddZeroClass T] (κ : Λ →₀ T) {a c : Λ} (t : T)
    (hc : c ≠ a) : (Finsupp.single a t + κ.erase a) c = κ c := by
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hc, zero_add, Finsupp.erase_ne hc]

omit [LinearOrder Λ] in
theorem mem_support_of_single_add_erase {T : Type*} [AddZeroClass T] {κ : Λ →₀ T} {a c : Λ}
    {t : T} (hc : c ∈ (Finsupp.single a t + κ.erase a).support) (hca : c ≠ a) :
    c ∈ κ.support := by
  rw [Finsupp.mem_support_iff, single_add_erase_apply_ne κ t hca] at hc
  exact Finsupp.mem_support_iff.mpr hc

/-! ## §2  Ordered lists -/

/-- **The product of the operators of an ordered list of letters of paired slots** vanishes or
is a product over the slots. -/
theorem paired_exists (a f : Λ → End ℂ M) (ra rf : Λ → ℕ) (hff : ∀ c, f c * f c = 0) :
    ∀ v : List (Λ ×ₗ Fin 2), v.Pairwise (· ≤ ·) →
      (v.map (letterOp a f)).prod = 0 ∨
      ∃ κ : Λ →₀ ℕ × Fin 2, (v.map (letterOp a f)).prod = sprod (pairOp a f) κ ∧
        (∀ c ∈ κ.support, ∃ l ∈ v, (ofLex l).1 = c) ∧
        (∀ c, (∀ l ∈ v, (ofLex l).1 = c → (ofLex l).2 = 1) → (κ c).1 = 0) ∧
        pairRank ra rf κ = (v.map (letterRank ra rf)).sum := by
  intro v
  induction v with
  | nil =>
    intro _
    refine Or.inr ⟨0, ?_, ?_, ?_, ?_⟩
    · rw [List.map_nil, List.prod_nil, sprod_zero]
    · intro c hc
      rw [Finsupp.support_zero] at hc
      exact absurd hc (Finset.notMem_empty c)
    · intro c _
      rfl
    · rw [pairRank_zero, List.map_nil, List.sum_nil]
  | cons l v ih =>
    intro hs
    rw [List.pairwise_cons] at hs
    obtain ⟨hl, hv⟩ := hs
    rcases ih hv with h0 | ⟨κ, hκ, hsupp, hzero, hrank⟩
    · left
      rw [List.map_cons, List.prod_cons, h0, mul_zero]
    · have hge : ∀ c ∈ κ.support, (ofLex l).1 ≤ c := by
        intro c hc
        obtain ⟨l', hl', rfl⟩ := hsupp c hc
        rcases (Prod.Lex.le_iff).mp (hl l' hl') with h1 | h1
        · exact le_of_lt h1
        · exact le_of_eq h1.1
      have hf' := erase_support_lt hge
      have hdec : Finsupp.single (ofLex l).1 (κ (ofLex l).1) + κ.erase (ofLex l).1 = κ :=
        Finsupp.single_add_erase _ κ
      have hsp : sprod (pairOp a f) κ =
          pairOp a f (ofLex l).1 (κ (ofLex l).1) * sprod (pairOp a f) (κ.erase (ofLex l).1) := by
        conv_lhs => rw [← hdec]
        exact sprod_single_add' (pairOp_zero a f) _ hf'
      have hrk : pairRank ra rf κ = (κ (ofLex l).1).1 * ra (ofLex l).1 +
          (κ (ofLex l).1).2.val * rf (ofLex l).1 + pairRank ra rf (κ.erase (ofLex l).1) := by
        conv_lhs => rw [← hdec]
        exact pairRank_single_add ra rf _ hf'
      have hsupp' : ∀ (t : ℕ × Fin 2),
          ∀ c ∈ (Finsupp.single (ofLex l).1 t + κ.erase (ofLex l).1).support,
            ∃ l' ∈ l :: v, (ofLex l').1 = c := by
        intro t c hc
        by_cases hc0 : c = (ofLex l).1
        · exact ⟨l, List.mem_cons_self, hc0.symm⟩
        · obtain ⟨l', hl', e⟩ := hsupp c (mem_support_of_single_add_erase hc hc0)
          exact ⟨l', List.mem_cons_of_mem _ hl', e⟩
      by_cases hbit : (ofLex l).2 = 0
      · -- an even letter
        right
        refine ⟨Finsupp.single (ofLex l).1 ((κ (ofLex l).1).1 + 1, (κ (ofLex l).1).2) +
          κ.erase (ofLex l).1, ?_, hsupp' _, ?_, ?_⟩
        · rw [List.map_cons, List.prod_cons, hκ, hsp, sprod_single_add' (pairOp_zero a f) _ hf',
            letterOp, ite_eq_left hbit, ← mul_assoc]
          congr 1
          rw [pairOp, pairOp, pow_succ', mul_assoc]
        · intro c hc
          by_cases hc0 : c = (ofLex l).1
          · exact absurd (hbit ▸ hc l List.mem_cons_self hc0.symm) fin2_zero_ne_one
          · rw [single_add_erase_apply_ne κ _ hc0]
            exact hzero c fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')
        · rw [pairRank_single_add ra rf _ hf', List.map_cons, List.sum_cons, ← hrank, hrk,
            letterRank, ite_eq_left hbit]
          ring
      · -- an odd letter
        have hbit1 : (ofLex l).2 = 1 := by
          by_contra h
          exact hbit (fin2_eq_zero_of_ne_one h)
        have hk0 : (κ (ofLex l).1).1 = 0 := by
          refine hzero _ fun l' hl' e => ?_
          rcases (Prod.Lex.le_iff).mp (hl l' hl') with h1 | h1
          · exact absurd h1 (by rw [e]; exact lt_irrefl _)
          · have h2 : (1 : Fin 2) ≤ (ofLex l').2 := hbit1 ▸ h1.2
            by_contra hne
            rw [fin2_eq_zero_of_ne_one hne] at h2
            exact absurd h2 (by decide)
        have hlop : letterOp a f l = f (ofLex l).1 := by
          rw [letterOp, ite_eq_right hbit]
        by_cases hodd : (κ (ofLex l).1).2 = 1
        · left
          have ht : pairOp a f (ofLex l).1 (κ (ofLex l).1) = f (ofLex l).1 := by
            rw [pairOp, hk0, hodd, pow_zero, one_mul]
            exact pow_one _
          rw [List.map_cons, List.prod_cons, hκ, hsp, ht, hlop, ← mul_assoc, hff, zero_mul]
        · right
          have ht : κ (ofLex l).1 = 0 := Prod.ext hk0 (fin2_eq_zero_of_ne_one hodd)
          refine ⟨Finsupp.single (ofLex l).1 (0, 1) + κ.erase (ofLex l).1, ?_, hsupp' _, ?_, ?_⟩
          · rw [List.map_cons, List.prod_cons, hκ, hsp, ht, pairOp_zero, one_mul,
              sprod_single_add' (pairOp_zero a f) _ hf', hlop]
            congr 1
          · intro c hc
            by_cases hc0 : c = (ofLex l).1
            · rw [hc0, single_add_apply_self hf']
            · rw [single_add_erase_apply_ne κ _ hc0]
              exact hzero c fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')
          · rw [pairRank_single_add ra rf _ hf', List.map_cons, List.sum_cons, ← hrank, hrk, ht,
              letterRank, ite_eq_right hbit]
            simp

/-- **The product of the operators of an ordered list of letters, one for each slot,** is a
product of powers over the slots. -/
theorem unpaired_exists (a : Λ → End ℂ M) (ra : Λ → ℕ) :
    ∀ v : List Λ, v.Pairwise (· ≤ ·) →
      ∃ ω : Λ →₀ ℕ, (v.map a).prod = sprod (powOp a) ω ∧ (∀ c ∈ ω.support, c ∈ v) ∧
        powRank ra ω = (v.map ra).sum := by
  intro v
  induction v with
  | nil =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [List.map_nil, List.prod_nil, sprod_zero]
    · intro c hc
      rw [Finsupp.support_zero] at hc
      exact absurd hc (Finset.notMem_empty c)
    · rw [powRank_zero, List.map_nil, List.sum_nil]
  | cons l v ih =>
    intro hs
    rw [List.pairwise_cons] at hs
    obtain ⟨hl, hv⟩ := hs
    obtain ⟨ω, hω, hsupp, hrank⟩ := ih hv
    have hge : ∀ c ∈ ω.support, l ≤ c := fun c hc => hl c (hsupp c hc)
    have hf' := erase_support_lt hge
    have hdec : Finsupp.single l (ω l) + ω.erase l = ω := Finsupp.single_add_erase _ ω
    have hsp : sprod (powOp a) ω = powOp a l (ω l) * sprod (powOp a) (ω.erase l) := by
      conv_lhs => rw [← hdec]
      exact sprod_single_add' (powOp_zero a) _ hf'
    have hrk : powRank ra ω = ω l * ra l + powRank ra (ω.erase l) := by
      conv_lhs => rw [← hdec]
      exact powRank_single_add ra _ hf'
    refine ⟨Finsupp.single l (ω l + 1) + ω.erase l, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, hω, hsp, sprod_single_add' (powOp_zero a) _ hf',
        ← mul_assoc]
      congr 1
      rw [powOp, powOp, pow_succ']
    · intro c hc
      by_cases hc0 : c = l
      · rw [hc0]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsupp c (mem_support_of_single_add_erase hc hc0))
    · rw [powRank_single_add ra _ hf', List.map_cons, List.sum_cons, ← hrank, hrk]
      ring

end VOA.KoszulSlots
