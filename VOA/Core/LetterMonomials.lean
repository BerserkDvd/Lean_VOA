/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.SortedSlots
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sum.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Monomials in letters, with two kinds of slots

Let `L` be a set of letters with operators `op x`.  Some letters are arranged in pairs `a l`, `c l`,
labelled by the *paired slots* `l`, where `c l` is odd: the square of its operator vanishes.  Others
are single, `z ν`, labelled by the *single slots* `ν`.  The operators of the remaining letters
vanish.

* **Ordered words.**  Order the letters by the slots, the paired slots first, and `a l` before
  `c l`. The product of the operators of an ordered word vanishes or is a product over the slots, of
  the same rank (`LetterMonomials.sorted_prod`).
* **Two arrangements.**  A state of the slots has a *content*, the number of times that it uses
  every letter.  If the same letters are arranged in slots in two ways, with the same odd letters,
  there is an injective map from the states of one arrangement to those of the other that preserves
  the contents, and so the degrees for every assignment of degrees to the letters
  (`LetterMonomials.exists_relabel`).

## Main declarations

* **`LetterMonomials.sorted_prod`** — ordered words are products over slots.
* `LetterMonomials.content`, `LetterMonomials.degree`, `content_injective`, `exists_content`.
* **`LetterMonomials.exists_relabel`** — the comparison of two arrangements.
-/

namespace VOA.LetterMonomials

open Module (End)
open KoszulSlots

/-! ## §1  Ordered words -/

section Words

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable {L Λ Z : Type*} [LinearOrder Λ] [LinearOrder Z]

/-- The order type of the letters: the two letters of the paired slots, the letters of the single
slots, and the letters that are not used. -/
abbrev Key (Λ Z : Type*) := (Λ ×ₗ Fin 2) ⊕ₗ (Z ⊕ₗ Unit)

/-- The letter of a paired slot with a given key. -/
def toPair (k : Key Λ Z) : Option (Λ ×ₗ Fin 2) :=
  match ofLex k with
  | Sum.inl l => some l
  | Sum.inr _ => none

/-- The letter of a single slot with a given key. -/
def toSingle (k : Key Λ Z) : Option Z :=
  match ofLex k with
  | Sum.inl _ => none
  | Sum.inr y => match ofLex y with
    | Sum.inl ν => some ν
    | Sum.inr _ => none

/-- The operators of the letters, given by their keys. -/
def keyOp (A C : Λ → End ℂ M) (B : Z → End ℂ M) (k : Key Λ Z) : End ℂ M :=
  match ofLex k with
  | Sum.inl l => letterOp A C l
  | Sum.inr y => match ofLex y with
    | Sum.inl ν => B ν
    | Sum.inr _ => 0

/-- The ranks of the letters, given by their keys. -/
def keyRank (ra rc : Λ → ℕ) (rz : Z → ℕ) (k : Key Λ Z) : ℕ :=
  match ofLex k with
  | Sum.inl l => letterRank ra rc l
  | Sum.inr y => match ofLex y with
    | Sum.inl ν => rz ν
    | Sum.inr _ => 0

omit [LinearOrder Λ] [LinearOrder Z] in
theorem key_cases (k : Key Λ Z) : (∃ l, k = toLex (Sum.inl l)) ∨
    (∃ ν, k = toLex (Sum.inr (toLex (Sum.inl ν)))) ∨ k = toLex (Sum.inr (toLex (Sum.inr ()))) := by
  rcases h : ofLex k with l | y
  · exact Or.inl ⟨l, by rw [← h]; rfl⟩
  · rcases h' : ofLex y with ν | u
    · refine Or.inr (Or.inl ⟨ν, ?_⟩)
      rw [← h', toLex_ofLex, ← h]
      rfl
    · refine Or.inr (Or.inr ?_)
      change ofLex y = Sum.inr () at h'
      rw [← h', toLex_ofLex, ← h]
      rfl

/-- The product of the operators of an ordered word is the product of those of its letters in paired
slots and of those of its letters in single slots, or it vanishes. -/
theorem prod_blocks (A C : Λ → End ℂ M) (B : Z → End ℂ M) (ra rc : Λ → ℕ) (rz : Z → ℕ) :
    ∀ w : List (Key Λ Z), w.Pairwise (· ≤ ·) → (w.map (keyOp A C B)).prod = 0 ∨
      ((w.map (keyOp A C B)).prod = ((w.filterMap toPair).map (letterOp A C)).prod *
          ((w.filterMap toSingle).map B).prod ∧
        (w.map (keyRank ra rc rz)).sum = ((w.filterMap toPair).map (letterRank ra rc)).sum +
          ((w.filterMap toSingle).map rz).sum) := by
  intro w
  induction w with
  | nil => exact fun _ => Or.inr ⟨by simp, by simp⟩
  | cons k w ih =>
    intro hs
    rw [List.pairwise_cons] at hs
    obtain ⟨hk, hw⟩ := hs
    rcases ih hw with h | ⟨h1, h2⟩
    · left
      rw [List.map_cons, List.prod_cons, h, mul_zero]
    · rcases key_cases k with ⟨l, rfl⟩ | ⟨ν, rfl⟩ | rfl
      · right
        have e1 : toPair (toLex (Sum.inl l) : Key Λ Z) = some l := rfl
        have e2 : toSingle (toLex (Sum.inl l) : Key Λ Z) = none := rfl
        constructor
        · rw [List.map_cons, List.prod_cons, h1, List.filterMap_cons_some e1,
            List.filterMap_cons_none e2, List.map_cons, List.prod_cons, mul_assoc]
          rfl
        · rw [List.map_cons, List.sum_cons, h2, List.filterMap_cons_some e1,
            List.filterMap_cons_none e2, List.map_cons, List.sum_cons, add_assoc]
          rfl
      · right
        have e1 : toPair (toLex (Sum.inr (toLex (Sum.inl ν))) : Key Λ Z) = none := rfl
        have e2 : toSingle (toLex (Sum.inr (toLex (Sum.inl ν))) : Key Λ Z) = some ν := rfl
        have e3 : w.filterMap toPair = [] := List.filterMap_eq_nil_iff.mpr fun y hy => by
          rcases key_cases y with ⟨l, rfl⟩ | ⟨ν', rfl⟩ | rfl
          · exact absurd (hk _ hy) Sum.Lex.not_inr_le_inl
          · rfl
          · rfl
        constructor
        · rw [List.map_cons, List.prod_cons, h1, List.filterMap_cons_none e1,
            List.filterMap_cons_some e2, List.map_cons, List.prod_cons, e3, List.map_nil,
            List.prod_nil, one_mul, one_mul]
          rfl
        · rw [List.map_cons, List.sum_cons, h2, List.filterMap_cons_none e1,
            List.filterMap_cons_some e2, List.map_cons, List.sum_cons, e3, List.map_nil,
            List.sum_nil, zero_add, zero_add]
          rfl
      · left
        rw [List.map_cons, List.prod_cons]
        exact zero_mul _

/-- **The product of the operators of an ordered word** vanishes or is a product over the slots, of
the same rank. -/
theorem sorted_prod {op : L → End ℂ M} {r : L → ℕ} {key : L → Key Λ Z} {A C : Λ → End ℂ M}
    {B : Z → End ℂ M} {ra rc : Λ → ℕ} {rz : Z → ℕ} (hop : ∀ x, op x = keyOp A C B (key x))
    (hr : ∀ x, r x = keyRank ra rc rz (key x)) (hC : ∀ l, C l * C l = 0) {w : List L}
    (hw : w.Pairwise fun x y => key x ≤ key y) : (w.map op).prod = 0 ∨
      ∃ (κ : Λ →₀ ℕ × Fin 2) (ζ : Z →₀ ℕ),
        (w.map op).prod = sprod (pairOp A C) κ * sprod (powOp B) ζ ∧
          pairRank ra rc κ + powRank rz ζ = (w.map r).sum := by
  have e1 : w.map op = (w.map key).map (keyOp A C B) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => hop x
  have e2 : w.map r = (w.map key).map (keyRank ra rc rz) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => hr x
  have hw' : (w.map key).Pairwise (· ≤ ·) := List.pairwise_map.mpr hw
  rw [e1, e2]
  rcases prod_blocks A C B ra rc rz _ hw' with h | ⟨h1, h2⟩
  · exact Or.inl h
  · have s1 : ((w.map key).filterMap toPair).Pairwise (· ≤ ·) :=
      List.Pairwise.filterMap _ (fun x y hxy l hl l' hl' => by
        rcases key_cases x with ⟨m, rfl⟩ | ⟨ν, rfl⟩ | rfl
        · rcases key_cases y with ⟨m', rfl⟩ | ⟨ν, rfl⟩ | rfl
          · have h3 : m = l := Option.some.inj hl
            have h4 : m' = l' := Option.some.inj hl'
            rw [← h3, ← h4]
            exact Sum.Lex.inl_le_inl_iff.mp hxy
          · exact absurd hl' (Option.some_ne_none l').symm
          · exact absurd hl' (Option.some_ne_none l').symm
        · exact absurd hl (Option.some_ne_none l).symm
        · exact absurd hl (Option.some_ne_none l).symm) hw'
    have s2 : ((w.map key).filterMap toSingle).Pairwise (· ≤ ·) :=
      List.Pairwise.filterMap _ (fun x y hxy l hl l' hl' => by
        rcases key_cases x with ⟨m, rfl⟩ | ⟨ν, rfl⟩ | rfl
        · exact absurd hl (Option.some_ne_none l).symm
        · rcases key_cases y with ⟨m', rfl⟩ | ⟨ν', rfl⟩ | rfl
          · exact absurd hl' (Option.some_ne_none l').symm
          · have h3 : ν = l := Option.some.inj hl
            have h4 : ν' = l' := Option.some.inj hl'
            rw [← h3, ← h4]
            exact Sum.Lex.inl_le_inl_iff.mp (Sum.Lex.inr_le_inr_iff.mp hxy)
          · exact absurd hl' (Option.some_ne_none l').symm
        · exact absurd hl (Option.some_ne_none l).symm) hw'
    rcases paired_exists A C ra rc hC _ s1 with h | ⟨κ, e3, -, -, r3⟩
    · left
      rw [h1, h, zero_mul]
    · obtain ⟨ζ, e4, -, r4⟩ := unpaired_exists B rz _ s2
      exact Or.inr ⟨κ, ζ, by rw [h1, e3, e4], by rw [h2, r3, r4]⟩

end Words

/-! ## §2  Two arrangements of the letters -/

section Content

variable {L Λ Z : Type*}

/-- **The content** of a state of the slots: the number of times that it uses every letter. -/
noncomputable def content (a c : Λ → L) (z : Z → L) (p : (Λ →₀ ℕ × Fin 2) × (Z →₀ ℕ)) : L →₀ ℕ :=
  (p.1.mapRange Prod.fst rfl).mapDomain a +
    (p.1.mapRange (fun t : ℕ × Fin 2 => t.2.val) rfl).mapDomain c + p.2.mapDomain z

/-- The degree of a state of the slots, for an assignment of degrees to the letters. -/
def degree (δa δc : Λ → ℕ) (δz : Z → ℕ) (p : (Λ →₀ ℕ × Fin 2) × (Z →₀ ℕ)) : ℕ :=
  ∑ l ∈ p.1.support, ((p.1 l).1 * δa l + (p.1 l).2.val * δc l) +
    ∑ ν ∈ p.2.support, p.2 ν * δz ν

theorem sum_content (a c : Λ → L) (z : Z → L) (δ : L → ℕ) (p : (Λ →₀ ℕ × Fin 2) × (Z →₀ ℕ)) :
    ((content a c z p).sum fun x k => k * δ x) =
      degree (fun l => δ (a l)) (fun l => δ (c l)) (fun ν => δ (z ν)) p := by
  have h : ∀ m : L →₀ ℕ, (m.sum fun x k => k * δ x) = Finsupp.linearCombination ℕ δ m := fun m => by
    rw [Finsupp.linearCombination_apply]
    rfl
  have h1 : ((p.1.mapRange Prod.fst rfl).sum fun l k => k • (δ ∘ a) l) =
      ∑ l ∈ p.1.support, (p.1 l).1 * δ (a l) :=
    Finsupp.sum_mapRange_index fun l => zero_smul _ _
  have h2 : ((p.1.mapRange (fun t : ℕ × Fin 2 => t.2.val) rfl).sum fun l k => k • (δ ∘ c) l) =
      ∑ l ∈ p.1.support, (p.1 l).2.val * δ (c l) :=
    Finsupp.sum_mapRange_index fun l => zero_smul _ _
  have h3 : (p.2.sum fun ν k => k • (δ ∘ z) ν) = ∑ ν ∈ p.2.support, p.2 ν * δ (z ν) := rfl
  rw [h, content, map_add, map_add, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, h1, h2, h3, degree, Finset.sum_add_distrib]

/-- The letters are arranged in slots: different positions carry different letters. -/
structure Arranged (a c : Λ → L) (z : Z → L) : Prop where
  a_inj : Function.Injective a
  c_inj : Function.Injective c
  z_inj : Function.Injective z
  a_ne_c : ∀ l l', a l ≠ c l'
  a_ne_z : ∀ l ν, a l ≠ z ν
  c_ne_z : ∀ l ν, c l ≠ z ν

variable {a c : Λ → L} {z : Z → L} (h : Arranged a c z)

include h

theorem content_a (p : (Λ →₀ ℕ × Fin 2) × (Z →₀ ℕ)) (l : Λ) :
    content a c z p (a l) = (p.1 l).1 := by
  rw [content, Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective h.a_inj,
    Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l', e⟩ => h.a_ne_c l l' e.symm),
    Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨ν, e⟩ => h.a_ne_z l ν e.symm), add_zero, add_zero]
  rfl

theorem content_c (p : (Λ →₀ ℕ × Fin 2) × (Z →₀ ℕ)) (l : Λ) :
    content a c z p (c l) = (p.1 l).2.val := by
  rw [content, Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective h.c_inj,
    Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l', e⟩ => h.a_ne_c l' l e),
    Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨ν, e⟩ => h.c_ne_z l ν e.symm), add_zero, zero_add]
  rfl

theorem content_z (p : (Λ →₀ ℕ × Fin 2) × (Z →₀ ℕ)) (ν : Z) :
    content a c z p (z ν) = p.2 ν := by
  rw [content, Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective h.z_inj,
    Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l', e⟩ => h.a_ne_z l' ν e),
    Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l', e⟩ => h.c_ne_z l' ν e), add_zero, zero_add]

omit h in
theorem content_of_notMem (p : (Λ →₀ ℕ × Fin 2) × (Z →₀ ℕ)) {x : L} (ha : x ∉ Set.range a)
    (hc : x ∉ Set.range c) (hz : x ∉ Set.range z) : content a c z p x = 0 := by
  rw [content, Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ ha,
    Finsupp.mapDomain_of_notMem_range _ _ hc, Finsupp.mapDomain_of_notMem_range _ _ hz, add_zero,
    add_zero]

/-- The content determines the state of the slots. -/
theorem content_injective : Function.Injective (content a c z) := fun p q e => by
  refine Prod.ext (Finsupp.ext fun l => Prod.ext ?_ (Fin.ext ?_)) (Finsupp.ext fun ν => ?_)
  · rw [← content_a h, ← content_a h, e]
  · rw [← content_c h, ← content_c h, e]
  · rw [← content_z h, ← content_z h, e]

/-- Every family of multiplicities, zero for the letters that are not arranged in slots and at most
one for the odd letters, is the content of a state. -/
theorem exists_content (m : L →₀ ℕ) (hc : ∀ l, m (c l) ≤ 1) (h0 : ∀ x, x ∉ Set.range a →
    x ∉ Set.range c → x ∉ Set.range z → m x = 0) : ∃ p, content a c z p = m := by
  let f : ℕ → Fin 2 := fun k => if k = 0 then 0 else 1
  refine ⟨(Finsupp.zipWith Prod.mk rfl (m.comapDomain a h.a_inj.injOn)
    ((m.comapDomain c h.c_inj.injOn).mapRange f rfl), m.comapDomain z h.z_inj.injOn), ?_⟩
  refine Finsupp.ext fun x => ?_
  by_cases ha : x ∈ Set.range a
  · obtain ⟨l, rfl⟩ := ha
    rw [content_a h]
    rfl
  by_cases hc' : x ∈ Set.range c
  · obtain ⟨l, rfl⟩ := hc'
    rw [content_c h]
    change (f (m (c l))).val = m (c l)
    have h1 := hc l
    simp only [f]
    split_ifs with h2
    · rw [h2]
      rfl
    · change 1 = m (c l)
      omega
  by_cases hz : x ∈ Set.range z
  · obtain ⟨ν, rfl⟩ := hz
    rw [content_z h]
    rfl
  · rw [content_of_notMem _ ha hc' hz, h0 x ha hc' hz]

/-- **Two arrangements of the letters**, with the same odd letters: there is an injective map
between the states of the slots that preserves the degrees, for every assignment of degrees to the
letters. -/
theorem exists_relabel {Λ' Z' : Type*} {a' c' : Λ' → L} {z' : Z' → L} (h' : Arranged a' c' z')
    (hc : ∀ l, c l ∉ Set.range a' ∧ c l ∉ Set.range z') (h0 : ∀ x, x ∉ Set.range a →
      x ∉ Set.range c → x ∉ Set.range z → x ∉ Set.range a' ∧ x ∉ Set.range c' ∧ x ∉ Set.range z') :
    ∃ e : (Λ' →₀ ℕ × Fin 2) × (Z' →₀ ℕ) → (Λ →₀ ℕ × Fin 2) × (Z →₀ ℕ), Function.Injective e ∧
      ∀ (δ : L → ℕ) p, degree (fun l => δ (a l)) (fun l => δ (c l)) (fun ν => δ (z ν)) (e p) =
        degree (fun l => δ (a' l)) (fun l => δ (c' l)) (fun ν => δ (z' ν)) p := by
  have key : ∀ p : (Λ' →₀ ℕ × Fin 2) × (Z' →₀ ℕ), ∃ q, content a c z q = content a' c' z' p :=
    fun p => exists_content h _ (fun l => by
      by_cases hl : c l ∈ Set.range c'
      · obtain ⟨l', e⟩ := hl
        rw [← e, content_c h']
        have := (p.1 l').2.isLt
        omega
      · rw [content_of_notMem _ (hc l).1 hl (hc l).2]
        exact Nat.zero_le _) fun x hx1 hx2 hx3 => by
      obtain ⟨h1, h2, h3⟩ := h0 x hx1 hx2 hx3
      exact content_of_notMem _ h1 h2 h3
  choose e he using key
  refine ⟨e, fun p q hpq => content_injective h' ?_, fun δ p => ?_⟩
  · rw [← he, ← he, hpq]
  · rw [← sum_content, ← sum_content, he]

end Content

end VOA.LetterMonomials
