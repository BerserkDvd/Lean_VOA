/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Basic

/-!
# Koszul pairs in ordered slots, and the homotopy of the first slot

Let `Q` be an operator of square zero.  Suppose that a subspace has a basis of vectors

  `G_{λ₁}(t₁) G_{λ₂}(t₂) ⋯ G_{λₘ}(tₘ) s_j`,   `λ₁ < λ₂ < ⋯ < λₘ`,

where the `λᵢ` are *slots* in a linearly ordered set, each `tᵢ ≠ 0` is a state of the slot, the
`G_λ(t)` are operators with `G_λ(0) = 1`, and the `s_j` span a subspace preserved by `Q`.
Suppose also that `Q` acts on each slot by a rule that pairs its nonzero states: the states are
*sources* and *targets*, a source `t` goes to a multiple of its target, a target goes to zero,

  `Q G_λ(t) = c(t) G_λ(q t) ± G_λ(t) Q`  for a source,  `Q G_λ(t) = ± G_λ(t) Q`  for a target.

Then the subspace is the sum of the span of the `s_j` and of a part on which `Q` has no
cohomology: every closed vector is the sum of a closed combination of the `s_j` and of the
image under `Q` of a vector of the subspace (`KoszulSlots.closed_decomp`), and a combination of
the `s_j` that is the image under `Q` of a vector of the subspace is the image of a combination
of the `s_j` (`KoszulSlots.exact_inert`).

## The proof

The homotopy `K` acts on the first slot only: it sends `G_λ(t) y`, with `t` a target and `y` a
vector with later slots, to `c(h t)⁻¹ G_λ(h t) y`, where `h t` is the source of `t`, and it
kills `G_λ(t) y` when `t` is a source.  Then `QK + KQ` is the identity on the vectors with at
least one slot and vanishes on the `s_j`.  Only the sign of the first slot enters.

## The two rules

For slots with states `(k, ε)`, `k` a natural number and `ε ∈ {0, 1}`:

* `Rule.oddToEven`, with `G_λ(k, ε) = u_λᵏ b_λ^ε` (`pairOp`) for operators with `[Q, u_λ] = 0`
  and `Q b_λ + b_λ Q = u_λ`: the source `(k, 1)` goes to `(k + 1, 0)`;
* `Rule.evenToOdd`, with `G_λ(k, 0) = x_λᵏ` and `G_λ(k, 1) = [Q, x_λᵏ⁺¹] / (k + 1)` (`derivOp`),
  for arbitrary operators `x_λ`: the source `(k + 1, 0)` goes to `k + 1` times `(k, 1)`.

## Main declarations

* `KoszulSlots.sprod`, `sprod_zero`, `sprod_single_add` — the product over the slots.
* `KoszulSlots.Rule`, `Rule.oddToEven`, `Rule.evenToOdd` — the rules.
* `KoszulSlots.vec`, `total`, `inert`, `Hyp` — the family, its span, the span of the `s_j`,
  the hypotheses.
* `KoszulSlots.closed_decomp`, `exact_inert` — **the reduction to the span of the `s_j`.**
* `KoszulSlots.pairOp`, `pairOp_QG`, `derivOp`, `derivOp_QG` — the two families of operators.
-/

namespace VOA.KoszulSlots

open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable {Λ : Type*} [LinearOrder Λ] {T : Type*} [AddZeroClass T]

/-! ## §1  Products over the slots -/

/-- The product of the operators of the slots in the support, in increasing order. -/
noncomputable def sprod (G : Λ → T → End ℂ M) (κ : Λ →₀ T) : End ℂ M :=
  ((κ.support.sort (· ≤ ·)).map fun l => G l (κ l)).prod

@[simp] theorem sprod_zero (G : Λ → T → End ℂ M) : sprod G (0 : Λ →₀ T) = 1 := by
  rw [sprod, Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil]

theorem single_add_apply_self {a : Λ} {t : T} {f : Λ →₀ T} (hf : ∀ c ∈ f.support, a < c) :
    (Finsupp.single a t + f) a = t := by
  have ha : a ∉ f.support := fun h => lt_irrefl a (hf a h)
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp ha, add_zero]

theorem single_add_apply_of_mem {a c : Λ} {t : T} {f : Λ →₀ T} (hf : ∀ c ∈ f.support, a < c)
    (hc : c ∈ f.support) : (Finsupp.single a t + f) c = f c := by
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_gt (hf c hc)), zero_add]

/-- A new first slot multiplies the product on the left. -/
theorem sprod_single_add (G : Λ → T → End ℂ M) {a : Λ} {t : T} {f : Λ →₀ T}
    (hf : ∀ c ∈ f.support, a < c) (ht : t ≠ 0) :
    sprod G (Finsupp.single a t + f) = G a t * sprod G f := by
  have ha : a ∉ f.support := fun h => lt_irrefl a (hf a h)
  rw [sprod, Finsupp.support_single_add ha ht,
    Finset.sort_cons (· ≤ ·) (fun b hb => le_of_lt (hf b hb)) ha, List.map_cons, List.prod_cons,
    single_add_apply_self hf, sprod]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  rw [single_add_apply_of_mem hf ((Finset.mem_sort _).mp hc)]

/-- The same when the operator of the zero state is the identity. -/
theorem sprod_single_add' {G : Λ → T → End ℂ M} (hG0 : ∀ l, G l 0 = 1) {a : Λ} (t : T)
    {f : Λ →₀ T} (hf : ∀ c ∈ f.support, a < c) :
    sprod G (Finsupp.single a t + f) = G a t * sprod G f := by
  by_cases ht : t = 0
  · rw [ht, Finsupp.single_zero, zero_add, hG0, one_mul]
  · exact sprod_single_add G hf ht

theorem support_single_add_lt {a b : Λ} {t : T} {f : Λ →₀ T} (hf : ∀ c ∈ f.support, a < c)
    (hba : b < a) : ∀ c ∈ (Finsupp.single a t + f).support, b < c := by
  intro c hc
  by_cases hca : c = a
  · rw [hca]
    exact hba
  · have hc' : c ∈ f.support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hca, zero_add] at hc
      exact Finsupp.mem_support_iff.mpr hc
    exact lt_trans hba (hf c hc')

/-! ## §2  The rules -/

/-- A rule for the action of the differential on one slot: the nonzero states are sources and
targets; `q` takes a source to its target, `h` a target to its source, `c` is the coefficient
and `par` the sign of a state. -/
structure Rule (T : Type*) [Zero T] where
  /-- The sources. -/
  isSrc : T → Prop
  /-- Being a source is decidable. -/
  decSrc : DecidablePred isSrc
  /-- The sign of a state. -/
  par : T → ℂ
  /-- The target of a source. -/
  q : T → T
  /-- The source of a target. -/
  h : T → T
  /-- The coefficient of a source. -/
  c : T → ℂ
  src_ne : ∀ t, isSrc t → t ≠ 0
  q_not_src : ∀ t, isSrc t → ¬ isSrc (q t)
  q_ne : ∀ t, isSrc t → q t ≠ 0
  h_q : ∀ t, isSrc t → h (q t) = t
  h_src : ∀ t, t ≠ 0 → ¬ isSrc t → isSrc (h t)
  q_h : ∀ t, t ≠ 0 → ¬ isSrc t → q (h t) = t
  c_ne : ∀ t, isSrc t → c t ≠ 0
  par_q : ∀ t, isSrc t → par (q t) = -par t

attribute [instance] Rule.decSrc

theorem Rule.par_h {T : Type*} [Zero T] (R : Rule T) {t : T} (ht : t ≠ 0) (hs : ¬ R.isSrc t) :
    R.par (R.h t) = -R.par t := by
  have h := R.par_q (R.h t) (R.h_src t ht hs)
  rw [R.q_h t ht hs] at h
  rw [h, neg_neg]

/-- The sign of a state `(k, ε)`. -/
def slotSign (t : ℕ × Fin 2) : ℂ := if t.2 = 1 then -1 else 1

theorem fin2_eq_zero_of_ne_one {e : Fin 2} (h : e ≠ 1) : e = 0 := by
  fin_cases e
  · rfl
  · exact absurd rfl h

theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

theorem fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

theorem slotSign_even (k : ℕ) : slotSign (k, 0) = 1 := by
  rw [slotSign, ite_eq_right fin2_zero_ne_one]

theorem slotSign_odd (k : ℕ) : slotSign (k, 1) = -1 := by
  rw [slotSign, ite_eq_left rfl]

/-- The rule `(k, 1) ↦ (k + 1, 0)`. -/
def Rule.oddToEven : Rule (ℕ × Fin 2) where
  isSrc t := t.2 = 1
  decSrc := fun t => inferInstanceAs (Decidable (t.2 = 1))
  par := slotSign
  q t := (t.1 + 1, 0)
  h t := (t.1 - 1, 1)
  c _ := 1
  src_ne t ht h0 := by
    rw [h0] at ht
    exact absurd ht (by decide)
  q_not_src _ _ := fin2_zero_ne_one
  q_ne t _ h0 := by
    have h1 := congrArg Prod.fst h0
    simp at h1
  h_q t ht := Prod.ext (by simp) ht.symm
  h_src t _ _ := rfl
  q_h t ht hs := by
    have h2 : t.2 = 0 := fin2_eq_zero_of_ne_one hs
    have h1 : t.1 ≠ 0 := fun h => ht (Prod.ext h h2)
    exact Prod.ext (by simp only; omega) h2.symm
  c_ne _ _ := one_ne_zero
  par_q t ht := by
    obtain ⟨k, e⟩ := t
    have he : e = 1 := ht
    subst he
    rw [slotSign_even, slotSign_odd, neg_neg]

/-- The rule `(k + 1, 0) ↦ (k + 1) (k, 1)`. -/
def Rule.evenToOdd : Rule (ℕ × Fin 2) where
  isSrc t := t.2 = 0 ∧ t.1 ≠ 0
  decSrc := fun t => inferInstanceAs (Decidable (t.2 = 0 ∧ t.1 ≠ 0))
  par := slotSign
  q t := (t.1 - 1, 1)
  h t := (t.1 + 1, 0)
  c t := (t.1 : ℂ)
  src_ne t ht h0 := ht.2 (congrArg Prod.fst h0)
  q_not_src _ _ h1 := fin2_one_ne_zero h1.1
  q_ne t _ h0 := by
    have h1 := congrArg Prod.snd h0
    simp at h1
  h_q t ht := Prod.ext (by simp only; omega) ht.1.symm
  h_src t _ _ := ⟨rfl, by simp⟩
  q_h t ht hs := by
    have h2 : t.2 = 1 := by
      by_contra h
      have h0 : t.2 = 0 := fin2_eq_zero_of_ne_one h
      exact hs ⟨h0, fun h1 => ht (Prod.ext h1 h0)⟩
    exact Prod.ext (by simp) h2.symm
  c_ne t ht := Nat.cast_ne_zero.mpr ht.2
  par_q t ht := by
    obtain ⟨k, e⟩ := t
    have he : e = 0 := ht.1
    subst he
    rw [slotSign_odd, slotSign_even]

/-! ## §3  The reduction -/

section Reduction

variable (R : Rule T) (Q : End ℂ M) (G : Λ → T → End ℂ M) {J : Type*} (s : J → M)

/-- The vectors of the family. -/
noncomputable def vec (p : (Λ →₀ T) × J) : M := sprod G p.1 (s p.2)

/-- The span of the family. -/
noncomputable def total : Submodule ℂ M := Submodule.span ℂ (Set.range (vec G s))

/-- The span of the vectors without slots. -/
def inert : Submodule ℂ M := Submodule.span ℂ (Set.range s)

/-- The span of the vectors whose slots are above a given one. -/
noncomputable def above (a : Λ) : Submodule ℂ M :=
  Submodule.span ℂ {z | ∃ (f : Λ →₀ T) (j : J), (∀ c ∈ f.support, a < c) ∧ z = sprod G f (s j)}

/-- The hypotheses of the reduction. -/
structure Hyp : Prop where
  QQ : Q * Q = 0
  G0 : ∀ l, G l 0 = 1
  QG : ∀ l t y, t ≠ 0 → Q (G l t y) =
    (if R.isSrc t then R.c t • G l (R.q t) y else 0) + R.par t • G l t (Q y)
  QS : ∀ j, Q (s j) ∈ inert s
  li : LinearIndependent ℂ (vec G s)

variable {R Q G s}

theorem vec_mem_total (p : (Λ →₀ T) × J) : vec G s p ∈ total G s :=
  Submodule.subset_span ⟨p, rfl⟩

theorem inert_le_above (a : Λ) : inert s ≤ above G s a := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨0, j, fun c hc => ?_, ?_⟩
  · rw [Finsupp.support_zero] at hc
    exact absurd hc (Finset.notMem_empty c)
  · rw [sprod_zero, Module.End.one_apply]

theorem above_le_total (a : Λ) : above G s a ≤ total G s := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, j, _, rfl⟩
  exact vec_mem_total (f, j)

theorem inert_le_total : inert s ≤ total G s := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  have h := vec_mem_total (G := G) (s := s) (0, j)
  rwa [vec, sprod_zero, Module.End.one_apply] at h

theorem G_mem_total (hG0 : ∀ l, G l 0 = 1) {a : Λ} (t : T) {y : M} (hy : y ∈ above G s a) :
    G a t y ∈ total G s := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, j, hf, rfl⟩ := hz
    have h := vec_mem_total (G := G) (s := s) (Finsupp.single a t + f, j)
    rwa [vec, sprod_single_add' hG0 t hf, Module.End.mul_apply] at h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

theorem G_mem_above (hG0 : ∀ l, G l 0 = 1) {a b : Λ} (hba : b < a) (t : T) {y : M}
    (hy : y ∈ above G s a) : G a t y ∈ above G s b := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, j, hf, rfl⟩ := hz
    refine Submodule.subset_span ⟨Finsupp.single a t + f, j, support_single_add_lt hf hba, ?_⟩
    rw [sprod_single_add' hG0 t hf, Module.End.mul_apply]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

theorem above_mono {a b : Λ} (hba : b ≤ a) : above G s a ≤ above G s b :=
  Submodule.span_mono fun _ ⟨f, j, hf, hz⟩ => ⟨f, j, fun c hc => lt_of_le_of_lt hba (hf c hc), hz⟩

theorem Q_mem_inert (H : Hyp R Q G s) {z : M} (hz : z ∈ inert s) : Q z ∈ inert s := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    exact H.QS j
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- The differential preserves the vectors with slots above a given one. -/
theorem Q_sprod_mem_above (H : Hyp R Q G s) (j : J) (f : Λ →₀ T) :
    ∀ a : Λ, (∀ c ∈ f.support, a < c) → Q (sprod G f (s j)) ∈ above G s a := by
  induction f using Finsupp.induction_on_min with
  | zero =>
    intro a _
    rw [sprod_zero, Module.End.one_apply]
    exact inert_le_above a (H.QS j)
  | single_add b t f hf ht ih =>
    intro a ha
    have hb : b ∈ (Finsupp.single b t + f).support := by
      rw [Finsupp.mem_support_iff, single_add_apply_self hf]
      exact ht
    have hab : a < b := ha b hb
    have hy : sprod G f (s j) ∈ above G s b := Submodule.subset_span ⟨f, j, hf, rfl⟩
    rw [sprod_single_add G hf ht, Module.End.mul_apply, H.QG b t _ ht]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (G_mem_above H.G0 hab t (ih b hf)))
    split_ifs
    · exact Submodule.smul_mem _ _ (G_mem_above H.G0 hab _ hy)
    · exact Submodule.zero_mem _

theorem Q_mem_above (H : Hyp R Q G s) {a : Λ} {y : M} (hy : y ∈ above G s a) :
    Q y ∈ above G s a := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, j, hf, rfl⟩ := hz
    exact Q_sprod_mem_above H j f a hf
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- The differential preserves the span of the family. -/
theorem Q_mem_total (H : Hyp R Q G s) {z : M} (hz : z ∈ total G s) : Q z ∈ total G s := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨f, j⟩, rfl⟩ := hz
    rw [vec]
    induction f using Finsupp.induction_on_min with
    | zero =>
      rw [sprod_zero, Module.End.one_apply]
      exact inert_le_total (H.QS j)
    | single_add b t f hf ht _ =>
      have hy : sprod G f (s j) ∈ above G s b := Submodule.subset_span ⟨f, j, hf, rfl⟩
      rw [sprod_single_add G hf ht, Module.End.mul_apply, H.QG b t _ ht]
      refine Submodule.add_mem _ ?_
        (Submodule.smul_mem _ _ (G_mem_total H.G0 t (Q_mem_above H hy)))
      split_ifs
      · exact Submodule.smul_mem _ _ (G_mem_total H.G0 _ hy)
      · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

variable (R G s)

/-- The image of a vector of the family under the homotopy. -/
noncomputable def Kvec (p : (Λ →₀ T) × J) : M :=
  if h : p.1.support.Nonempty then
    if R.isSrc (p.1 (p.1.support.min' h)) then 0
    else (R.c (R.h (p.1 (p.1.support.min' h))))⁻¹ •
      sprod G (Finsupp.single (p.1.support.min' h) (R.h (p.1 (p.1.support.min' h))) +
        p.1.erase (p.1.support.min' h)) (s p.2)
  else 0

variable {R G s}

theorem support_single_add_min' {a : Λ} {t : T} {f : Λ →₀ T} (hf : ∀ c ∈ f.support, a < c)
    (ht : t ≠ 0) (h : (Finsupp.single a t + f).support.Nonempty) :
    (Finsupp.single a t + f).support.min' h = a := by
  have ha : a ∈ (Finsupp.single a t + f).support := by
    rw [Finsupp.mem_support_iff, single_add_apply_self hf]
    exact ht
  refine le_antisymm (Finset.min'_le _ a ha) (Finset.le_min' _ _ a fun c hc => ?_)
  by_cases hca : c = a
  · rw [hca]
  · have hc' : c ∈ f.support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hca, zero_add] at hc
      exact Finsupp.mem_support_iff.mpr hc
    exact le_of_lt (hf c hc')

theorem erase_single_add {a : Λ} {t : T} {f : Λ →₀ T} (hf : ∀ c ∈ f.support, a < c) :
    (Finsupp.single a t + f).erase a = f := by
  have ha : a ∉ f.support := fun h => lt_irrefl a (hf a h)
  ext c
  by_cases hca : c = a
  · rw [hca, Finsupp.erase_same, Finsupp.notMem_support_iff.mp ha]
  · rw [Finsupp.erase_ne hca, Finsupp.add_apply, Finsupp.single_eq_of_ne hca, zero_add]

theorem Kvec_single_add (hG0 : ∀ l, G l 0 = 1) {a : Λ} {t : T} {f : Λ →₀ T}
    (hf : ∀ c ∈ f.support, a < c) (ht : t ≠ 0) (j : J) :
    Kvec R G s (Finsupp.single a t + f, j) =
      if R.isSrc t then 0 else (R.c (R.h t))⁻¹ • G a (R.h t) (sprod G f (s j)) := by
  have hne : (Finsupp.single a t + f).support.Nonempty :=
    ⟨a, by rw [Finsupp.mem_support_iff, single_add_apply_self hf]; exact ht⟩
  rw [Kvec, dite_eq_left hne]
  simp only [support_single_add_min' hf ht hne, single_add_apply_self hf, erase_single_add hf]
  rw [sprod_single_add' hG0 _ hf, Module.End.mul_apply]

theorem Kvec_zero (j : J) : Kvec R G s (0, j) = 0 := by
  rw [Kvec, dite_eq_right (by simp)]

theorem Kvec_mem_total (p : (Λ →₀ T) × J) : Kvec R G s p ∈ total G s := by
  rw [Kvec]
  split_ifs
  · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (vec_mem_total (_, p.2))
  · exact Submodule.zero_mem _

/-- **The homotopy exists**: an operator that acts on the vectors of the family through their
first slot. -/
theorem exists_homotopy (H : Hyp R Q G s) :
    ∃ K : End ℂ M, ∀ p, K (vec G s p) = Kvec R G s p := by
  obtain ⟨K, hK⟩ := LinearMap.exists_extend
    ((Module.Basis.span H.li).constr ℂ fun p => Kvec R G s p)
  refine ⟨K, fun p => ?_⟩
  have h1 := congrArg (fun F => F (Module.Basis.span H.li p)) hK
  simp only [LinearMap.comp_apply, Module.Basis.constr_basis] at h1
  rw [← h1, Module.Basis.span_apply]
  rfl

section WithHomotopy

variable {K : End ℂ M}

theorem K_mem_total (hK : ∀ p, K (vec G s p) = Kvec R G s p) {z : M} (hz : z ∈ total G s) :
    K z ∈ total G s := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    rw [hK]
    exact Kvec_mem_total p
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

theorem K_inert (hK : ∀ p, K (vec G s p) = Kvec R G s p) {z : M} (hz : z ∈ inert s) :
    K z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    have h := hK (0, j)
    rwa [vec, sprod_zero, Module.End.one_apply, Kvec_zero] at h
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- The homotopy on a vector whose first slot is given. -/
theorem K_G (H : Hyp R Q G s) (hK : ∀ p, K (vec G s p) = Kvec R G s p) {a : Λ} {t : T}
    (ht : t ≠ 0) {y : M} (hy : y ∈ above G s a) :
    K (G a t y) = if R.isSrc t then 0 else (R.c (R.h t))⁻¹ • G a (R.h t) y := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, j, hf, rfl⟩ := hz
    have h := hK (Finsupp.single a t + f, j)
    rwa [vec, sprod_single_add G hf ht, Module.End.mul_apply, Kvec_single_add H.G0 hf ht] at h
  | zero =>
    simp only [map_zero, smul_zero, ite_self]
  | add y z _ _ hy hz =>
    rw [map_add, map_add, hy, hz]
    split_ifs
    · rw [add_zero]
    · rw [map_add, smul_add]
  | smul c y _ hy =>
    rw [map_smul, map_smul, hy]
    split_ifs
    · rw [smul_zero]
    · rw [map_smul, smul_comm]

/-- **The anticommutator of the differential and the homotopy is the identity on the vectors
with at least one slot.** -/
theorem QK_add_KQ_vec (H : Hyp R Q G s) (hK : ∀ p, K (vec G s p) = Kvec R G s p)
    (f : Λ →₀ T) (j : J) (hf0 : f ≠ 0) :
    Q (K (vec G s (f, j))) + K (Q (vec G s (f, j))) = vec G s (f, j) := by
  induction f using Finsupp.induction_on_min with
  | zero => exact absurd rfl hf0
  | single_add a t f hf ht _ =>
    have hy : sprod G f (s j) ∈ above G s a := Submodule.subset_span ⟨f, j, hf, rfl⟩
    have hQy : Q (sprod G f (s j)) ∈ above G s a := Q_mem_above H hy
    rw [vec, sprod_single_add G hf ht, Module.End.mul_apply]
    generalize sprod G f (s j) = y at hy hQy
    rw [H.QG a t y ht, K_G H hK ht hy]
    by_cases hs : R.isSrc t
    · have hq : ¬ R.isSrc (R.q t) := R.q_not_src t hs
      rw [ite_eq_left hs, ite_eq_left hs, map_zero, zero_add, map_add, map_smul, map_smul,
        K_G H hK (R.q_ne t hs) hy, K_G H hK ht hQy, ite_eq_right hq, ite_eq_left hs, smul_zero,
        add_zero, R.h_q t hs, smul_smul, mul_inv_cancel₀ (R.c_ne t hs), one_smul]
    · have hsrc : R.isSrc (R.h t) := R.h_src t ht hs
      have hne : R.h t ≠ 0 := R.src_ne _ hsrc
      rw [ite_eq_right hs, ite_eq_right hs, zero_add, map_smul, map_smul, H.QG a _ y hne,
        K_G H hK ht hQy, ite_eq_left hsrc, ite_eq_right hs, R.q_h t ht hs, R.par_h ht hs,
        smul_add, smul_smul, inv_mul_cancel₀ (R.c_ne _ hsrc), one_smul]
      module

theorem QK_add_KQ_inert (H : Hyp R Q G s) (hK : ∀ p, K (vec G s p) = Kvec R G s p) {z : M}
    (hz : z ∈ inert s) : Q (K z) + K (Q z) = 0 := by
  rw [K_inert hK hz, K_inert hK (Q_mem_inert H hz), map_zero, add_zero]

/-- A vector of the span is its image under `QK + KQ`, up to a vector without slots. -/
theorem exists_inert_part (H : Hyp R Q G s) (hK : ∀ p, K (vec G s p) = Kvec R G s p) {z : M}
    (hz : z ∈ total G s) : ∃ z₀ ∈ inert s, Q (K z) + K (Q z) = z - z₀ := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨f, j⟩, rfl⟩ := hz
    by_cases hf0 : f = 0
    · refine ⟨vec G s (f, j), ?_, ?_⟩
      · rw [hf0, vec, sprod_zero, Module.End.one_apply]
        exact Submodule.subset_span ⟨j, rfl⟩
      · rw [sub_self]
        refine QK_add_KQ_inert H hK ?_
        rw [hf0, vec, sprod_zero, Module.End.one_apply]
        exact Submodule.subset_span ⟨j, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, by rw [QK_add_KQ_vec H hK f j hf0, sub_zero]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨y₀, hy₀, ey⟩ := hy
    obtain ⟨z₀, hz₀, ez⟩ := hz
    refine ⟨y₀ + z₀, Submodule.add_mem _ hy₀ hz₀, ?_⟩
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, ey, ez]
    abel
  | smul c y _ hy =>
    obtain ⟨y₀, hy₀, ey⟩ := hy
    refine ⟨c • y₀, Submodule.smul_mem _ _ hy₀, ?_⟩
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, ey, smul_sub]

end WithHomotopy

/-- **Every closed vector of the span is a closed vector without slots plus the image of a
vector of the span.** -/
theorem closed_decomp (H : Hyp R Q G s) {z : M} (hz : z ∈ total G s) (hQz : Q z = 0) :
    ∃ w ∈ inert s, Q w = 0 ∧ ∃ y ∈ total G s, z - w = Q y := by
  obtain ⟨K, hK⟩ := exists_homotopy H
  obtain ⟨z₀, hz₀, e⟩ := exists_inert_part H hK hz
  rw [hQz, map_zero, add_zero] at e
  have e' : z - z₀ = Q (K z) := e.symm
  refine ⟨z₀, hz₀, ?_, K z, K_mem_total hK hz, e'⟩
  have h1 : Q (z - z₀) = 0 := by
    rw [e', ← Module.End.mul_apply, H.QQ, LinearMap.zero_apply]
  rwa [map_sub, hQz, zero_sub, neg_eq_zero] at h1

/-- **A vector without slots that is the image of a vector of the span is the image of a
vector without slots.** -/
theorem exact_inert (H : Hyp R Q G s) {w : M} (hw : w ∈ inert s) {y : M} (hy : y ∈ total G s)
    (h : w = Q y) : ∃ t ∈ inert s, w = Q t := by
  obtain ⟨K, hK⟩ := exists_homotopy H
  obtain ⟨y₀, hy₀, e⟩ := exists_inert_part H hK hy
  refine ⟨y₀, hy₀, ?_⟩
  have h1 : Q (Q (K y) + K (Q y)) = Q (K (Q y)) := by
    rw [map_add, ← Module.End.mul_apply, H.QQ, LinearMap.zero_apply, zero_add]
  have h2 : Q (K w) + K (Q w) = 0 := QK_add_KQ_inert H hK hw
  have h3 : Q w = 0 := by
    rw [h, ← Module.End.mul_apply, H.QQ, LinearMap.zero_apply]
  rw [h3, map_zero, add_zero, h] at h2
  rw [e, map_sub, h2] at h1
  rw [h]
  exact sub_eq_zero.mp h1

end Reduction

/-! ## §4  The two families of operators -/

section Operators

variable (Q : End ℂ M)

/-- The operators `u_λᵏ b_λ^ε`. -/
def pairOp (u b : Λ → End ℂ M) (l : Λ) (t : ℕ × Fin 2) : End ℂ M := u l ^ t.1 * b l ^ t.2.val

omit [LinearOrder Λ] in
theorem pairOp_zero (u b : Λ → End ℂ M) (l : Λ) : pairOp u b l 0 = 1 := by
  simp [pairOp]

omit [LinearOrder Λ] in
/-- The rule `Rule.oddToEven` holds for the operators `u_λᵏ b_λ^ε` when the differential
commutes with `u_λ` and its anticommutator with `b_λ` is `u_λ`. -/
theorem pairOp_QG {u b : Λ → End ℂ M} (hu : ∀ l y, Q (u l y) = u l (Q y))
    (hb : ∀ l y, Q (b l y) = u l y - b l (Q y)) (l : Λ) (t : ℕ × Fin 2) (y : M) :
    Q (pairOp u b l t y) =
      (if Rule.oddToEven.isSrc t then Rule.oddToEven.c t • pairOp u b l (Rule.oddToEven.q t) y
        else 0) + Rule.oddToEven.par t • pairOp u b l t (Q y) := by
  have hpow : ∀ (k : ℕ) (z : M), Q ((u l ^ k) z) = (u l ^ k) (Q z) := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [pow_succ, Module.End.mul_apply, ih, hu, Module.End.mul_apply]
  obtain ⟨k, e⟩ := t
  by_cases he : e = 1
  · subst he
    have h1 : Rule.oddToEven.isSrc ((k, 1) : ℕ × Fin 2) := rfl
    rw [ite_eq_left h1]
    change Q ((u l ^ k * b l ^ 1) y) = (1 : ℂ) • (u l ^ (k + 1) * b l ^ 0) y +
      slotSign (k, 1) • (u l ^ k * b l ^ 1) (Q y)
    rw [slotSign_odd, pow_one, pow_zero, mul_one, Module.End.mul_apply, hpow, hb,
      Module.End.mul_apply, pow_succ, Module.End.mul_apply, map_sub]
    module
  · have he0 : e = 0 := fin2_eq_zero_of_ne_one he
    subst he0
    have h1 : ¬ Rule.oddToEven.isSrc ((k, 0) : ℕ × Fin 2) := fin2_zero_ne_one
    rw [ite_eq_right h1]
    change Q ((u l ^ k * b l ^ 0) y) = 0 + slotSign (k, 0) • (u l ^ k * b l ^ 0) (Q y)
    rw [slotSign_even, pow_zero, mul_one, hpow, zero_add, one_smul]

/-- The operators `x_λᵏ` and `[Q, x_λᵏ⁺¹] / (k + 1)`. -/
noncomputable def derivOp (x : Λ → End ℂ M) (l : Λ) (t : ℕ × Fin 2) : End ℂ M :=
  if t.2 = 0 then x l ^ t.1
  else ((t.1 : ℂ) + 1)⁻¹ • (Q * x l ^ (t.1 + 1) - x l ^ (t.1 + 1) * Q)

omit [LinearOrder Λ] in
theorem derivOp_zero (x : Λ → End ℂ M) (l : Λ) : derivOp Q x l 0 = 1 := by
  simp [derivOp]

omit [LinearOrder Λ] in
theorem derivOp_even (x : Λ → End ℂ M) (l : Λ) (k : ℕ) : derivOp Q x l (k, 0) = x l ^ k := by
  rw [derivOp, ite_eq_left rfl]

omit [LinearOrder Λ] in
theorem derivOp_odd (x : Λ → End ℂ M) (l : Λ) (k : ℕ) :
    derivOp Q x l (k, 1) = ((k : ℂ) + 1)⁻¹ • (Q * x l ^ (k + 1) - x l ^ (k + 1) * Q) := by
  rw [derivOp, ite_eq_right fin2_one_ne_zero]

omit [LinearOrder Λ] in
/-- The rule `Rule.evenToOdd` holds for the operators `x_λᵏ` and `[Q, x_λᵏ⁺¹] / (k + 1)`, for
any operators `x_λ`. -/
theorem derivOp_QG (hQQ : Q * Q = 0) (x : Λ → End ℂ M) (l : Λ) (t : ℕ × Fin 2) (y : M)
    (ht : t ≠ 0) :
    Q (derivOp Q x l t y) =
      (if Rule.evenToOdd.isSrc t then Rule.evenToOdd.c t • derivOp Q x l (Rule.evenToOdd.q t) y
        else 0) + Rule.evenToOdd.par t • derivOp Q x l t (Q y) := by
  have hQ : ∀ z : M, Q (Q z) = 0 := fun z => by
    rw [← Module.End.mul_apply, hQQ, LinearMap.zero_apply]
  obtain ⟨k, e⟩ := t
  by_cases he : e = 1
  · subst he
    have h1 : ¬ Rule.evenToOdd.isSrc ((k, 1) : ℕ × Fin 2) := fun h => fin2_one_ne_zero h.1
    rw [ite_eq_right h1, zero_add]
    change Q (derivOp Q x l (k, 1) y) = slotSign (k, 1) • derivOp Q x l (k, 1) (Q y)
    rw [slotSign_odd, derivOp_odd]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, map_smul, map_sub,
      hQ, map_zero, sub_zero, zero_sub, smul_neg, neg_smul, one_smul]
  · have he0 : e = 0 := fin2_eq_zero_of_ne_one he
    subst he0
    have hk : k ≠ 0 := fun h => ht (Prod.ext h rfl)
    have h1 : Rule.evenToOdd.isSrc ((k, 0) : ℕ × Fin 2) := ⟨rfl, hk⟩
    rw [ite_eq_left h1]
    change Q (derivOp Q x l (k, 0) y) = (k : ℂ) • derivOp Q x l (k - 1, 1) y +
      slotSign (k, 0) • derivOp Q x l (k, 0) (Q y)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
    have hc : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [slotSign_even, derivOp_even, Nat.add_sub_cancel, derivOp_odd]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, one_smul]
    rw [smul_smul, show ((m + 1 : ℕ) : ℂ) * ((m : ℂ) + 1)⁻¹ = 1 from by
      rw [Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by rwa [Nat.cast_add, Nat.cast_one] at hc)],
      one_smul, sub_add_cancel]

end Operators

end VOA.KoszulSlots
