/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.GradedFamilies
import VOA.Core.LetterMonomials
import VOA.Examples.DSSlnEnergy
import VOA.Examples.DSSlnShiftedLetters

/-!
# Monomials in the hatted currents, arranged for a shifted character

Consider the span of the monomials in the hatted currents of the lower triangular matrices and the
ghosts `c` (`Data.hatSpan`) in the complex of `𝔰𝔩_N`, and the part `P = ∑_r c^{r,r+1}₍f_r₎` of the
differential of the character shifted by the modes `f_r`.  Up to lower rank
(`Examples.DSSlnShiftedLetters`) it takes

  `Ĵ_{j−1,i}₍₋ₙ₋f₋₁₎`,  `f = f_{j−1}`,  to  `c^{ij}₍₋ₙ₋₁₎`,

and the other letters, that is `Ĵ_{j−1,i}₍₋ₙ₋₁₎` with `n < f_{j−1}` and the currents `Ĵ_{N−1,s}`,
`s ≤ N − 2`, of the last row, to zero.  Here the monomials are arranged accordingly: the letters
that are paired by `P` share a slot (`DSSln.xLetter`, `DSSln.cLetter`), and the others, which are
labelled by `DSSln.KerSlot f`, have a slot of their own (`DSSln.kerLetter`).

The monomials are a basis of the span (`Data.mem_span_shState`, `Data.shState_li`): they span,
because ordered words do, and they are independent by counting, since every degree contains as many
of them as of the monomials of `Examples.DSSlnKoszul`.  It follows that the monomials with the
operators `[P, xᵏ⁺¹] / (k + 1)` in place of `xᵏ c` have the structure of `Core.KoszulSlotsFiltered`
for the operator `P` (`Examples.DSSlnShiftedKernel`).

## Main declarations

* `DSSln.KerSlot`, `DSSln.xLetter`, `DSSln.cLetter`, `DSSln.kerLetter`, `DSSln.shiftKey`.
* `DSSln.Data.kerState`, `DSSln.Data.shState`, `DSSln.shRank`.
* `DSSln.Data.F₃_le`, `Data.mem_F₃`, `Data.mem_span_shState`, **`Data.shState_li`**.
* `DSSln.Data.eigen_shState`.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)

noncomputable section

variable {N : ℕ}

/-! ## §1  The arrangement of the letters -/

/-- **The letters that are not paired by the shifted character**: the modes `−n − 1`, `n < f_r`, of
the currents `Ĵ_rs`, `s ≤ r < N − 1`, and all the creation modes of the currents `Ĵ_{N−1,s}`,
`s ≤ N − 2`, of the last row. -/
abbrev KerSlot (f : Fin N → ℕ) : Type :=
  {l : Slot N // (ofLex l).2 < f (ofLex l).1.row} ⊕ₗ Slot3 N

variable (f : Fin N → ℕ)

/-- The even letter of a slot: the mode of the current that goes to the ghost of the slot. -/
def xLetter (l : Slot N) : Sp N × ℕ := (Sp.x (ofLex l).1, (ofLex l).2 + f (ofLex l).1.row)

/-- The odd letter of a slot: the creation mode of the ghost. -/
def cLetter (l : Slot N) : Sp N × ℕ := (Sp.c (ofLex l).1, (ofLex l).2)

/-- The letters that are not paired. -/
def kerLetter (z : KerSlot f) : Sp N × ℕ :=
  match ofLex z with
  | Sum.inl l => (Sp.x (ofLex l.1).1, (ofLex l.1).2)
  | Sum.inr ν => (Sp.p (ofLex ν).1, (ofLex ν).2)

theorem arranged : LetterMonomials.Arranged (xLetter f) cLetter (kerLetter f) where
  a_inj l l' h := by
    simp only [xLetter, Prod.mk.injEq, Sp.x.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact ofLex.injective (Prod.ext h1 (by omega))
  c_inj l l' h := by
    simp only [cLetter, Prod.mk.injEq, Sp.c.injEq] at h
    exact ofLex.injective (Prod.ext h.1 h.2)
  z_inj z z' h := by
    refine ofLex.injective ?_
    simp only [kerLetter] at h
    rcases e : ofLex z with l | ν <;> rcases e' : ofLex z' with l' | ν' <;>
      simp only [e, e', Prod.mk.injEq, Sp.x.injEq, Sp.p.injEq, reduceCtorEq, false_and] at h
    · exact congrArg Sum.inl (Subtype.ext (ofLex.injective (Prod.ext h.1 h.2)))
    · exact congrArg Sum.inr (ofLex.injective (Prod.ext h.1 h.2))
  a_ne_c l l' h := by simp [xLetter, cLetter] at h
  a_ne_z l z h := by
    simp only [xLetter, kerLetter] at h
    rcases e : ofLex z with l' | ν <;>
      simp only [e, Prod.mk.injEq, Sp.x.injEq, reduceCtorEq, false_and] at h
    have h1 := l'.2
    rw [← h.1] at h1
    omega
  c_ne_z l z h := by
    simp only [cLetter, kerLetter] at h
    rcases e : ofLex z with l' | ν <;>
      simp only [e, Prod.mk.injEq, reduceCtorEq, false_and] at h

/-- The arrangement of the letters in `Examples.DSSlnLetters`. -/
theorem arranged₂ : LetterMonomials.Arranged
    (fun l : Slot N => ((Sp.x (ofLex l).1, (ofLex l).2) : Sp N × ℕ)) cLetter
    (fun ν : Slot3 N => (Sp.p (ofLex ν).1, (ofLex ν).2)) where
  a_inj l l' h := by
    simp only [Prod.mk.injEq, Sp.x.injEq] at h
    exact ofLex.injective (Prod.ext h.1 h.2)
  c_inj := (arranged fun _ => 0).c_inj
  z_inj ν ν' h := by
    simp only [Prod.mk.injEq, Sp.p.injEq] at h
    exact ofLex.injective (Prod.ext h.1 h.2)
  a_ne_c l l' h := by simp [cLetter] at h
  a_ne_z l ν h := by simp at h
  c_ne_z l ν h := by simp [cLetter] at h

/-- The order of the letters: the paired letters by their slots, then the others. -/
def shiftKey : Sp N × ℕ → LetterMonomials.Key (Slot N) (KerSlot f)
  | (Sp.x γ, n) => if h : n < f γ.row then
      toLex (Sum.inr (toLex (Sum.inl (toLex (Sum.inl ⟨toLex (γ, n), h⟩)))))
    else toLex (Sum.inl (toLex (toLex (γ, n - f γ.row), 0)))
  | (Sp.c γ, n) => toLex (Sum.inl (toLex (toLex (γ, n), 1)))
  | (Sp.p d, n) => toLex (Sum.inr (toLex (Sum.inl (toLex (Sum.inr (toLex (d, n)))))))
  | (Sp.e _, _) => toLex (Sum.inr (toLex (Sum.inr ())))
  | (Sp.b _, _) => toLex (Sum.inr (toLex (Sum.inr ())))

/-- The rank of a monomial. -/
def shRank (p : (Slot N →₀ ℕ × Fin 2) × (KerSlot f →₀ ℕ)) : ℕ :=
  pairRank (fun l => rank₃ (xLetter f l).1) (fun l => rank₃ (cLetter l).1) p.1 +
    powRank (fun z => rank₃ (kerLetter f z).1) p.2

/-- A total degree for which the letters are positive: the conformal weight plus the depth. -/
def totDeg : Sp N × ℕ → ℕ
  | (Sp.x γ, n) => n + γ.ht
  | (Sp.c γ, n) => n + γ.ht
  | (Sp.p d, n) => n + d.val + 2
  | (_, n) => n + 1

theorem totDeg_pos (x : Sp N × ℕ) : x.2 + 1 ≤ totDeg x := by
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ => exact le_rfl
  | b γ => exact le_rfl
  | x γ => exact Nat.add_le_add_left γ.ht_pos n
  | c γ => exact Nat.add_le_add_left γ.ht_pos n
  | p d => simp only [totDeg]; omega

instance : Finite (Sp N) :=
  Finite.of_injective (β := LRoot N ⊕ LRoot N ⊕ LRoot N ⊕ LRoot N ⊕ Fin (N - 1))
    (fun
      | Sp.e γ => Sum.inl γ
      | Sp.b γ => Sum.inr (Sum.inl γ)
      | Sp.x γ => Sum.inr (Sum.inr (Sum.inl γ))
      | Sp.c γ => Sum.inr (Sum.inr (Sum.inr (Sum.inl γ)))
      | Sp.p d => Sum.inr (Sum.inr (Sum.inr (Sum.inr d))))
    fun s t h => by cases s <;> cases t <;> simp_all

theorem finite_totDeg (h : ℕ) : {x : Sp N × ℕ | totDeg x ≤ h}.Finite := by
  refine Set.Finite.subset (Set.Finite.prod (Set.finite_univ (α := Sp N)) (Set.finite_Iio h)) ?_
  intro x hx
  have h1 := totDeg_pos x
  have h2 : totDeg x ≤ h := hx
  exact ⟨Set.mem_univ _, by
    rw [Set.mem_Iio]
    omega⟩

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-! ## §2  The monomials -/

/-- The operators of the paired even letters. -/
def opX (l : Slot N) : End ℂ M := op W D.gen₃ (xLetter f l)

/-- The operators of the paired odd letters. -/
def opC (l : Slot N) : End ℂ M := op W D.gen₃ (cLetter l)

/-- The operators of the letters that are not paired. -/
def opK (z : KerSlot f) : End ℂ M := op W D.gen₃ (kerLetter f z)

/-- The monomials in the letters that are not paired. -/
def kerState (ζ : KerSlot f →₀ ℕ) : M := sprod (powOp (D.opK f)) ζ W.vacuum

/-- **The monomials**, arranged for the shifted character. -/
def shState (p : (Slot N →₀ ℕ × Fin 2) × (KerSlot f →₀ ℕ)) : M :=
  vec (pairOp (D.opX f) D.opC) (D.kerState f) p

theorem opC_sq (l : Slot N) : D.opC l * D.opC l = 0 := by
  refine LinearMap.ext fun y => ?_
  exact eq_zero_of_eq_neg (D.anti_c_c (ofLex l).1.i (ofLex l).1.j (ofLex l).1.i (ofLex l).1.j
    (-((ofLex l).2 : ℤ) - 1) (-((ofLex l).2 : ℤ) - 1) y)

theorem op_e₃ (γ : LRoot N) (n : ℕ) : op W D.gen₃ (Sp.e γ, n) = 0 := by
  change mode (W.Y 0) _ = 0
  rw [map_zero, mode_zero]

theorem op_b₃ (γ : LRoot N) (n : ℕ) : op W D.gen₃ (Sp.b γ, n) = 0 := by
  change mode (W.Y 0) _ = 0
  rw [map_zero, mode_zero]

theorem op_eq_keyOp (x : Sp N × ℕ) : op W D.gen₃ x =
    LetterMonomials.keyOp (D.opX f) D.opC (D.opK f) (shiftKey f x) := by
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ => exact D.op_e₃ γ n
  | b γ => exact D.op_b₃ γ n
  | x γ =>
    rw [shiftKey]
    split_ifs with h
    · rfl
    · change _ = op W D.gen₃ (Sp.x γ, n - f γ.row + f γ.row)
      rw [Nat.sub_add_cancel (not_lt.mp h)]
  | c γ => rfl
  | p d => rfl

theorem rank_eq_keyRank (x : Sp N × ℕ) : rank₃ x.1 = LetterMonomials.keyRank
    (fun l => rank₃ (xLetter f l).1) (fun l => rank₃ (cLetter l).1)
    (fun z => rank₃ (kerLetter f z).1) (shiftKey f x) := by
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ => simp [rank₃, rank₂, col, shiftKey, LetterMonomials.keyRank]
  | b γ => simp [rank₃, rank₂, col, shiftKey, LetterMonomials.keyRank]
  | x γ =>
    rw [shiftKey]
    split_ifs with h
    · rfl
    · rfl
  | c γ => rfl
  | p d => rfl

section Trace

variable (htr : ∑ t, D.J t t = 0)

include htr

/-- **The monomials of rank at most `ρ` span the vectors of rank at most `ρ`.** -/
theorem F₃_le (ρ : ℕ) : F W D.gen₃ rank₃ ρ ≤
    Submodule.span ℂ (D.shState f '' {p | shRank f p ≤ ρ}) := by
  refine (F_le_sorted (D.gens₃ htr) (D.strict₃ htr) (shiftKey f) ρ).trans
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, hs, hw, rfl⟩
  rcases LetterMonomials.sorted_prod (op := op W D.gen₃) (r := fun x => rank₃ x.1)
    (D.op_eq_keyOp f) (rank_eq_keyRank f) D.opC_sq hs with h | ⟨κ, ζ, h1, h2⟩
  · rw [st_eq_prod, h, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · refine Submodule.subset_span ⟨(κ, ζ), ?_, ?_⟩
    · change pairRank _ _ κ + powRank _ ζ ≤ ρ
      rw [h2]
      exact hw
    · rw [st_eq_prod, h1]
      rfl

theorem Flt₃_le (ρ : ℕ) : Flt W D.gen₃ rank₃ ρ ≤
    Submodule.span ℂ (D.shState f '' {p | shRank f p < ρ}) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.span_mono ?_ (D.F₃_le f htr (rk rank₃ w) (st_mem_F le_rfl))
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, lt_of_le_of_lt hp hw, rfl⟩

/-- The span of the hatted monomials is the union of the filtration. -/
theorem mem_F₃ {v : M} (hv : v ∈ D.hatSpan) : ∃ ρ, v ∈ F W D.gen₃ rank₃ ρ := by
  have hg : ∀ u : Sp N, ∃ σ, D.gen₂ u ∈ F W D.gen₃ rank₃ σ := fun u => by
    refine ⟨N * (rank₂ u + 1), ?_⟩
    have h1 : D.gen₂ u ∈ D.Lin₃ (rank₂ u) := by
      refine D.Lin₂_le_Lin₃ htr _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨u, ?_, rfl⟩))
      exact le_refl (rank₂ u)
    refine (Submodule.span_le (p := F W D.gen₃ rank₃ (N * (rank₂ u + 1)))).mpr ?_ h1
    rintro z (rfl | ⟨u', hu, rfl⟩)
    · exact vacuum_mem_F _
    · exact F_mono (le_of_lt (rank₃_lt (Nat.lt_succ_of_le hu))) (gen_mem_F u')
  refine Submodule.span_induction (p := fun v _ => ∃ ρ, v ∈ F W D.gen₃ rank₃ ρ) ?_ ?_ ?_ ?_
    (D.hatSpan_le_span_st hv)
  · rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact ⟨0, vacuum_mem_F 0⟩
    | cons x w ih =>
      obtain ⟨ρ, hρ⟩ := ih
      obtain ⟨σ, hσ⟩ := hg x.1
      exact ⟨ρ + σ, mode_mem_Sh (D.gens₃ htr) hσ _ ρ _ hρ⟩
  · exact ⟨0, Submodule.zero_mem _⟩
  · rintro x y _ _ ⟨ρ, hx⟩ ⟨ρ', hy⟩
    exact ⟨max ρ ρ', Submodule.add_mem _ (F_mono (le_max_left _ _) hx)
      (F_mono (le_max_right _ _) hy)⟩
  · rintro c x _ ⟨ρ, hx⟩
    exact ⟨ρ, Submodule.smul_mem _ _ hx⟩

theorem mem_span_shState {v : M} (hv : v ∈ D.hatSpan) :
    v ∈ Submodule.span ℂ (Set.range (D.shState f)) := by
  obtain ⟨ρ, h⟩ := D.mem_F₃ htr hv
  exact Submodule.span_mono (Set.image_subset_range _ _) (D.F₃_le f htr ρ h)

end Trace

/-- The creation modes of the generators preserve the span of the hatted monomials. -/
theorem op₃_mem_hatSpan (hF : D.Free) (x : Sp N × ℕ) {v : M} (hv : v ∈ D.hatSpan) :
    op W D.gen₃ x v ∈ D.hatSpan := by
  obtain ⟨ρ, hρ⟩ := hatSpan_eq_iSup hv
  have h1 : D.gen₃ x.1 ∈ F W D.gen₂ rank₂ (rank₂ x.1) := by
    refine Submodule.span_le.mpr ?_ (D.gen₃_mem_span hF.trace x.1)
    rintro _ ⟨u, hu, rfl⟩
    exact F_mono (le_of_eq hu) (gen_mem_F u)
  exact F₂_le_hatSpan hF _ (mode_mem_Sh (D.gens₂ hF.trace) h1 _ ρ _ hρ)

theorem F₃_le_hatSpan (hF : D.Free) (ρ : ℕ) : F W D.gen₃ rank₃ ρ ≤ D.hatSpan := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, -, rfl⟩
  induction w with
  | nil => exact D.vacuum_mem_hatSpan
  | cons x w ih => exact D.op₃_mem_hatSpan hF x ih

theorem shState_mem (hF : D.Free) (p : (Slot N →₀ ℕ × Fin 2) × (KerSlot f →₀ ℕ)) :
    D.shState f p ∈ D.hatSpan := by
  have h1 : ∀ (x : Sp N × ℕ) (k : ℕ), ∀ y ∈ D.hatSpan, (op W D.gen₃ x ^ k) y ∈ D.hatSpan :=
    fun x k y hy => pow_mem_of_stable (fun y hy => D.op₃_mem_hatSpan hF x hy) k hy
  refine sprod_mem (fun l t y hy => ?_) _ (sprod_mem (fun z k y hy => h1 _ k y hy) _
    D.vacuum_mem_hatSpan)
  rw [pairOp, Module.End.mul_apply]
  exact h1 _ _ _ (h1 _ _ _ hy)

/-! ## §3  Gradings -/

variable {f}

/-- **The monomials are eigenvectors** of every operator that kills the vacuum and is shifted by the
creation modes of the generators. -/
theorem eigen_shState {E : End ℂ M} {δ : Sp N × ℕ → ℕ}
    (h : ∀ x, Shift E (op W D.gen₃ x) (δ x : ℂ)) (h0 : E W.vacuum = 0)
    (p : (Slot N →₀ ℕ × Fin 2) × (KerSlot f →₀ ℕ)) :
    E (D.shState f p) = (LetterMonomials.degree (fun l => δ (xLetter f l)) (fun l => δ (cLetter l))
      (fun z => δ (kerLetter f z)) p : ℂ) • D.shState f p := by
  have h1 : ∀ (z : KerSlot f) (k : ℕ), Shift E (powOp (D.opK f) z k)
      ((k * δ (kerLetter f z) : ℕ) : ℂ) := fun z k => by
    refine ((h (kerLetter f z)).pow k).congr ?_
    push_cast
    rfl
  have h2 : ∀ (l : Slot N) (t : ℕ × Fin 2), Shift E (pairOp (D.opX f) D.opC l t)
      ((t.1 * δ (xLetter f l) + t.2.val * δ (cLetter l) : ℕ) : ℂ) := fun l t => by
    refine (((h (xLetter f l)).pow t.1).mul ((h (cLetter l)).pow t.2.val)).congr ?_
    push_cast
    rfl
  have h3 := (Shift.sprod (fun (z : KerSlot f) k => k * δ (kerLetter f z)) h1
    p.2).apply_eigen (x := W.vacuum) (μ := 0) (by rw [h0, zero_smul])
  have h4 := (Shift.sprod (fun (l : Slot N) (t : ℕ × Fin 2) =>
    t.1 * δ (xLetter f l) + t.2.val * δ (cLetter l)) h2 p.1).apply_eigen h3
  rw [shState, vec, kerState, h4, LetterMonomials.degree]
  congr 1
  push_cast
  ring

/-- **The grading shifts the modes of the generators by their depths.** -/
theorem shift_gen₃ (u : Sp N) (n : ℤ) :
    Shift D.Dρ (mode (W.Y (D.gen₃ u)) n) (depthSp u : ℂ) := by
  cases u with
  | e γ =>
    change Shift D.Dρ (mode (W.Y 0) n) _
    rw [map_zero, mode_zero]
    exact Shift.zero _
  | b γ =>
    change Shift D.Dρ (mode (W.Y 0) n) _
    rw [map_zero, mode_zero]
    exact Shift.zero _
  | x γ =>
    refine (D.shift_Jhat γ.i_le_row n).congr ?_
    have h : γ.i.val < γ.j.val := γ.lt
    have h' := γ.row_succ
    have e : γ.ht - 1 + γ.i.val = γ.row.val := by rw [LRoot.ht]; omega
    change (γ.row.val : ℂ) - γ.i.val = ((γ.ht - 1 : ℕ) : ℂ)
    rw [← e]
    push_cast
    ring
  | c γ =>
    refine (D.shift_c γ.i γ.j n).congr ?_
    have h : γ.i.val < γ.j.val := γ.lt
    change (γ.j.val : ℂ) - γ.i.val = ((γ.j.val - γ.i.val : ℕ) : ℂ)
    rw [Nat.cast_sub (le_of_lt h)]
  | p d =>
    have hd := d.isLt
    refine (D.shift_Jhat (r := ⟨N - 1, by omega⟩) (s := ⟨N - 2 - d.val, by omega⟩)
      (Fin.le_def.mpr (by simp only; omega)) n).congr ?_
    have e : ((N - 1 : ℕ) : ℂ) = ((d.val + 1 + (N - 2 - d.val) : ℕ) : ℂ) :=
      congrArg Nat.cast (by omega)
    change ((N - 1 : ℕ) : ℂ) - ((N - 2 - d.val : ℕ) : ℂ) = ((d.val + 1 : ℕ) : ℂ)
    rw [e]
    push_cast
    ring

/-- The ghost numbers of the generators. -/
theorem shift_Gh_op₃ (x : Sp N × ℕ) : Shift D.Gh (op W D.gen₃ x) (ghSp x : ℂ) := by
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ =>
    rw [D.op_e₃]
    exact Shift.zero _
  | b γ =>
    rw [D.op_b₃]
    exact Shift.zero _
  | x γ => exact (D.shift_Gh_Jhat _ _ _).congr (by simp [ghSp])
  | c γ => exact (D.shift_Gh_c _ _ _).congr (by simp [ghSp])
  | p d => exact (D.shift_Gh_Jhat _ _ _).congr (by simp [ghSp])

/-- The conformal weights of the generators. -/
theorem _root_.VOA.DSSln.Data.Stress.shift_om_op₃ {D : Data W N ℓ} {S : M} (hS : D.Stress S)
    (x : Sp N × ℕ) : Shift (mode (W.Y (D.om S)) 1) (op W D.gen₃ x) (wtSp x : ℂ) := by
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ =>
    rw [D.op_e₃]
    exact Shift.zero _
  | b γ =>
    rw [D.op_b₃]
    exact Shift.zero _
  | x γ =>
    refine ((hS.conf_Jhat γ.row γ.i).shift hS.om_even _).congr ?_
    change (1 : ℂ) - ((-(n : ℤ) - 1 : ℤ) : ℂ) - 1 = ((n + 1 : ℕ) : ℂ)
    push_cast
    ring
  | c γ =>
    refine ((hS.conf_c γ.i γ.j).shift hS.om_even _).congr ?_
    change (0 : ℂ) - ((-(n : ℤ) - 1 : ℤ) : ℂ) - 1 = (n : ℂ)
    push_cast
    ring
  | p d =>
    refine ((hS.conf_Jhat _ _).shift hS.om_even _).congr ?_
    change (1 : ℂ) - ((-(n : ℤ) - 1 : ℤ) : ℂ) - 1 = ((n + 1 : ℕ) : ℂ)
    push_cast
    ring

/-! ## §4  Independence -/

variable (f) {D}

/-- **The monomials arranged for the shifted character are linearly independent.** -/
theorem shState_li (hF : D.Free) {S : M} (hS : D.Stress S) :
    LinearIndependent ℂ (D.shState f) := by
  have e1 : ∀ x : Sp N × ℕ, op W D.gen₂ x = 0 ∧ op W D.gen₃ x = 0 ∨
      ((wtSp x : ℂ) + depthSp x.1 = totDeg x) := fun x => by
    obtain ⟨s, n⟩ := x
    cases s with
    | e γ =>
      refine Or.inl ⟨?_, D.op_e₃ γ n⟩
      change mode (W.Y 0) _ = 0
      rw [map_zero, mode_zero]
    | b γ =>
      refine Or.inl ⟨?_, D.op_b₃ γ n⟩
      change mode (W.Y 0) _ = 0
      rw [map_zero, mode_zero]
    | x γ =>
      right
      have h := γ.ht_pos
      simp only [wtSp, depthSp, totDeg]
      exact_mod_cast (by omega : n + 1 + (γ.ht - 1) = n + γ.ht)
    | c γ =>
      right
      simp only [wtSp, depthSp, totDeg]
      push_cast
      ring
    | p d =>
      right
      simp only [wtSp, depthSp, totDeg]
      push_cast
      ring
  let E : End ℂ M := mode (W.Y (D.om S)) 1 + D.Dρ
  have hE2 : ∀ x, Shift E (op W D.gen₂ x) (totDeg x : ℂ) := fun x => by
    rcases e1 x with ⟨h, -⟩ | h
    · rw [h]
      exact Shift.zero _
    · rw [← h]
      intro y
      have h1 := hS.shift_om_op x y
      have h2 : D.Dρ (op W D.gen₂ x y) = op W D.gen₂ x (D.Dρ y) +
        (depthSp x.1 : ℂ) • op W D.gen₂ x y := D.shift_gen₂ x.1 (-(x.2 : ℤ) - 1) y
      rw [LinearMap.add_apply, LinearMap.add_apply, h1, h2, map_add]
      module
  have hE3 : ∀ x, Shift E (op W D.gen₃ x) (totDeg x : ℂ) := fun x => by
    rcases e1 x with ⟨-, h⟩ | h
    · rw [h]
      exact Shift.zero _
    · rw [← h]
      intro y
      have h1 := hS.shift_om_op₃ x y
      have h2 : D.Dρ (op W D.gen₃ x y) = op W D.gen₃ x (D.Dρ y) +
        (depthSp x.1 : ℂ) • op W D.gen₃ x y := D.shift_gen₃ x.1 (-(x.2 : ℤ) - 1) y
      rw [LinearMap.add_apply, LinearMap.add_apply, h1, h2, map_add]
      module
  have hE0 : E W.vacuum = 0 := by
    rw [LinearMap.add_apply, D.Dρ_vacuum, add_zero]
    exact (W.creation _).2 1 zero_le_one
  obtain ⟨e, he, hd⟩ := LetterMonomials.exists_relabel (arranged₂ (N := N)) (arranged f)
    (fun l => ⟨by simp [xLetter, cLetter], by
      rintro ⟨z, h⟩
      exact (arranged f).c_ne_z l z h.symm⟩) (fun x h1 h2 h3 => by
      obtain ⟨s, n⟩ := x
      cases s with
      | e γ =>
        refine ⟨by simp [xLetter], by simp [cLetter], ?_⟩
        rintro ⟨z, h⟩
        simp only [kerLetter] at h
        rcases e : ofLex z with l' | ν <;> simp [e] at h
      | b γ =>
        refine ⟨by simp [xLetter], by simp [cLetter], ?_⟩
        rintro ⟨z, h⟩
        simp only [kerLetter] at h
        rcases e : ofLex z with l' | ν <;> simp [e] at h
      | x γ => exact absurd ⟨toLex (γ, n), rfl⟩ h1
      | c γ => exact absurd ⟨toLex (γ, n), rfl⟩ h2
      | p d => exact absurd ⟨toLex (d, n), rfl⟩ h3)
  refine GradedFamilies.linearIndependent (A := E) (hat_li hF)
    (fun j => D.eigen_hatState hE2 hE0 j.1 j.2) (D.eigen_shState hE3 hE0) he (hd totDeg)
    (fun h => ?_) (fun j => D.mem_span_shState f hF.trace (D.hatState_mem j.1 j.2))
    fun p => D.shState_mem f hF p
  refine Set.Finite.of_finite_image (f := LetterMonomials.content _ _ _)
    ((GradedFamilies.finite_weight (fun x => le_trans (Nat.le_add_left 1 _) (totDeg_pos x))
      finite_totDeg h).subset ?_) ((LetterMonomials.content_injective arranged₂).injOn)
  rintro _ ⟨j, hj, rfl⟩
  exact (LetterMonomials.sum_content _ _ _ totDeg j).trans hj

end Data

end

end VOA.DSSln
