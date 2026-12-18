/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnLeading
import VOA.Core.TriangularBasis

/-!
# The cohomology of the Drinfeld–Sokolov complex of `𝔰𝔩_N`

Let the complex of `𝔰𝔩_N` be *freely generated* (`DSSln.Data.Free`): the diagonal currents add
up to zero, and the monomials in the creation modes of the generators of
`Examples.DSSlnWords`, ordered as in `Examples.DSSlnLetters`, are a basis.  Then the
cohomology of the differential `Q` has a basis of monomials in the creation modes of the
coefficients `W_d = Dseq 0 (N − 2 − d)`, `d = 0, …, N − 2`, of the column determinant of
Arakawa and Molev (`Examples.DSSlnGenerators`):

* every closed vector is such a monomial combination plus an exact vector
  (`closed_eq_add_exact`);
* a combination of these monomials that is exact vanishes (`wSpan_exact_eq_zero`), and the
  monomials are linearly independent (`wState_li`);
* so the span `wSpan` of the monomials is isomorphic to the cohomology (`cohEquiv`).

No condition on the level is needed.

## The proof

Two changes of basis, each triangular for a rank (`Core.TriangularBasis`,
`Examples.DSSlnLeading`), bring the complex to a form in which the differential pairs the
letters exactly (`Core.KoszulSlots`).

1. The monomials `∏ ((Q b)_λᵏ b_λ^ε) · s`, with `s` a monomial in the hatted currents of the
   lower triangular matrices and the ghosts `c`, are a basis (`koszul₁_li`, `koszul₁_span`).
   The differential takes `b_λ` to `(Q b)_λ` and preserves the span `hatSpan` of the `s`.  So
   every closed vector is a closed vector of `hatSpan` plus an exact one (`stage₁_closed`), and
   a vector of `hatSpan` that is exact is the differential of a vector of `hatSpan`
   (`stage₁_exact`).
2. In `hatSpan`, the monomials `∏ (x̂_μᵏ or [Q, x̂_μᵏ⁺¹]/(k+1)) · w`, with `w` a monomial in
   the creation modes of the `W_d`, are a basis (`koszul₂_li`, `koszul₂_span`).  The
   differential takes `x̂_μᵏ` to `k` times the next one and kills the `w`.  So every closed
   vector of `hatSpan` is a combination of the `w` plus the differential of a vector of
   `hatSpan` (`stage₂_closed`), and no nonzero combination of the `w` is such a differential
   (`stage₂_exact`).

## Main declarations

* `DSSln.Data.span₁`, `span₂` — the monomials in the generators span, rank by rank.
* `DSSln.Data.Free` — the hypothesis.
* `DSSln.Data.koszul₁_li`, `koszul₁_span`, `stage₁_closed`, `stage₁_exact` — the first step.
* `DSSln.Data.hatSpan`, `hat_li`, `koszul₂_li`, `koszul₂_span`, `stage₂_closed`,
  `stage₂_exact` — the second step.
* `DSSln.Data.wSpan`, `Q_wSpan`, `closed_eq_add_exact`, `wSpan_exact_eq_zero`, `wState_li`,
  `cohEquiv` — **the cohomology.**
-/

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc

variable {N : ℕ}

/-- The indices of the monomials: the states of the slots of the three blocks. -/
abbrev Idx (N : ℕ) := (Slot N →₀ ℕ × Fin 2) × (Slot N →₀ ℕ × Fin 2) × (Slot3 N →₀ ℕ)

/-- The indices of the monomials of the second and third blocks. -/
abbrev Idx₂ (N : ℕ) := (Slot N →₀ ℕ × Fin 2) × (Slot3 N →₀ ℕ)

theorem eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℂ M] {x : M} (h : x = -x) :
    x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- An operator that commutes with the factors commutes with a product over a list. -/
theorem comm_list_prod {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*} (Q : End ℂ M)
    (A : ι → End ℂ M) (l : List ι) (h : ∀ i ∈ l, ∀ y, Q (A i y) = A i (Q y)) (y : M) :
    Q ((l.map A).prod y) = (l.map A).prod (Q y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply,
      h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem i hj)]

theorem comm_pow {M : Type*} [AddCommGroup M] [Module ℂ M] (Q A : End ℂ M)
    (h : ∀ y, Q (A y) = A (Q y)) (k : ℕ) (y : M) : Q ((A ^ k) y) = (A ^ k) (Q y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, h, Module.End.mul_apply]

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-! ## §1  The monomials in the generators span -/

theorem slotB_sq₁ (l : Slot N) : slotB W D.gen₁ l * slotB W D.gen₁ l = 0 := by
  refine LinearMap.ext fun y => ?_
  have h := D.anti_b_b (ofLex l).1.i (ofLex l).1.j (ofLex l).1.i (ofLex l).1.j
    (-((ofLex l).2 : ℤ) - 1) (-((ofLex l).2 : ℤ) - 1) y
  exact eq_zero_of_eq_neg h

theorem slotC_sq₁ (l : Slot N) : slotC W D.gen₁ l * slotC W D.gen₁ l = 0 := by
  refine LinearMap.ext fun y => ?_
  have h := D.anti_c_c (ofLex l).1.i (ofLex l).1.j (ofLex l).1.i (ofLex l).1.j
    (-((ofLex l).2 : ℤ) - 1) (-((ofLex l).2 : ℤ) - 1) y
  exact eq_zero_of_eq_neg h

theorem slotB_eq_zero₂ (l : Slot N) : slotB W D.gen₂ l = 0 := by
  rw [slotB, op]
  change mode (W.Y 0) _ = 0
  rw [map_zero, mode_zero]

theorem slotB_sq₂ (l : Slot N) : slotB W D.gen₂ l * slotB W D.gen₂ l = 0 := by
  rw [D.slotB_eq_zero₂, mul_zero]

theorem slotC_sq₂ (l : Slot N) : slotC W D.gen₂ l * slotC W D.gen₂ l = 0 := D.slotC_sq₁ l

theorem op_eq_zero_of_toB1 {x : Sp N × ℕ} (hx : toB1 x ≠ none) : op W D.gen₂ x = 0 := by
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ =>
    rw [op]
    change mode (W.Y 0) _ = 0
    rw [map_zero, mode_zero]
  | b γ =>
    rw [op]
    change mode (W.Y 0) _ = 0
    rw [map_zero, mode_zero]
  | x γ => exact absurd rfl hx
  | c γ => exact absurd rfl hx
  | p d => exact absurd rfl hx

section Span

variable (htr : ∑ t, D.J t t = 0)

include htr in
/-- **The monomials in the generators of rank at most `ρ` span the vectors of rank at most
`ρ`.** -/
theorem span₁ (ρ : ℕ) : F W D.gen₁ rank₁ ρ ≤ Submodule.span ℂ
    {z | ∃ e : Idx N, blockRank rank₁ e.1 e.2.1 e.2.2 ≤ ρ ∧
      z = blockState W D.gen₁ e.1 e.2.1 e.2.2} := by
  refine (F_le_sorted (D.gens₁ htr) (D.strict₁ htr) key ρ).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, hs, hw, rfl⟩
  rcases sorted_blocks_exists (r := rank₁) D.slotB_sq₁ D.slotC_sq₁ hs with
    h0 | ⟨κ₁, κ₂, ω, e, er, -⟩
  · rw [h0]
    exact Submodule.zero_mem _
  · rw [e]
    exact Submodule.subset_span ⟨(κ₁, κ₂, ω), by rw [er]; exact hw, rfl⟩

include htr in
theorem spanlt₁ (τ : ℕ) : Flt W D.gen₁ rank₁ τ ≤ Submodule.span ℂ
    ((fun e : Idx N => blockState W D.gen₁ e.1 e.2.1 e.2.2) ''
      {e | blockRank rank₁ e.1 e.2.1 e.2.2 < τ}) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.span_mono ?_ (D.span₁ htr (rk rank₁ w) (st_mem_F le_rfl))
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e, lt_of_le_of_lt he hw, rfl⟩

include htr in
/-- **The monomials in the hatted generators of rank at most `ρ` span the hatted vectors of
rank at most `ρ`.** -/
theorem span₂ (ρ : ℕ) : F W D.gen₂ rank₂ ρ ≤ Submodule.span ℂ
    {z | ∃ j : Idx₂ N, hatRank j.1 j.2 ≤ ρ ∧ z = D.hatState j.1 j.2} := by
  refine (F_le_sorted (D.gens₂ htr) (D.strict₂ htr) key ρ).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, hs, hw, rfl⟩
  by_cases hnil : w.filterMap toB1 = []
  · rcases sorted_blocks_exists (r := rank₂) D.slotB_sq₂ D.slotC_sq₂ hs with
      h0 | ⟨κ₁, κ₂, ω, e, er, hκ⟩
    · rw [h0]
      exact Submodule.zero_mem _
    · have h1 := hκ hnil
      subst h1
      rw [e, blockState, sprod_zero, Module.End.one_apply]
      refine Submodule.subset_span ⟨(κ₂, ω), ?_, rfl⟩
      rw [blockRank, pairRank_zero, Nat.zero_add] at er
      rw [hatRank, er]
      exact hw
  · have hex : ∃ x ∈ w, toB1 x ≠ none := by
      by_contra h
      exact hnil (List.filterMap_eq_nil_iff.mpr fun a ha => by_contra fun h' => h ⟨a, ha, h'⟩)
    obtain ⟨x, hx, hne⟩ := hex
    rw [st_eq_prod, prod_map_eq_zero (op W D.gen₂) hx (D.op_eq_zero_of_toB1 hne),
      LinearMap.zero_apply]
    exact Submodule.zero_mem _

include htr in
theorem spanlt₂ (τ : ℕ) : Flt W D.gen₂ rank₂ τ ≤ Submodule.span ℂ
    ((fun j : Idx₂ N => D.hatState j.1 j.2) '' {j | hatRank j.1 j.2 < τ}) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.span_mono ?_ (D.span₂ htr (rk rank₂ w) (st_mem_F le_rfl))
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, lt_of_le_of_lt hj hw, rfl⟩

end Span

/-! ## §2  The hypothesis -/

/-- **The complex is freely generated**: the diagonal currents add up to zero, and the
monomials in the generators are a basis. -/
structure Free : Prop where
  trace : ∑ t, D.J t t = 0
  li : LinearIndependent ℂ fun e : Idx N => blockState W D.gen₁ e.1 e.2.1 e.2.2
  span : ∀ x : M, x ∈ Submodule.span ℂ
    (Set.range fun e : Idx N => blockState W D.gen₁ e.1 e.2.1 e.2.2)

variable {D}

/-! ## §3  The first step -/

theorem koszul₁_sub (hF : D.Free) (e : Idx N) :
    D.koszulState₁ e.1 e.2.1 e.2.2 - blockState W D.gen₁ e.1 e.2.1 e.2.2 ∈
      Submodule.span ℂ ((fun e : Idx N => blockState W D.gen₁ e.1 e.2.1 e.2.2) ''
        {e' | blockRank rank₁ e'.1 e'.2.1 e'.2.2 < blockRank rank₁ e.1 e.2.1 e.2.2}) :=
  D.spanlt₁ hF.trace _ (D.koszulState₁_sub_mem hF.trace e.1 e.2.1 e.2.2)

/-- **The monomials of the first Koszul basis are linearly independent.** -/
theorem koszul₁_li (hF : D.Free) :
    LinearIndependent ℂ fun e : Idx N => D.koszulState₁ e.1 e.2.1 e.2.2 :=
  TriangularBasis.linearIndependent hF.li
    (ρ := fun e : Idx N => blockRank rank₁ e.1 e.2.1 e.2.2) (koszul₁_sub hF)

/-- **The monomials of the first Koszul basis span the complex.** -/
theorem koszul₁_span (hF : D.Free) (x : M) :
    x ∈ Submodule.span ℂ (Set.range fun e : Idx N => D.koszulState₁ e.1 e.2.1 e.2.2) := by
  rw [TriangularBasis.span_range_eq
    (ρ := fun e : Idx N => blockRank rank₁ e.1 e.2.1 e.2.2) (koszul₁_sub hF)]
  exact hF.span x

variable (D) in
/-- The span of the monomials in the hatted currents of the lower triangular matrices and the
ghosts `c`. -/
noncomputable def hatSpan : Submodule ℂ M :=
  Submodule.span ℂ (Set.range fun j : Idx₂ N => D.hatState j.1 j.2)

theorem lead_X₂ (l : Slot N) :
    Lead W D.gen₂ rank₂ (slotX W D.gen₂ l) (slotX W D.gen₂ l) (rkX rank₂ l) :=
  Lead.refl (D.slotX_mem_Sh l)

theorem lead_C₂ (l : Slot N) :
    Lead W D.gen₂ rank₂ (slotC W D.gen₂ l) (slotC W D.gen₂ l) (rkC rank₂ l) :=
  Lead.refl (D.slotC_mem_Sh l)

theorem lead_P₂ (ν : Slot3 N) :
    Lead W D.gen₂ rank₂ (slotP W D.gen₂ ν) (slotP W D.gen₂ ν) (rkP rank₂ ν) :=
  Lead.refl (op_mem_Sh (Sp.p (ofLex ν).1, (ofLex ν).2))

theorem lead_pair_hat (l : Slot N) (t : ℕ × Fin 2) :
    Lead W D.gen₂ rank₂ (pairOp (slotX W D.gen₂) (slotC W D.gen₂) l t)
      (pairOp (slotX W D.gen₂) (slotC W D.gen₂) l t)
      (t.1 * rkX rank₂ l + t.2.val * rkC rank₂ l) :=
  Lead.pairOp lead_X₂ lead_C₂ l t

theorem lead_pow_hat (ν : Slot3 N) (k : ℕ) :
    Lead W D.gen₂ rank₂ (powOp (slotP W D.gen₂) ν k) (powOp (slotP W D.gen₂) ν k)
      (k * rkP rank₂ ν) :=
  Lead.powOp lead_P₂ ν k

theorem hatState_mem_F₂ (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.hatState κ₂ ω ∈ F W D.gen₂ rank₂ (hatRank κ₂ ω) := by
  have L₂ := Lead.sprod (W := W) (g := D.gen₂) (r := rank₂) (lead_pair_hat (D := D)) κ₂
  have L₃ := Lead.sprod (W := W) (g := D.gen₂) (r := rank₂) (lead_pow_hat (D := D)) ω
  have h := (L₂.mul L₃).1 0 W.vacuum (vacuum_mem_F 0)
  rw [Nat.zero_add, Module.End.mul_apply] at h
  exact h

theorem hatSpan_eq_iSup {x : M} (hx : x ∈ D.hatSpan) :
    ∃ ρ, x ∈ F W D.gen₂ rank₂ ρ := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    exact ⟨_, hatState_mem_F₂ j.1 j.2⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨ρ, hρ⟩ := hy
    obtain ⟨τ, hτ⟩ := hz
    exact ⟨max ρ τ, Submodule.add_mem _ (F_mono (le_max_left ρ τ) hρ)
      (F_mono (le_max_right ρ τ) hτ)⟩
  | smul c y _ hy =>
    obtain ⟨ρ, hρ⟩ := hy
    exact ⟨ρ, Submodule.smul_mem _ _ hρ⟩

theorem F₂_le_hatSpan (hF : D.Free) (ρ : ℕ) : F W D.gen₂ rank₂ ρ ≤ D.hatSpan := by
  refine (D.span₂ hF.trace ρ).trans (Submodule.span_mono ?_)
  rintro _ ⟨j, -, rfl⟩
  exact ⟨j, rfl⟩

/-- The differential preserves the span of the hatted monomials. -/
theorem Q_mem_hatSpan (hF : D.Free) {x : M} (hx : x ∈ D.hatSpan) : D.Q 1 x ∈ D.hatSpan := by
  obtain ⟨ρ, hρ⟩ := hatSpan_eq_iSup hx
  exact F₂_le_hatSpan hF ρ (D.Q_mem_F₂ hF.trace hρ)

theorem slotU_comm (l : Slot N) (y : M) : D.Q 1 (D.slotU l y) = D.slotU l (D.Q 1 y) := by
  have hp : D.Q 1 (D.b (ofLex l).1.i (ofLex l).1.j) ∈ W.parity 0 := by
    have h := D.Q_parity 1 (D.b_odd (ofLex l).1.i (ofLex l).1.j)
    rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h
  rw [slotU, D.Q_mode_even 1 hp, D.QQ_b, map_zero, mode_zero, LinearMap.zero_apply, zero_add]

theorem slotB_comm (l : Slot N) (y : M) :
    D.Q 1 (slotB W D.gen₁ l y) = D.slotU l y - slotB W D.gen₁ l (D.Q 1 y) :=
  D.Q_mode_odd 1 (D.b_odd (ofLex l).1.i (ofLex l).1.j) y _

/-- The hypotheses of the reduction of `Core.KoszulSlots` for the first step. -/
theorem hyp₁ (hF : D.Free) : Hyp Rule.oddToEven (D.Q 1) (pairOp D.slotU (slotB W D.gen₁))
    (fun j : Idx₂ N => D.hatState j.1 j.2) where
  QQ := D.Q_sq 1
  G0 := pairOp_zero _ _
  QG l t y _ := pairOp_QG (D.Q 1) slotU_comm slotB_comm l t y
  QS j := Q_mem_hatSpan hF (Submodule.subset_span ⟨j, rfl⟩)
  li := koszul₁_li hF

theorem total₁_eq_top (hF : D.Free) (x : M) :
    x ∈ total (pairOp D.slotU (slotB W D.gen₁)) (fun j : Idx₂ N => D.hatState j.1 j.2) :=
  koszul₁_span hF x

/-- **Every closed vector is a closed hatted vector plus an exact vector.** -/
theorem stage₁_closed (hF : D.Free) {z : M} (hz : D.Q 1 z = 0) :
    ∃ w ∈ D.hatSpan, D.Q 1 w = 0 ∧ ∃ y, z - w = D.Q 1 y := by
  obtain ⟨w, hw, hQw, y, -, hy⟩ := closed_decomp (hyp₁ hF) (total₁_eq_top hF z) hz
  exact ⟨w, hw, hQw, y, hy⟩

/-- **A hatted vector that is exact is the differential of a hatted vector.** -/
theorem stage₁_exact (hF : D.Free) {w : M} (hw : w ∈ D.hatSpan) {y : M} (h : w = D.Q 1 y) :
    ∃ t ∈ D.hatSpan, w = D.Q 1 t :=
  exact_inert (hyp₁ hF) hw (total₁_eq_top hF y) h

/-! ## §4  The second step -/

/-- The hatted monomials are linearly independent. -/
theorem hat_li (hF : D.Free) : LinearIndependent ℂ fun j : Idx₂ N => D.hatState j.1 j.2 := by
  have hinj : Function.Injective fun j : Idx₂ N => ((0, j.1, j.2) : Idx N) := by
    intro a b hab
    have h1 := congrArg (fun e : Idx N => e.2.1) hab
    have h2 := congrArg (fun e : Idx N => e.2.2) hab
    exact Prod.ext h1 h2
  have h := (koszul₁_li hF).comp _ hinj
  have e : ((fun e : Idx N => D.koszulState₁ e.1 e.2.1 e.2.2) ∘
      fun j : Idx₂ N => ((0, j.1, j.2) : Idx N)) = fun j : Idx₂ N => D.hatState j.1 j.2 := by
    funext j
    change D.koszulState₁ 0 j.1 j.2 = _
    rw [koszulState₁, sprod_zero, Module.End.one_apply]
  rwa [e] at h

theorem koszul₂_sub (hF : D.Free) (j : Idx₂ N) :
    D.koszulState₂ j.1 j.2 - D.hatState j.1 j.2 ∈
      Submodule.span ℂ ((fun j : Idx₂ N => D.hatState j.1 j.2) ''
        {j' | hatRank j'.1 j'.2 < hatRank j.1 j.2}) :=
  D.spanlt₂ hF.trace _ (D.koszulState₂_sub_mem hF.trace j.1 j.2)

/-- **The monomials of the second Koszul basis are linearly independent.** -/
theorem koszul₂_li (hF : D.Free) :
    LinearIndependent ℂ fun j : Idx₂ N => D.koszulState₂ j.1 j.2 :=
  TriangularBasis.linearIndependent (hat_li hF)
    (ρ := fun j : Idx₂ N => hatRank j.1 j.2) (koszul₂_sub hF)

/-- **The monomials of the second Koszul basis span the hatted vectors.** -/
theorem koszul₂_span (hF : D.Free) :
    Submodule.span ℂ (Set.range fun j : Idx₂ N => D.koszulState₂ j.1 j.2) = D.hatSpan :=
  TriangularBasis.span_range_eq (ρ := fun j : Idx₂ N => hatRank j.1 j.2) (koszul₂_sub hF)

variable (D) in
/-- The span of the monomials in the creation modes of the closed generators. -/
noncomputable def wSpan : Submodule ℂ M := Submodule.span ℂ (Set.range D.wState)

theorem slotW_comm (ν : Slot3 N) (y : M) : D.Q 1 (D.slotW ν y) = D.slotW ν (D.Q 1 y) := by
  rw [slotW, D.Q_mode_even 1 (D.Wgen_even _), D.Q_Wgen, map_zero, mode_zero,
    LinearMap.zero_apply, zero_add]

/-- The differential kills the monomials in the closed generators. -/
theorem Q_wState (ω : Slot3 N →₀ ℕ) : D.Q 1 (D.wState ω) = 0 := by
  rw [wState, sprod, comm_list_prod (D.Q 1) (fun ν => powOp D.slotW ν (ω ν)) _
    (fun ν _ y => comm_pow (D.Q 1) (D.slotW ν) (slotW_comm ν) (ω ν) y), D.Q_vacuum, map_zero]

theorem Q_wSpan {w : M} (hw : w ∈ D.wSpan) : D.Q 1 w = 0 := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ω, rfl⟩ := hz
    exact Q_wState ω
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- The hypotheses of the reduction of `Core.KoszulSlots` for the second step. -/
theorem hyp₂ (hF : D.Free) : Hyp Rule.evenToOdd (D.Q 1) (derivOp (D.Q 1) (slotX W D.gen₂))
    D.wState where
  QQ := D.Q_sq 1
  G0 := derivOp_zero _ _
  QG l t y ht := derivOp_QG (D.Q 1) (D.Q_sq 1) _ l t y ht
  QS ω := by
    rw [Q_wState]
    exact Submodule.zero_mem _
  li := by
    have h := koszul₂_li hF
    exact h

theorem total₂_eq (hF : D.Free) :
    total (derivOp (D.Q 1) (slotX W D.gen₂)) D.wState = D.hatSpan :=
  koszul₂_span hF

/-- **Every closed hatted vector is a combination of monomials in the closed generators plus
the differential of a hatted vector.** -/
theorem stage₂_closed (hF : D.Free) {z : M} (hz : z ∈ D.hatSpan) (hQ : D.Q 1 z = 0) :
    ∃ w ∈ D.wSpan, ∃ y, z - w = D.Q 1 y := by
  rw [← total₂_eq hF] at hz
  obtain ⟨w, hw, -, y, -, hy⟩ := closed_decomp (hyp₂ hF) hz hQ
  exact ⟨w, hw, y, hy⟩

/-- **A combination of monomials in the closed generators that is the differential of a hatted
vector vanishes.** -/
theorem stage₂_exact (hF : D.Free) {w : M} (hw : w ∈ D.wSpan) {y : M} (hy : y ∈ D.hatSpan)
    (h : w = D.Q 1 y) : w = 0 := by
  rw [← total₂_eq hF] at hy
  obtain ⟨t, ht, e⟩ := exact_inert (hyp₂ hF) hw hy h
  rw [e, Q_wSpan ht]

/-! ## §5  The cohomology -/

theorem wSpan_le_hatSpan (hF : D.Free) : D.wSpan ≤ D.hatSpan := by
  rw [← total₂_eq hF]
  exact inert_le_total

/-- **Every closed vector of the complex is a combination of monomials in the closed
generators plus an exact vector.** -/
theorem closed_eq_add_exact (hF : D.Free) {z : M} (hz : D.Q 1 z = 0) :
    ∃ w ∈ D.wSpan, ∃ y, z = w + D.Q 1 y := by
  obtain ⟨w₁, hw₁, hQ₁, y₁, e₁⟩ := stage₁_closed hF hz
  obtain ⟨w, hw, y₂, e₂⟩ := stage₂_closed hF hw₁ hQ₁
  refine ⟨w, hw, y₁ + y₂, ?_⟩
  rw [map_add, ← e₁, ← e₂]
  abel

/-- **A combination of monomials in the closed generators that is exact vanishes.** -/
theorem wSpan_exact_eq_zero (hF : D.Free) {w : M} (hw : w ∈ D.wSpan) {y : M}
    (h : w = D.Q 1 y) : w = 0 := by
  obtain ⟨t, ht, e⟩ := stage₁_exact hF (wSpan_le_hatSpan hF hw) h
  exact stage₂_exact hF hw ht e

/-- **The monomials in the closed generators are linearly independent.** -/
theorem wState_li (hF : D.Free) : LinearIndependent ℂ D.wState := by
  have hinj : Function.Injective fun ω : Slot3 N →₀ ℕ => ((0, ω) : Idx₂ N) := by
    intro a b hab
    exact congrArg (fun j : Idx₂ N => j.2) hab
  have h := (koszul₂_li hF).comp _ hinj
  have e : ((fun j : Idx₂ N => D.koszulState₂ j.1 j.2) ∘
      fun ω : Slot3 N →₀ ℕ => ((0, ω) : Idx₂ N)) = D.wState := by
    funext ω
    change D.koszulState₂ 0 ω = _
    rw [koszulState₂, sprod_zero, Module.End.one_apply]
  rwa [e] at h

/-- **The cohomology of the complex is the span of the monomials in the closed generators**:
the map that takes such a combination to its class is a linear isomorphism. -/
noncomputable def cohEquiv (hF : D.Free) : D.wSpan ≃ₗ[ℂ] (D.differential 1).Coh :=
  (D.differential 1).equivOfComplement D.wSpan
    (fun w hw => (D.differential 1).mem_kerQ.mpr (Q_wSpan hw))
    (Submodule.disjoint_def.mpr fun w hw hw' => by
      obtain ⟨y, hy⟩ := (D.differential 1).mem_imQ.mp hw'
      exact wSpan_exact_eq_zero hF hw hy.symm)
    (fun z hz => by
      obtain ⟨w, hw, y, e⟩ := closed_eq_add_exact hF ((D.differential 1).mem_kerQ.mp hz)
      rw [e]
      exact Submodule.add_mem_sup hw ((D.differential 1).mem_imQ.mpr ⟨y, rfl⟩))

end Data

end VOA.DSSln
