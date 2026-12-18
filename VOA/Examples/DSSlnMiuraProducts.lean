/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiuraGen
import VOA.Examples.IntertwinedOnSubspaces
import VOA.Examples.HeisenbergNProducts
import VOA.Examples.Sl2CosetConcreteSimple

/-!
# The Miura map on the cohomology preserves the products

Let the complex of `𝔰𝔩_N` be freely generated and `ℓ + N ≠ 0`.  The Miura map intertwines, on
the span of the hatted monomials, all the modes of the vectors of the span `wSpan` of the
monomials in the closed generators with the modes of their images in the vertex operator
algebra of the bosons at level `ℓ + N` (`wSpan_intertwined`): it does so for the diagonal hatted
currents (`Examples.DSSlnMiuraDiag`) and for those below the diagonal, which go to zero, and the
property passes to translates and normally ordered products (`Examples.IntertwinedOnSubspaces`).

So the map `miuraCoh` that it induces on the cohomology, through the isomorphism `cohEquiv` with
`wSpan`, preserves the vacuum and all the products (`miuraCoh_vacuum`, `miuraCoh_smul`): the
product of two closed vectors of `wSpan` differs from a vector of `wSpan` by the differential of
a vector of the span of the hatted monomials, which the Miura map kills.

## Main declarations

* `DSSln.FV`, `FV_mode_bpoly` — the bosons as a super vertex algebra.
* `DSSln.Data.IntS`, `Jhat_mem_IntS`, `Dseq_mem_IntS`, `wState_mem_IntS`, `wSpan_intertwined` —
  the intertwining.
* `DSSln.Data.miuraCoh`, `miuraCoh_cohEquiv`, `miuraCoh_vacuum`, `miuraCoh_smul` — **the Miura
  map on the cohomology.**
-/

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc Sl2SemiInfinite HeisenbergN MvPolynomial GradedIntertwined

noncomputable section

variable {N : ℕ}

/-! ## §1  The bosons as a super vertex algebra -/

/-- The vertex operator algebra of `N` bosons at level `α + 1`, as a super vertex algebra. -/
abbrev FV (α : ℂ) (hα : α + 1 ≠ 0) (N : ℕ) : SuperVertexAlgebra (FockN N) :=
  (Miura.ambient α hα N).toPreVertexAlgebra.toSuper

theorem FV_mode_X (α : ℂ) (hα : α + 1 ≠ 0) (a : Fin N) (m : ℤ) :
    mode ((FV α hα N).Y (X (0, a))) m = oscN N (α + 1) a m := by
  refine LinearMap.ext fun v => ?_
  have h1 : (Miura.ambient α hα N).toPreVertexAlgebra = heisVAN N (α + 1) hα := rfl
  have h2 : (heisenbergNVOA N (α + 1) hα).toPreVertexAlgebra = heisVAN N (α + 1) hα := rfl
  have h := smul_X_zero (r := N) (k := α + 1) (hk := hα) a m v
  change (heisenbergNVOA N (α + 1) hα).toPreVertexAlgebra.smul (X (0, a)) m v = _ at h
  rw [h2] at h
  rw [← h, ← h1]
  rfl

theorem FV_mode_bpoly (α : ℂ) (hα : α + 1 ≠ 0) (θ : Fin N → ℂ) (m : ℤ) :
    mode ((FV α hα N).Y (bpoly θ 0)) m = oscθ (α + 1) θ m := by
  rw [bpoly, map_sum, mode_finset_sum, oscθ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, mode_smul, FV_mode_X]

theorem FV_vacuum (α : ℂ) (hα : α + 1 ≠ 0) : (FV α hα N).vacuum = 1 := rfl

theorem FV_even (α : ℂ) (hα : α + 1 ≠ 0) (p : FockN N) : p ∈ (FV α hα N).parity 0 :=
  DSMor.mem_parity_zero_toSuper _ _

/-- The translation of the bosons. -/
abbrev FT (α : ℂ) (hα : α + 1 ≠ 0) (N : ℕ) : TranslationCovariant (FV α hα N) :=
  Sl2CosetConcrete.voaTranslation (Miura.ambient α hα N)

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-! ## §2  The intertwined states -/

section Intertwine

variable (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0)

/-- The states whose modes preserve the span of the hatted monomials and are intertwined there
by the Miura map. -/
abbrev IntS : Submodule ℂ M :=
  intertwinedOn W (FV (ℓ + N - 1) hα N) (D.miura hF) (fun _ => D.hatSpan) 0

theorem IntS_eq (d : ℤ) :
    intertwinedOn W (FV (ℓ + N - 1) hα N) (D.miura hF) (fun _ => D.hatSpan) d = D.IntS hF hα :=
  rfl

theorem miura_vac_eq : D.miura hF W.vacuum = (FV (ℓ + N - 1) hα N).vacuum :=
  D.miura_vacuum hF

theorem miura_Jhat_diag_state (t : Fin N) : D.miura hF (D.Jhat t t) = bpoly (theta t) 0 := by
  have h := D.miura_Jhat_diag hF t (-1) D.vacuum_mem_hatSpan
  rw [(W.creation _).1, D.miura_vacuum hF, show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num,
    oscθ_creation, mul_one] at h
  exact h

/-- The diagonal hatted currents are intertwined. -/
theorem Jhat_diag_mem_IntS (t : Fin N) : D.Jhat t t ∈ D.IntS hF hα := by
  intro n k x hx
  refine ⟨D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) hx n, ?_⟩
  rw [D.miura_Jhat_diag hF t n hx, D.miura_Jhat_diag_state hF t, FV_mode_bpoly,
    sub_add_cancel]

/-- The hatted currents below the diagonal are intertwined: they go to zero. -/
theorem Jhat_lower_mem_IntS {r s : Fin N} (hsr : s < r) : D.Jhat r s ∈ D.IntS hF hα := by
  have hle : s ≤ r := hsr.le
  have hd : 1 ≤ r.val - s.val := by
    have : s.val < r.val := hsr
    omega
  have hshift : ∀ m : ℤ, Shift D.Dρ (mode (W.Y (D.Jhat r s)) m) ((r.val - s.val : ℕ) : ℂ) :=
    fun m => (D.shift_Jhat hle m).congr (by rw [Nat.cast_sub hsr.le])
  have hmem : ∀ m : ℤ, ∀ v ∈ D.hatSpan, mode (W.Y (D.Jhat r s)) m v ∈ D.hatSpan :=
    fun m v hv => D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF hle) hv m
  have hzero : D.miura hF (D.Jhat r s) = 0 := by
    have h := D.miura_shift_eq_zero hF hd (hshift (-1)) (hmem (-1)) D.vacuum_mem_hatSpan
    rwa [(W.creation _).1] at h
  intro n k x hx
  refine ⟨hmem n x hx, ?_⟩
  rw [D.miura_shift_eq_zero hF hd (hshift n) (hmem n) hx, hzero, map_zero, mode_zero,
    LinearMap.zero_apply]

theorem Jhat_mem_IntS {r s : Fin N} (hsr : s ≤ r) : D.Jhat r s ∈ D.IntS hF hα := by
  rcases hsr.lt_or_eq with h | h
  · exact D.Jhat_lower_mem_IntS hF hα h
  · subst h
    exact D.Jhat_diag_mem_IntS hF hα s

theorem vacuum_mem_IntS : W.vacuum ∈ D.IntS hF hα :=
  vacuum_mem (D.miura_vac_eq hF hα)

theorem T_mem_IntS {a : M} (ha : a ∈ D.IntS hF hα) : D.H.T a ∈ D.IntS hF hα :=
  T_mem D.H (FT (ℓ + N - 1) hα N) (k₀ := 0) D.vacuum_mem_hatSpan (D.miura_vac_eq hF hα) ha

theorem neg_mode_mem_IntS {a b : M} (ha : a ∈ D.IntS hF hα) (hpa : a ∈ W.parity 0)
    (hb : b ∈ D.IntS hF hα) {q : ZMod 2} (hpb : b ∈ W.parity q) (j : ℕ) :
    mode (W.Y a) (-(j : ℤ) - 1) b ∈ D.IntS hF hα :=
  neg_mode_mem D.H (FT (ℓ + N - 1) hα N) (k₀ := 0) D.vacuum_mem_hatSpan
    (D.miura_vac_eq hF hα) hb hpb (FV_even _ hα _) j ha hpa (FV_even _ hα _)

/-- **The coefficients of the column determinant are intertwined.** -/
theorem Dseq_mem_IntS : ∀ (n i : ℕ), N - i = n → i ≤ N → ∀ r, D.Dseq i r ∈ D.IntS hF hα := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hi r
    by_cases hlt : i < N
    · have h1 : ∀ r', D.Dseq (i + 1) r' ∈ D.IntS hF hα := fun r' =>
        ih (N - (i + 1)) (by omega) (i + 1) rfl (by omega) r'
      have hp : ∀ r', D.Dseq (i + 1) r' ∈ W.parity 0 := fun r' =>
        D.Dseq_even (N - (i + 1)) (i + 1) rfl r'
      rw [D.Dseq_of_lt hlt r]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · rw [sigMul]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (D.T_mem_IntS hF hα (h1 r))) ?_
        split_ifs
        · exact Submodule.zero_mem _
        · exact h1 _
      · exact D.neg_mode_mem_IntS hF hα (D.Jhat_mem_IntS hF hα le_rfl) (D.Jhat_even _ _)
          (h1 r) (hp r) 0
      · refine Submodule.sum_mem _ fun j _ => ?_
        split_ifs with hij
        · have hj := j.isLt
          exact D.neg_mode_mem_IntS hF hα
            (D.Jhat_mem_IntS hF hα (Fin.le_def.mpr (by simp only; omega))) (D.Jhat_even _ _)
            (ih (N - (j.val + 1)) (by omega) _ rfl (by omega) r)
            (D.Dseq_even (N - (j.val + 1)) (j.val + 1) rfl r) 0
        · exact Submodule.zero_mem _
    · rw [D.Dseq_of_not_lt hlt r]
      split_ifs
      · exact D.vacuum_mem_IntS hF hα
      · exact Submodule.zero_mem _

theorem Wgen_mem_IntS (d : Fin (N - 1)) : D.Wgen d ∈ D.IntS hF hα :=
  D.Dseq_mem_IntS hF hα N 0 (Nat.sub_zero N) (Nat.zero_le N) _

theorem slotW_mem_IntS (ν : Slot3 N) {b : M} (hb : b ∈ D.IntS hF hα) (hpb : b ∈ W.parity 0) :
    D.slotW ν b ∈ D.IntS hF hα ∧ D.slotW ν b ∈ W.parity 0 := by
  refine ⟨D.neg_mode_mem_IntS hF hα (D.Wgen_mem_IntS hF hα _) (D.Wgen_even _) hb hpb _, ?_⟩
  have h := W.parity_mode _ (D.Wgen_even (ofLex ν).1) _ hpb (-((ofLex ν).2 : ℤ) - 1)
  rwa [zero_add] at h

theorem wState_mem_IntS (ω : Slot3 N →₀ ℕ) : D.wState ω ∈ D.IntS hF hα := by
  have key : ∀ L : List (Slot3 N), ∀ b ∈ D.IntS hF hα, b ∈ W.parity 0 →
      (L.map fun ν => powOp D.slotW ν (ω ν)).prod b ∈ D.IntS hF hα ∧
        (L.map fun ν => powOp D.slotW ν (ω ν)).prod b ∈ W.parity 0 := by
    intro L
    induction L with
    | nil => exact fun b hb hpb => ⟨hb, hpb⟩
    | cons ν L ih =>
      intro b hb hpb
      obtain ⟨h1, h2⟩ := ih b hb hpb
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      have hpow : ∀ (k : ℕ) (c : M), c ∈ D.IntS hF hα → c ∈ W.parity 0 →
          (D.slotW ν ^ k) c ∈ D.IntS hF hα ∧ (D.slotW ν ^ k) c ∈ W.parity 0 := by
        intro k
        induction k with
        | zero => exact fun c hc hpc => ⟨hc, hpc⟩
        | succ k ihk =>
          intro c hc hpc
          obtain ⟨h3, h4⟩ := ihk c hc hpc
          rw [pow_succ', Module.End.mul_apply]
          exact D.slotW_mem_IntS hF hα ν h3 h4
      exact hpow _ _ h1 h2
  exact (key _ W.vacuum (D.vacuum_mem_IntS hF hα) W.vacuum_parity).1

theorem wSpan_le_IntS : D.wSpan ≤ D.IntS hF hα :=
  Submodule.span_le.mpr (by
    rintro _ ⟨ω, rfl⟩
    exact D.wState_mem_IntS hF hα ω)

/-- **The Miura map intertwines the modes of the vectors of `wSpan`** on the span of the hatted
monomials. -/
theorem wSpan_intertwined {u : M} (hu : u ∈ D.wSpan) (n : ℤ) {x : M} (hx : x ∈ D.hatSpan) :
    mode (W.Y u) n x ∈ D.hatSpan ∧
      D.miura hF (mode (W.Y u) n x) =
        mode ((FV (ℓ + N - 1) hα N).Y (D.miura hF u)) n (D.miura hF x) := by
  have h := D.wSpan_le_IntS hF hα hu n 0 x hx
  exact h

end Intertwine

/-! ## §3  The Miura map on the cohomology -/

section Cohomology

variable (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0)

/-- **The Miura map on the cohomology**, through the isomorphism with `wSpan`. -/
def miuraCoh : (D.differential 1).Coh →ₗ[ℂ] FockN N :=
  (D.miura hF ∘ₗ D.wSpan.subtype) ∘ₗ (Data.cohEquiv hF).symm.toLinearMap

theorem miuraCoh_cohEquiv (w : D.wSpan) :
    D.miuraCoh hF (Data.cohEquiv hF w) = D.miura hF (w : M) := by
  rw [miuraCoh, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem cohEquiv_apply' (w : D.wSpan) :
    Data.cohEquiv hF w = (D.differential 1).prj ⟨(w : M),
      (D.differential 1).mem_kerQ.mpr (Data.Q_wSpan w.2)⟩ := rfl

theorem vacuum_mem_wSpan : W.vacuum ∈ D.wSpan := by
  have h : D.wState 0 = W.vacuum := by
    rw [wState, sprod_zero]
    rfl
  rw [← h]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- The Miura map on the cohomology preserves the vacuum. -/
theorem miuraCoh_vacuum : D.miuraCoh hF (D.differential 1).vacuum = 1 := by
  have e : (D.differential 1).vacuum = Data.cohEquiv hF ⟨W.vacuum, D.vacuum_mem_wSpan⟩ := rfl
  rw [e, D.miuraCoh_cohEquiv hF]
  exact D.miura_vacuum hF

/-- **The Miura map on the cohomology preserves all the products.** -/
theorem miuraCoh_smul (a b : (D.differential 1).Coh) (n : ℤ) :
    D.miuraCoh hF ((D.differential 1).smul a n b) =
      mode ((FV (ℓ + N - 1) hα N).Y (D.miuraCoh hF a)) n (D.miuraCoh hF b) := by
  obtain ⟨u, rfl⟩ := (Data.cohEquiv hF).surjective a
  obtain ⟨v, rfl⟩ := (Data.cohEquiv hF).surjective b
  set uK : (D.differential 1).kerQ :=
    ⟨(u : M), (D.differential 1).mem_kerQ.mpr (Data.Q_wSpan u.2)⟩ with huK
  set vK : (D.differential 1).kerQ :=
    ⟨(v : M), (D.differential 1).mem_kerQ.mpr (Data.Q_wSpan v.2)⟩ with hvK
  have eu : Data.cohEquiv hF u = (D.differential 1).prj uK := rfl
  have ev : Data.cohEquiv hF v = (D.differential 1).prj vK := rfl
  rw [D.miuraCoh_cohEquiv hF, D.miuraCoh_cohEquiv hF, eu, ev, BRST.Differential.smul_prj]
  have hzmem : mode (W.Y (u : M)) n (v : M) ∈ D.hatSpan ∧
      D.miura hF (mode (W.Y (u : M)) n (v : M)) =
        mode ((FV (ℓ + N - 1) hα N).Y (D.miura hF u)) n (D.miura hF v) :=
    D.wSpan_intertwined hF hα u.2 n (Data.wSpan_le_hatSpan hF v.2)
  obtain ⟨w, hw⟩ := (Data.cohEquiv hF).surjective
    ((D.differential 1).prj ((D.differential 1).kerMode uK n vK))
  have hw' : (D.differential 1).prj ⟨(w : M), (D.differential 1).mem_kerQ.mpr
      (Data.Q_wSpan w.2)⟩ = (D.differential 1).prj ((D.differential 1).kerMode uK n vK) := hw
  have hx : (D.differential 1).prj (⟨(w : M), (D.differential 1).mem_kerQ.mpr
      (Data.Q_wSpan w.2)⟩ - (D.differential 1).kerMode uK n vK) = 0 := by
    rw [map_sub, hw', sub_self]
  have hdiff := (D.differential 1).prj_eq_zero.mp hx
  rw [Submodule.coe_sub, BRST.Differential.kerMode_coe] at hdiff
  obtain ⟨y, hy⟩ := (D.differential 1).mem_imQ.mp hdiff
  have hmemd : (w : M) - mode (W.Y (u : M)) n (v : M) ∈ D.hatSpan :=
    Submodule.sub_mem _ (Data.wSpan_le_hatSpan hF w.2) hzmem.1
  obtain ⟨t, ht, et⟩ := Data.stage₁_exact hF hmemd (y := y) hy.symm
  have h0 : D.miura hF ((w : M) - mode (W.Y (u : M)) n (v : M)) = 0 := by
    rw [et]
    exact D.miura_Q hF ht
  rw [← hw, D.miuraCoh_cohEquiv hF, ← hzmem.2]
  rwa [map_sub, sub_eq_zero] at h0

end Cohomology

end Data

end

end VOA.DSSln
