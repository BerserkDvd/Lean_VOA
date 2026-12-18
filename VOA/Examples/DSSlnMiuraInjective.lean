/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiuraSymbols
import VOA.Commutative.TriangularAlgebraicIndependent
import VOA.Foundations.PBWTheorem.VacuumBasis

/-!
# The Miura map on the cohomology is injective

Let the complex of `𝔰𝔩_N` be freely generated, `N ≥ 1`, and `ℓ + N ≠ 0`.  The Miura map takes
the monomial `wState ω` in the creation modes of the closed generators `Wgen d` to the same
monomial in the creation modes of their images `U_{d+2}` in the bosons (`miura_wState`).  The
leading symbols of the `U_k` are, up to nonzero factors, the elementary symmetric functions of
the centred jets (`Examples.DSSlnMiuraSymbols`), whose coefficients are algebraically
independent (`PowerSumJets.elems_centered`); so these monomials are linearly independent
(`miura_wState_independent`, `Filtered.IndependentCreationWords`).  As the `wState ω` are a basis
of the cohomology, the Miura map on the cohomology is injective (`miuraCoh_injective`).

## Main declarations

* `DSSln.wordOf`, `wordOf_injective` — the creation word of a monomial.
* `DSSln.uSeries`, `uSeries_eq`, `uSeries_independent` — the symbols of the images of the
  generators, and the algebraic independence of their coefficients.
* `DSSln.Data.miura_wState`, `represents_uGen` — the image of a monomial, and the symbols.
* `DSSln.Data.miura_wState_independent`, `miuraCoh_injective` — **injectivity.**
-/

namespace VOA.DSSln

open Module (End)
open HeisenbergN MvPolynomial KoszulSlots

noncomputable section

variable {N : ℕ}

/-! ## §1  Creation words -/

/-- The creation word of a monomial in the closed generators. -/
def wordOf (ω : Slot3 N →₀ ℕ) : List (Fin (N - 1) × ℕ) :=
  (ω.support.sort (· ≤ ·)).flatMap fun ν => List.replicate (ω ν) (ofLex ν)

theorem wordOf_coe (ω : Slot3 N →₀ ℕ) :
    (wordOf ω : Multiset (Fin (N - 1) × ℕ)) = (Finsupp.toMultiset ω).map ofLex := by
  have h := VacuumBasis.wordA_coe ω
  have e : wordOf ω = (VacuumBasis.wordA ω).map ofLex := by
    rw [wordOf, VacuumBasis.wordA, List.map_flatMap]
    congr 1
    funext ν
    rw [List.map_replicate]
  rw [e, ← Multiset.map_coe, h]

theorem wordOf_injective :
    Function.Injective fun ω : Slot3 N →₀ ℕ => (wordOf ω : Multiset (Fin (N - 1) × ℕ)) := by
  intro ω ω' h
  have h' : (Finsupp.toMultiset ω).map ofLex = (Finsupp.toMultiset ω').map ofLex := by
    rw [← wordOf_coe, ← wordOf_coe]
    exact h
  have h2 := congrArg (Multiset.map toLex) h'
  rw [Multiset.map_map, Multiset.map_map] at h2
  have e : (toLex ∘ ofLex : Slot3 N → Slot3 N) = id := funext fun _ => rfl
  rw [e, Multiset.map_id, Multiset.map_id] at h2
  classical
  rw [← Finsupp.toMultiset_toFinsupp ω, ← Finsupp.toMultiset_toFinsupp ω', h2]

theorem state_replicate_append {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : SuperVertexAlgebra V) {I : Type*} (u : I → V) (x : I × ℕ) (k : ℕ)
    (w : List (I × ℕ)) :
    CreationWord.state U u (List.replicate k x ++ w) =
      (mode (U.Y (u x.1)) (-(x.2 : ℤ) - 1) ^ k) (CreationWord.state U u w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, pow_succ', Module.End.mul_apply, ← ih]
    rfl

/-! ## §2  The symbols of the generators -/

theorem sum_jet (n : ℕ) :
    ∑ i : Fin (n + 1), PowerSumJets.jet (K := ℂ) (1 / ((n + 1 : ℕ) : ℂ)) i = 0 := by
  ext r
  rw [map_sum, map_zero]
  simp only [PowerSumJets.jet, PowerSeries.coeff_mk, PowerSumJets.coord]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul, sub_self]

/-- The series of the symbols of the images of the closed generators. -/
def uSeries (α : ℂ) (d : Fin (N - 1)) : PowerSeries (MvPolynomial (Fin N × ℕ) ℂ) :=
  MiuraStep.tseq (0 : Derivation ℂ (PowerSeries (MvPolynomial (Fin N × ℕ) ℂ))
    (PowerSeries (MvPolynomial (Fin N × ℕ) ℂ))) 0 (yseries α) N (N - 2 - d.val)

theorem uSeries_eq (α : ℂ) (d : Fin (N - 1)) :
    uSeries α d = (α + 1) ^ (d.val + 2) •
      aeval (PowerSumJets.jet (I := Fin N) (1 / (N : ℂ))) (esymm (Fin N) ℂ (d.val + 2)) := by
  have hd := d.isLt
  rw [uSeries, show N - 2 - d.val = N - (d.val + 2) by omega]
  exact series_U α (by omega)

/-- **The coefficients of the symbols of the images of the closed generators are algebraically
independent.** -/
theorem uSeries_independent (α : ℂ) (hα : α + 1 ≠ 0) :
    AlgebraicIndependent ℂ (CreationWord.coefficients (uSeries (N := N) α)) := by
  rcases N with _ | n
  · have : IsEmpty (Fin (0 - 1) × ℕ) := ⟨fun q => q.1.elim0⟩
    exact algebraicIndependent_empty_type
  have hg := PowerSumJets.elems_centered n (1 / ((n + 1 : ℕ) : ℂ)) (sum_jet n)
  have e : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hg' := hg.comp (Prod.map (finCongr e) id)
    ((finCongr e).injective.prodMap Function.injective_id)
  refine TriangularAlgebraicIndependent.algebraicIndependent_of_triangular
    (r := fun j i : Fin (n + 1 - 1) × ℕ => j.1 < i.1) (fun q => (α + 1) ^ (q.1.val + 2))
    (fun _ => 0) (InvImage.wf _ wellFounded_lt) (fun q => pow_ne_zero _ hα) ?_ hg'
  intro q
  rw [map_zero, add_zero, CreationWord.coefficients, uSeries_eq, PowerSeries.coeff_smul]
  rfl

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ) (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0)

/-! ## §3  The images of the monomials -/

/-- The images of the closed generators. -/
abbrev uGen (d : Fin (N - 1)) : FockN N := D.miura hF (D.Wgen d)

theorem miura_slotW_pow (ν : Slot3 N) :
    ∀ (k : ℕ) {y : M}, y ∈ D.IntS hF hα → y ∈ W.parity 0 →
      (D.slotW ν ^ k) y ∈ D.IntS hF hα ∧ (D.slotW ν ^ k) y ∈ W.parity 0 ∧
        D.miura hF ((D.slotW ν ^ k) y) =
          (mode ((FV (ℓ + N - 1) hα N).Y (D.uGen hF (ofLex ν).1)) (-((ofLex ν).2 : ℤ) - 1) ^ k)
            (D.miura hF y) := by
  intro k
  induction k with
  | zero => exact fun hy hpy => ⟨hy, hpy, rfl⟩
  | succ k ih =>
    intro y hy hpy
    obtain ⟨h1, h2, h3⟩ := ih hy hpy
    obtain ⟨h4, h5⟩ := D.slotW_mem_IntS hF hα ν h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ', Module.End.mul_apply]
      exact h4
    · rw [pow_succ', Module.End.mul_apply]
      exact h5
    · rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← h3]
      have hW := D.Wgen_mem_IntS hF hα (ofLex ν).1
      exact (hW _ 0 _ (GradedIntertwined.mem_of_mem (k₀ := 0) D.vacuum_mem_hatSpan h1)).2

/-- **The image of a monomial in the closed generators** is the same monomial in the creation
modes of their images. -/
theorem miura_wState (ω : Slot3 N →₀ ℕ) :
    D.miura hF (D.wState ω) =
      CreationWord.state (FV (ℓ + N - 1) hα N) (D.uGen hF) (wordOf ω) := by
  have key : ∀ L : List (Slot3 N),
      (L.map fun ν => powOp D.slotW ν (ω ν)).prod W.vacuum ∈ D.IntS hF hα ∧
      (L.map fun ν => powOp D.slotW ν (ω ν)).prod W.vacuum ∈ W.parity 0 ∧
      D.miura hF ((L.map fun ν => powOp D.slotW ν (ω ν)).prod W.vacuum) =
        CreationWord.state (FV (ℓ + N - 1) hα N) (D.uGen hF)
          (L.flatMap fun ν => List.replicate (ω ν) (ofLex ν)) := by
    intro L
    induction L with
    | nil => exact ⟨D.vacuum_mem_IntS hF hα, W.vacuum_parity, D.miura_vacuum hF⟩
    | cons ν L ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨h4, h5, h6⟩ := D.miura_slotW_pow hF hα ν (ω ν) h1 h2
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.flatMap_cons,
        state_replicate_append, ← h3]
      exact ⟨h4, h5, h6⟩
  exact (key _).2.2

/-! ## §4  Injectivity -/

theorem represents_uGen (d : Fin (N - 1)) :
    (symbN (ℓ + N - 1)).Represents (FV (ℓ + N - 1) hα N) (d.val + 2) (D.uGen hF d)
      (uSeries (ℓ + N - 1) d) := by
  have hd := d.isLt
  have h := represents_tseq (N := N) (ℓ + N - 1) hα (ℓ + N - 1) N (N - 2 - d.val) (by omega)
  rw [show N - (N - 2 - d.val) = d.val + 2 by omega] at h
  rw [uGen, D.miura_Wgen hF d]
  exact h

include hα in
/-- **The images of the monomials in the closed generators are linearly independent.** -/
theorem miura_wState_independent :
    LinearIndependent ℂ fun ω : Slot3 N →₀ ℕ => D.miura hF (D.wState ω) := by
  have key := CreationWord.independent (FV (ℓ + N - 1) hα N) (D.uGen hF)
    (symbN (ℓ + N - 1)) (fun d => d.val + 2) (uSeries (ℓ + N - 1))
    (HeisenbergN.oscSystem N (ℓ + N - 1 + 1)).vac_has (D.represents_uGen hF hα) wordOf
    wordOf_injective (uSeries_independent _ hα)
  convert key using 1
  funext ω
  exact D.miura_wState hF hα ω

include hα in
/-- **The Miura map on the cohomology is injective.** -/
theorem miuraCoh_injective : Function.Injective (D.miuraCoh hF) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨w, rfl⟩ := (Data.cohEquiv hF).surjective a
  rw [D.miuraCoh_cohEquiv hF] at ha
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp w.2
  have h0 : Finsupp.linearCombination ℂ (fun ω => D.miura hF (D.wState ω)) c = 0 := by
    rw [Finsupp.linearCombination_apply, ← ha, ← hc, map_finsuppSum]
    simp only [map_smul]
  have hc0 := linearIndependent_iff.mp (D.miura_wState_independent hF hα) c h0
  have hw : w = 0 := by
    apply Subtype.ext
    rw [← hc, hc0, Finsupp.sum_zero_index, Submodule.coe_zero]
  rw [hw, map_zero]

end Data

end

end VOA.DSSln
