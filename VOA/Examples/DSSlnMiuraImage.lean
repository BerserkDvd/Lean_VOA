/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiuraDiag
import VOA.Core.MiuraStep
import VOA.Examples.MiuraGenerators

/-!
# The images of the generators of the cohomology under the Miura map

On the span of the hatted monomials the Miura map takes the translation to the derivation of the
bosons (`miura_T`), and the coefficients of the column determinant of Arakawa and Molev to the
coefficients of the product of the operators `σ + Y_a`, `σ = (ℓ + N − 1) ∂`, of the centred
bosons `Y_a` (`miura_Dseq`): the hatted currents below the diagonal go to zero, and the diagonal
ones to the centred bosons.  So the closed generators `Wgen d` go to the coefficients of this
product (`miura_Wgen`).

## Main declarations

* `DSSln.Data.shift_T`, `T_mem_hatSpan`, `depth_zero_induction`, `miura_T` — the translation.
* `DSSln.ybos`, `Data.Dseq_mem_hatSpan`, `miura_Dseq`, `miura_Wgen` — **the images of the
  generators.**
-/

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc Sl2SemiInfinite HeisenbergN MvPolynomial

noncomputable section

variable {N : ℕ}

/-- The image of the diagonal hatted current `Ĵ_{N−1−a, N−1−a}`: the centred boson `a`. -/
def ybos (a : ℕ) : FockN N :=
  if h : a < N then bpoly (theta (Fin.rev ⟨a, h⟩)) 0 else 0

theorem dN_bpoly (θ : Fin N → ℂ) (n : ℕ) :
    dN N (bpoly θ n) = ((n : ℂ) + 1) • bpoly θ (n + 1) := by
  rw [bpoly, map_sum, bpoly, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Derivation.map_smul, dN_X, smul_comm]

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-! ## §1  The translation -/

theorem shift_T : Shift D.Dρ D.H.T 0 := fun x => by
  have h := mode_T D.H D.hρ 0 x
  rw [zero_smul, add_zero] at h
  rw [zero_smul, add_zero]
  exact h

theorem T_mem_hatSpan (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) : D.H.T v ∈ D.hatSpan := by
  obtain ⟨ρ, hρ⟩ := Data.hatSpan_eq_iSup hv
  exact Data.F₂_le_hatSpan hF _ (T_mem_F (D.gens₂ hF.trace) hρ)

theorem T_vacuum : D.H.T W.vacuum = 0 := by
  rw [T_eq, vacuum_mode, ite_eq_right (by norm_num)]

/-- **An induction principle for the monomials of depth zero**: they are built from the vacuum
by the creation modes of the sums of diagonal hatted currents. -/
theorem depth_zero_induction (hF : D.Free) (P : M → Prop) (hvac : P W.vacuum)
    (hstep : ∀ l : Slot N, (ofLex l).1.ht = 1 → ∀ w ∈ D.hatSpan, P w →
      P (slotX W D.gen₂ l w)) :
    ∀ κ₂ : Slot N →₀ ℕ × Fin 2, hatDepth κ₂ 0 = 0 → P (D.hatState κ₂ 0) := by
  have hpow : ∀ (l : Slot N), (ofLex l).1.ht = 1 → ∀ w ∈ D.hatSpan, P w →
      ∀ k : ℕ, P ((slotX W D.gen₂ l ^ k) w) ∧ (slotX W D.gen₂ l ^ k) w ∈ D.hatSpan := by
    intro l hl w hw hP k
    induction k with
    | zero => exact ⟨hP, hw⟩
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact ⟨hstep l hl _ ih.2 ih.1,
        D.mode_mem_hatSpan hF (D.gen₂_mem_hatSpan hF _) ih.2 _⟩
  intro κ₂
  induction κ₂ using Finsupp.induction_on_min with
  | zero =>
    intro _
    rw [D.hatState_zero]
    exact hvac
  | single_add a t f hf ht ih =>
    intro h0
    have hmemf : ∀ l ∈ f.support, l ∈ (Finsupp.single a t + f).support := fun l hl => by
      rw [Finsupp.mem_support_iff, single_add_apply_of_mem hf hl]
      exact Finsupp.mem_support_iff.mp hl
    have hf0 : hatDepth f 0 = 0 := by
      obtain ⟨-, hκ⟩ := hatDepth_eq_zero h0
      refine hatDepth_eq_zero_of fun l hl => ?_
      have h := hκ l (hmemf l hl)
      rwa [single_add_apply_of_mem hf hl] at h
    have ha : a ∈ (Finsupp.single a t + f).support := by
      rw [Finsupp.mem_support_iff, single_add_apply_self hf]
      exact ht
    obtain ⟨hht, hε⟩ := ht_of_depth_zero h0 ha
    rw [single_add_apply_self hf] at hε
    have e : D.hatState (Finsupp.single a t + f) 0 =
        (slotX W D.gen₂ a ^ t.1) (D.hatState f 0) := by
      rw [hatState, sprod_single_add _ hf ht, Module.End.mul_apply, hatState]
      change (slotX W D.gen₂ a ^ t.1 * slotC W D.gen₂ a ^ t.2.val) _ = _
      rw [hε, Fin.val_zero, pow_zero, mul_one]
    rw [e]
    exact (hpow a hht _ (D.hatState_mem f 0) (ih hf0) t.1).1

/-- **The Miura map takes the translation to the derivation of the bosons**, on the span of the
hatted monomials. -/
theorem miura_T (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) :
    D.miura hF (D.H.T v) = dN N (D.miura hF v) := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨κ₂, ω⟩, rfl⟩ := hz
    by_cases hd : hatDepth κ₂ ω = 0
    · obtain ⟨rfl, -⟩ := hatDepth_eq_zero hd
      refine D.depth_zero_induction hF (fun w => D.miura hF (D.H.T w) = dN N (D.miura hF w))
        ?_ ?_ κ₂ hd
      · rw [D.T_vacuum, map_zero, D.miura_vacuum hF, Derivation.map_one_eq_zero]
      · intro l hl w hw hP
        have hX := D.slotX_cartan hl
        have h1 := mode_T D.H (D.Hd ((ofLex l).1.i.val + 1)) (-((ofLex l).2 : ℤ) - 1) w
        have e : D.H.T (slotX W D.gen₂ l w) =
            mode (W.Y (D.Hd ((ofLex l).1.i.val + 1))) (-((ofLex l).2 : ℤ) - 1) (D.H.T w) -
              (-((ofLex l).2 : ℤ) - 1) •
                mode (W.Y (D.Hd ((ofLex l).1.i.val + 1))) (-(((ofLex l).2 + 1 : ℕ) : ℤ) - 1)
                  w := by
          rw [hX, h1]
          push_cast
          ring_nf
          abel
        rw [e, map_sub, map_zsmul, D.miura_Hd hF _ _ (D.T_mem_hatSpan hF hw),
          D.miura_Hd hF _ _ hw, hP, oscθ_creation, oscθ_creation, D.miura_slotX hF hl hw,
          xpoly, Derivation.leibniz, dN_bpoly, smul_eq_mul, smul_eq_mul, mul_smul_comm]
        rw [← Int.cast_smul_eq_zsmul ℂ, mul_comm (D.miura hF w)]
        push_cast
        module
    · have hmem : D.H.T (D.hatState κ₂ ω) ∈ D.hatSpan := D.T_mem_hatSpan hF (D.hatState_mem κ₂ ω)
      change D.miura hF (D.H.T (D.hatState κ₂ ω)) = dN N (D.miura hF (D.hatState κ₂ ω))
      rw [D.miura_hatState, muState, ite_eq_right hd, map_zero]
      refine D.miura_eq_zero_of_eigen hF hmem (δ := (hatDepth κ₂ ω : ℂ))
        (Nat.cast_ne_zero.mpr hd) ?_
      rw [D.shift_T.apply_eigen (D.Dρ_hatState κ₂ ω), add_zero]
  | zero => simp only [map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  | smul c y _ hy => rw [map_smul, map_smul, hy, map_smul, Derivation.map_smul]

/-! ## §2  The images of the coefficients of the column determinant -/

theorem Dseq_mem_hatSpan (hF : D.Free) :
    ∀ (n i : ℕ), N - i = n → i ≤ N → ∀ r, D.Dseq i r ∈ D.hatSpan := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hi r
    by_cases hlt : i < N
    · have h1 : ∀ r', D.Dseq (i + 1) r' ∈ D.hatSpan := fun r' =>
        ih (N - (i + 1)) (by omega) (i + 1) rfl (by omega) r'
      rw [D.Dseq_of_lt hlt r]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · rw [sigMul]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (D.T_mem_hatSpan hF (h1 r))) ?_
        split_ifs
        · exact Submodule.zero_mem _
        · exact h1 _
      · exact D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) (h1 r) _
      · refine Submodule.sum_mem _ fun j _ => ?_
        split_ifs with hij
        · have hj := j.isLt
          exact D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF (Fin.le_def.mpr (by
            simp only
            omega))) (ih (N - (j.val + 1)) (by omega) _ rfl (by omega) r) _
        · exact Submodule.zero_mem _
    · rw [D.Dseq_of_not_lt hlt r]
      split_ifs
      · exact D.vacuum_mem_hatSpan
      · exact Submodule.zero_mem _

theorem ybos_eq {k : ℕ} {i : ℕ} (hi : i < N) (h : k + i + 1 = N) :
    ybos (N := N) k = bpoly (theta ⟨i, hi⟩) 0 := by
  rw [ybos, dite_eq_left (by omega : k < N)]
  congr 2
  ext
  rw [Fin.val_rev]
  simp only
  omega

/-- **The images of the coefficients of the column determinant**: those of the product of the
operators `σ + Y_a`, `σ = (ℓ + N − 1) ∂`, over the centred bosons `Y_a`, `a < N − i`. -/
theorem miura_Dseq (hF : D.Free) :
    ∀ (n i : ℕ), N - i = n → i ≤ N → ∀ r,
      D.miura hF (D.Dseq i r) = MiuraStep.tseq (dN N) (ℓ + N - 1) ybos n r := by
  intro n
  induction n with
  | zero =>
    intro i hn hi r
    rw [D.Dseq_of_not_lt (by omega) r, MiuraStep.tseq_zero]
    by_cases hr : r = 0
    · rw [ite_eq_left hr, ite_eq_left hr, D.miura_vacuum hF]
    · rw [ite_eq_right hr, ite_eq_right hr, map_zero]
  | succ k ih =>
    intro i hn hi r
    have hlt : i < N := by omega
    have hmem : ∀ r', D.Dseq (i + 1) r' ∈ D.hatSpan := fun r' =>
      D.Dseq_mem_hatSpan hF (N - (i + 1)) (i + 1) rfl (by omega) r'
    have ih' : ∀ r', D.miura hF (D.Dseq (i + 1) r') = MiuraStep.tseq (dN N) (ℓ + N - 1) ybos k r' :=
      fun r' => ih (i + 1) (by omega) (by omega) r'
    have hsum : D.miura hF (∑ j : Fin N, if i < j.val then
        mode (W.Y (D.Jhat j ⟨i, hlt⟩)) (-1) (D.Dseq (j.val + 1) r) else 0) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i < j.val
      · rw [ite_eq_left hij]
        have hj := j.isLt
        have hle : (⟨i, hlt⟩ : Fin N) ≤ j := Fin.le_def.mpr (by simp only; omega)
        refine D.miura_shift_eq_zero hF (d := j.val - i) (by omega)
          ((D.shift_Jhat hle (-1)).congr ?_)
          (fun v hv => D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF hle) hv _)
          (D.Dseq_mem_hatSpan hF _ _ rfl (by omega) r)
        rw [Nat.cast_sub hij.le]
      · rw [ite_eq_right hij, map_zero]
    rw [D.Dseq_of_lt hlt r, map_add, map_add, hsum, add_zero, sigMul, map_add, map_smul,
      D.miura_T hF (hmem r), D.miura_Jhat_diag hF _ _ (hmem r), ih' r,
      show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num, oscθ_creation, MiuraStep.tseq_succ,
      MiuraStep.tstep, ybos_eq hlt (by omega : k + i + 1 = N)]
    by_cases hr : r = 0
    · rw [ite_eq_left hr, ite_eq_left hr, map_zero]
      abel
    · rw [ite_eq_right hr, ite_eq_right hr, ih' (r - 1)]
      abel

/-- **The images of the closed generators.** -/
theorem miura_Wgen (hF : D.Free) (d : Fin (N - 1)) :
    D.miura hF (D.Wgen d) = MiuraStep.tseq (dN N) (ℓ + N - 1) ybos N (N - 2 - d.val) :=
  D.miura_Dseq hF N 0 (Nat.sub_zero N) (Nat.zero_le N) _

end Data

end

end VOA.DSSln
