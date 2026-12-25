/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Order.CompactlyGenerated.Basic
import VOA.Examples.DSSlnGhostOne
import VOA.Examples.DSSlnReductionModule

/-!
# The joint kernel of the shifted screening operators as a Drinfeld–Sokolov reduction

The Miura map takes the closed vectors of the complex of `𝔰𝔩_N` with the character shifted by a
weight `ν` to the joint kernel `T_ν` of the screening operators with the shifted modes
(`Data.miura_mem_degenerate`).

**Theorem** (`Data.Stress.exists_closed_of_degenerate`).  At an irrational level every polynomial of
`T_ν` is the Miura image of a closed vector of ghost number zero.

## The proof

Let `P ∈ T_ν`.  The vector `a₀ = P(Ĵ)|0⟩`, where the bosons are replaced by the creation modes of
the diagonal hatted currents, has the Miura image `P`, depth zero and ghost number zero, and `Q₀`
kills it.  The part `P_ν` of the character raises the depth by one, so `P_ν a₀` has depth one, and
the operators `Λ` of the simple roots take it to the images of `P` under the shifted screening
operators, which vanish.  Hence `P_ν a₀ = Q₀ w₁` (`Stress.exact_of_lam`).  Then `P_ν w₁` has depth
two and is closed for `Q₀`, so it is `Q₀ w₂` (`Stress.exact_of_depth_ne`), and so on.  The part of
the character lowers the energy, so this ends, and `a₀ − w₁ + w₂ − …` is closed.  The Miura map
kills the vectors of positive depth, so the image of this vector is `P`.

## Main declarations

* `DSSln.exists_preimage_of_eigenvalues`, `DSSln.exists_preimage_of_eigenvalue` — preimages with the
  eigenvalues of the image.
* `DSSln.Data.Stress.Pt_energy`, **`DSSln.Data.Stress.exists_lift`**.
* **`DSSln.Data.Stress.exists_closed_of_degenerate`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial Miura
open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  Preimages with given eigenvalues -/

/-- **A preimage with the eigenvalues of the image.**  Let `A` intertwine `T` with `T'`, and let `y`
belong to a subspace `K` that is stable under `T`, and be a sum of eigenvectors of `T` with natural
eigenvalues.  If only the eigenvalues of `s` occur in `A y`, then `A y` is the image of a sum of
eigenvectors of `T` in `K` with these eigenvalues. -/
theorem exists_preimage_of_eigenvalues {M : Type*} [AddCommGroup M] [Module ℂ M] {T T' A : End ℂ M}
    (hA : ∀ x, T' (A x) = A (T x)) {K : Submodule ℂ M} (hK : ∀ x ∈ K, T x ∈ K) {y : M} (hy : y ∈ K)
    (hsup : y ∈ ⨆ d : ℕ, End.eigenspace T (d : ℂ)) {s : Set ℕ}
    (hs : A y ∈ ⨆ d ∈ s, End.eigenspace T' (d : ℂ)) :
    ∃ y' ∈ ⨆ d ∈ s, K ⊓ End.eigenspace T (d : ℂ), A y' = A y := by
  classical
  obtain ⟨B, g, hg, hT, -, rfl⟩ := exists_sum_range hK hy hsup
  refine ⟨∑ d ∈ (range B).filter (· ∈ s), g d, Submodule.sum_mem _ fun d hd =>
    Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hd).2
      ⟨hg d, End.mem_eigenspace_iff.mpr (hT d)⟩), ?_⟩
  have h1 : ∀ (s : Set ℕ) (r : Finset ℕ), (∀ d ∈ r, d ∈ s) →
      A (∑ d ∈ r, g d) ∈ ⨆ d ∈ s, End.eigenspace T' (d : ℂ) := fun s r hr => by
    rw [map_sum]
    exact Submodule.sum_mem _ fun d hd => Submodule.mem_iSup_of_mem d
      (Submodule.mem_iSup_of_mem (hr d hd) (End.mem_eigenspace_iff.mpr (by rw [hA, hT, map_smul])))
  have h2 := h1 s ((range B).filter (· ∈ s)) fun d hd => (Finset.mem_filter.mp hd).2
  have h3 := h1 sᶜ ((range B).filter (¬ · ∈ s)) fun d hd => (Finset.mem_filter.mp hd).2
  rw [← Finset.sum_filter_add_sum_filter_not (range B) (· ∈ s) g, map_add] at hs ⊢
  have h4 := ((End.eigenspaces_iSupIndep T').comp
    (Nat.cast_injective (R := ℂ))).disjoint_biSup_biSup (disjoint_compl_right (a := s))
  rw [Submodule.disjoint_def.mp h4 _ ((Submodule.add_mem_iff_right _ h2).mp hs) h3, add_zero]

/-- The same for one eigenvalue. -/
theorem exists_preimage_of_eigenvalue {M : Type*} [AddCommGroup M] [Module ℂ M] {T T' A : End ℂ M}
    (hA : ∀ x, T' (A x) = A (T x)) {K : Submodule ℂ M} (hK : ∀ x ∈ K, T x ∈ K) {y : M} (hy : y ∈ K)
    (hsup : y ∈ ⨆ d : ℕ, End.eigenspace T (d : ℂ)) {d : ℕ} (hd : T' (A y) = (d : ℂ) • A y) :
    ∃ y' ∈ K, T y' = (d : ℂ) • y' ∧ A y' = A y := by
  obtain ⟨y', hy', h⟩ := exists_preimage_of_eigenvalues hA hK hy hsup (s := {d})
    (by rw [iSup_singleton]; exact End.mem_eigenspace_iff.mpr hd)
  rw [iSup_singleton] at hy'
  exact ⟨y', hy'.1, End.mem_eigenspace_iff.mp hy'.2, h⟩

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  {D : Data W N ℓ} {S : M}

/-! ## §2  The lift -/

/-- The part of the character lowers the energy. -/
theorem Stress.Pt_energy (hS : D.Stress S) (hF : D.Free) (χ : ℂ) (f : Fin N → ℕ) {h : ℕ} {x : M}
    (hx : x ∈ ⨆ j ∈ Set.Iio (h + 1), D.hatSpan ⊓ End.eigenspace (mode (W.Y (D.om S)) 1) (j : ℂ)) :
    D.Pt χ f x ∈ ⨆ j ∈ Set.Iio h, End.eigenspace (mode (W.Y (D.om S)) 1) (j : ℂ) := by
  suffices hle : (⨆ j ∈ Set.Iio (h + 1), D.hatSpan ⊓
      End.eigenspace (mode (W.Y (D.om S)) 1) (j : ℂ)) ≤
        (⨆ j ∈ Set.Iio h, End.eigenspace (mode (W.Y (D.om S)) 1) (j : ℂ)).comap (D.Pt χ f) from
    hle hx
  refine iSup₂_le fun j hj x hx => ?_
  rw [Submodule.mem_comap, Pt, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  have hw : mode (W.Y (D.om S)) 1 (mode (W.Y (D.c r s)) (f r) x) =
      ((j : ℂ) - (f r + 1)) • mode (W.Y (D.c r s)) (f r) x := by
    rw [((hS.conf_c r s).shift hS.om_even _).apply_eigen (End.mem_eigenspace_iff.mp hx.2)]
    congr 1
    push_cast
    ring
  have hj' : j < h + 1 := hj
  by_cases hf : f r + 1 ≤ j
  · refine Submodule.mem_iSup_of_mem (j - (f r + 1)) (Submodule.mem_iSup_of_mem
      (show j - (f r + 1) < h by omega) (End.mem_eigenspace_iff.mpr ?_))
    rw [hw, Nat.cast_sub hf]
    push_cast
    rfl
  · rw [hS.eq_zero_of_weight hF (D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF r s) hx.1 _)
      (fun i hi => hf ?_) hw]
    · exact Submodule.zero_mem _
    have h1 : (j : ℂ) = ((i + (f r + 1) : ℕ) : ℂ) := by
      push_cast
      linear_combination hi
    have h2 : j = i + (f r + 1) := by exact_mod_cast h1
    omega

theorem Pt_mem_hatSpan (hF : D.Free) (χ : ℂ) (f : Fin N → ℕ) {v : M} (hv : v ∈ D.hatSpan) :
    D.Pt χ f v ∈ D.hatSpan := by
  have h : D.Pt χ f v = D.Qt χ f v - D.Q 0 v := by
    rw [Qt, LinearMap.add_apply, add_sub_cancel_left]
  rw [h]
  exact Submodule.sub_mem _ (D.Qt_mem_hatSpan χ f hF hv) (D.Q_zero_mem_hatSpan hF hv)

/-- The part of the character raises the ghost number by one. -/
theorem shift_Gh_Pt (χ : ℂ) (f : Fin N → ℕ) : Shift D.Gh (D.Pt χ f) 1 :=
  Shift.sum _ fun r _ => Shift.sum _ fun s _ => (D.shift_Gh_c r s _).smul _

/-- **A vector of ghost number one and positive depth that is closed for the differential of the
zero character and for the part of the character is exact** for the differential with the shifted
character, at an irrational level, if the operators `Λ` kill it; and it is the image of a vector
that the Miura map kills. -/
theorem Stress.exists_lift (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0)
    (hirr : ∀ q : ℚ, ℓ ≠ q) (f : Fin N → ℕ) : ∀ (h d : ℕ) {u : M}, d ≠ 0 → u ∈ D.oneClosed d →
      (∀ i i' : Fin N, i'.val = i.val + 1 → D.lam hF i i' u = 0) → D.Pt 1 f u = 0 →
        u ∈ ⨆ j ∈ Set.Iio h, End.eigenspace (mode (W.Y (D.om S)) 1) (j : ℂ) →
          ∃ w ∈ D.hatSpan, D.Gh w = 0 ∧ D.Qt 1 f w = u ∧ D.miura hF w = 0 := by
  intro h
  induction h with
  | zero =>
    intro d u _ _ _ _ hu
    have h0 : (⨆ j ∈ Set.Iio 0, End.eigenspace (mode (W.Y (D.om S)) 1) ((j : ℕ) : ℂ)) = ⊥ := by
      simp
    rw [h0, Submodule.mem_bot] at hu
    exact ⟨0, Submodule.zero_mem _, map_zero _, by rw [map_zero, hu], map_zero _⟩
  | succ h ih =>
    intro d u hd hu hlam hP hE
    -- a preimage for the zero character, with the depth, the ghost number and the energies of `u`
    obtain ⟨y, hy, hQy⟩ : ∃ y ∈ D.hatSpan, D.Q 0 y = u := by
      by_cases h1 : d = 1
      · subst h1
        exact hS.exact_of_lam hF hκ hirr hu hlam
      · exact hS.exact_of_depth_ne hF hκ hirr h1 hu
    have hGQ : ∀ x, D.Gh (D.Q 0 x) = D.Q 0 (D.Gh x) + (1 : ℂ) • D.Q 0 x :=
      D.shift_Gh (D.q_odd 0) D.Gh_q_zero 0
    obtain ⟨y₁, hy₁, hg₁, hQ₁⟩ := exists_preimage_of_eigenvalue (T := D.Gh) (T' := D.Gh - 1)
      (A := D.Q 0) (d := 0)
      (fun x => by rw [LinearMap.sub_apply, hGQ, Module.End.one_apply, one_smul,
        add_sub_cancel_right])
      (fun x hx => D.Gh_mem_hatSpan hx) hy
      ((iSup_le fun g => inf_le_right.trans (le_iSup (fun d : ℕ => End.eigenspace D.Gh (d : ℂ)) g) :
        (⨆ g : ℕ, D.hatSpan ⊓ End.eigenspace D.Gh (g : ℂ)) ≤ _) (D.hatSpan_le_ghost hy))
      (by rw [LinearMap.sub_apply, hQy, hu.2.1, Module.End.one_apply, sub_self, Nat.cast_zero,
        zero_smul])
    rw [Nat.cast_zero, zero_smul] at hg₁
    have hDQ : ∀ x, D.Dρ (D.Q 0 x) = D.Q 0 (D.Dρ x) := fun x => by
      rw [D.shift_Q_zero x, zero_smul, add_zero]
    have hDG : ∀ x, D.Dρ (D.Gh x) = D.Gh (D.Dρ x) := fun x => by
      simp only [Dρ_eq, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [D.shift_Gh_Jhat t t 0 x, zero_smul, add_zero]
    have hEG : ∀ x, D.Gh (mode (W.Y (D.om S)) 1 x) = mode (W.Y (D.om S)) 1 (D.Gh x) := fun x => by
      rw [D.shift_Gh (u := D.om S) (δ := 0) hS.om_even (by rw [hS.Gh_om, zero_smul]) 1 x,
        zero_smul, add_zero]
    obtain ⟨y₂, ⟨hy₂, hg₂⟩, hd₂, hQ₂⟩ := exists_preimage_of_eigenvalue (T := D.Dρ) (T' := D.Dρ)
      (A := D.Q 0) (K := D.hatSpan ⊓ LinearMap.ker D.Gh) hDQ
      (fun x hx => ⟨D.Dρ_mem_hatSpan hx.1, LinearMap.mem_ker.mpr (by
        rw [← hDG, LinearMap.mem_ker.mp hx.2, map_zero])⟩)
      ⟨hy₁, LinearMap.mem_ker.mpr hg₁⟩ (hatSpan_le_depth hy₁) (d := d)
      (by rw [hQ₁, hQy, hu.2.2.1])
    obtain ⟨y₃, hy₃, hQ₃⟩ := exists_preimage_of_eigenvalues (T := mode (W.Y (D.om S)) 1)
      (T' := mode (W.Y (D.om S)) 1) (A := D.Q 0) (s := Set.Iio (h + 1))
      (K := D.hatSpan ⊓ LinearMap.ker D.Gh ⊓ End.eigenspace D.Dρ (d : ℂ))
      (fun x => (hS.Q_om_mode _ x).symm)
      (fun x hx => ⟨⟨hS.om_mem_hatSpan hx.1.1, LinearMap.mem_ker.mpr (by
        rw [hEG, LinearMap.mem_ker.mp hx.1.2, map_zero])⟩,
          End.mem_eigenspace_iff.mpr (by
            rw [hS.om_Dρ, End.mem_eigenspace_iff.mp hx.2, map_smul])⟩)
      ⟨⟨hy₂, hg₂⟩, End.mem_eigenspace_iff.mpr hd₂⟩ (hS.hatSpan_le_weight hy₂)
      (by rw [hQ₂, hQ₁, hQy]; exact hE)
    have hy₃' : y₃ ∈ D.hatSpan ⊓ LinearMap.ker D.Gh ⊓ End.eigenspace D.Dρ (d : ℂ) :=
      (iSup₂_le fun j _ => inf_le_left : _ ≤ D.hatSpan ⊓ LinearMap.ker D.Gh ⊓
        End.eigenspace D.Dρ (d : ℂ)) hy₃
    have hv : y₃ ∈ D.hatSpan := hy₃'.1.1
    have hg : D.Gh y₃ = 0 := LinearMap.mem_ker.mp hy₃'.1.2
    have hdep : D.Dρ y₃ = (d : ℂ) • y₃ := End.mem_eigenspace_iff.mp hy₃'.2
    have hQ : D.Q 0 y₃ = u := by rw [hQ₃, hQ₂, hQ₁, hQy]
    -- the remainder has greater depth and smaller energies
    have hu' : -D.Pt 1 f y₃ ∈ D.oneClosed (d + 1) := by
      refine Submodule.neg_mem _ ⟨Pt_mem_hatSpan hF 1 f hv, ?_, ?_, ?_⟩
      · rw [shift_Gh_Pt 1 f y₃, hg, map_zero, zero_add, one_smul]
      · rw [(D.shift_Pt 1 f).apply_eigen hdep, Nat.cast_add, Nat.cast_one]
      · rw [Q_zero_Pt, hQ, hP, neg_zero]
    obtain ⟨w, hw, hgw, hQw, hmw⟩ := ih (d + 1) (Nat.succ_ne_zero d) hu'
      (fun i i' hi => D.lam_eq_zero_of_eigen hF hi hu'.1 (δ := ((d + 1 : ℕ) : ℂ))
        (by exact_mod_cast fun h => hd (Nat.succ_injective h)) hu'.2.2.1)
      (by rw [map_neg, Pt_sq, neg_zero])
      (Submodule.neg_mem _ (hS.Pt_energy hF 1 f ((iSup₂_le fun j hj => le_iSup₂_of_le j hj
        (inf_le_inf_right _ (inf_le_left.trans inf_le_left)) :
          (⨆ j ∈ Set.Iio (h + 1), D.hatSpan ⊓ LinearMap.ker D.Gh ⊓ End.eigenspace D.Dρ (d : ℂ) ⊓
            End.eigenspace (mode (W.Y (D.om S)) 1) (j : ℂ)) ≤ _) hy₃)))
    refine ⟨y₃ + w, Submodule.add_mem _ hv hw, by rw [map_add, hg, hgw, add_zero], ?_, ?_⟩
    · rw [map_add, hQw, Qt, LinearMap.add_apply, hQ, add_neg_cancel_right]
    · rw [map_add, hmw, add_zero]
      exact D.miura_eq_zero_of_eigen hF hv (by exact_mod_cast hd) hdep

/-- **The polynomials killed by the shifted screening operators are Miura images of closed vectors**
of the complex with the shifted character, at an irrational level. -/
theorem Stress.exists_closed_of_degenerate (hS : D.Stress S) (hF : D.Free) (hN : N ≠ 0)
    (hirr : ∀ q : ℚ, ℓ ≠ q) {ν : Fin N → ℤ} {f : Fin N → ℕ}
    (hf : ∀ r s : Fin N, s.val = r.val + 1 → (f r : ℤ) = ν (Fin.rev s) - ν (Fin.rev r))
    {P : FockN N} (hP : P ∈ degenerate (ℓ + N - 1) ν) :
    ∃ y ∈ D.hatSpan, D.Gh y = 0 ∧ D.Qt 1 f y = 0 ∧ D.miura hF y = P := by
  have hκ : ℓ + N ≠ 0 := fun h => hirr (-(N : ℚ)) (by push_cast; linear_combination h)
  -- the vector `P(Ĵ)|0⟩`
  have hv : D.diagOp P W.vacuum ∈ D.hatSpan := diagOp_mem_hatSpan hF P D.vacuum_mem_hatSpan
  have hm : D.miura hF (D.diagOp P W.vacuum) = P := by
    rw [miura_diagOp hF P D.vacuum_mem_hatSpan, D.miura_vacuum hF, mul_one,
      retractN_eq_self N hN ((mem_degenerate _).mp hP).1]
  have hcomm : ∀ {A : End ℂ M}, (∀ (t : Fin N) (n : ℤ) (x : M), A (mode (W.Y (D.Jhat t t)) n x) =
      mode (W.Y (D.Jhat t t)) n (A x)) → A W.vacuum = 0 → A (D.diagOp P W.vacuum) = 0 :=
    fun hA h0 => by rw [commute_diagOp (fun p x => hA _ _ x), h0, map_zero]
  have hg : D.Gh (D.diagOp P W.vacuum) = 0 := hcomm (fun t n x => by
    rw [D.shift_Gh_Jhat t t n x, zero_smul, add_zero]) D.Gh_vacuum
  have hd : D.Dρ (D.diagOp P W.vacuum) = 0 := hcomm (Dρ_comm_diag) D.Dρ_vacuum
  have hQ : D.Q 0 (D.diagOp P W.vacuum) = 0 := hcomm D.Q_zero_comm_diag (D.Q_vacuum 0)
  have hu : D.Pt 1 f (D.diagOp P W.vacuum) ∈ D.oneClosed 1 := by
    refine ⟨Pt_mem_hatSpan hF 1 f hv, ?_, ?_, ?_⟩
    · rw [shift_Gh_Pt 1 f, hg, map_zero, zero_add, one_smul]
    · rw [D.shift_Pt 1 f, hd, map_zero, zero_add, Nat.cast_one]
    · rw [Q_zero_Pt, hQ, map_zero, neg_zero]
  have hlam : ∀ i i' : Fin N, i'.val = i.val + 1 →
      D.lam hF i i' (D.Pt 1 f (D.diagOp P W.vacuum)) = 0 := fun i i' hi => by
    have h1 := ((mem_degenerate _).mp hP).2 (Fin.rev i') (Fin.rev i) (by
      rw [Fin.val_rev, Fin.val_rev]
      omega)
    rw [lam_Pt hF f hi hv, hm]
    rwa [← scrCharge_rev, Fin.rev_rev, Fin.rev_rev, ← hf i i' hi,
      show ℓ + N - 1 + 1 = ℓ + N by ring] at h1
  obtain ⟨h, hE⟩ : ∃ h : ℕ, D.Pt 1 f (D.diagOp P W.vacuum) ∈
      ⨆ j ∈ Set.Iio h, End.eigenspace (mode (W.Y (D.om S)) 1) (j : ℂ) := by
    obtain ⟨B, g, -, hg, -, h⟩ := exists_sum_range (fun x hx => hS.om_mem_hatSpan hx) hu.1
      (hS.hatSpan_le_weight hu.1)
    exact ⟨B, h ▸ Submodule.sum_mem _ fun j hj => Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (Finset.mem_range.mp hj) (End.mem_eigenspace_iff.mpr (hg j)))⟩
  obtain ⟨w, hw, hgw, hQw, hmw⟩ := hS.exists_lift hF hκ hirr f h 1 one_ne_zero hu hlam
    (D.Pt_sq 1 f _) hE
  refine ⟨D.diagOp P W.vacuum - w, Submodule.sub_mem _ hv hw, by rw [map_sub, hg, hgw, sub_zero],
    ?_, by rw [map_sub, hm, hmw, sub_zero]⟩
  rw [map_sub, hQw, Qt, LinearMap.add_apply, hQ, zero_add, sub_self]

end Data

end

end VOA.DSSln
