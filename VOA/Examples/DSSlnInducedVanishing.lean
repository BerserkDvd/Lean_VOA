/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.DepthFiltration
import VOA.Examples.DSSlnInducedAction
import VOA.Examples.DSSlnInducedGradings

/-!
# The complex of an induced module: concentration and character

Let `I` be an induced module of the complex of `𝔰𝔩_N` with a finite-dimensional bottom `E`
(`Examples.DSSlnInduced`), let the complex be freely generated with a stress tensor for the
currents, and consider the differential `Q = Q₀ + P` of the principal character shifted by the modes
`σ_r` (`Data.Qt`).  Let `b_j` be a weight basis of the bottom (`Induced.WeightBasis`).

* **The cohomology of the complex is concentrated in ghost number zero**
  (`Induced.WeightBasis.concentrated`).
* **The reduction has a homogeneous basis** labelled by the vectors `b_j` and the monomials `ζ` in
  the letters that are not paired by `P` (`Induced.WeightBasis.exists_closed_basis`).  Its degree is
  `e₀ + c₁ + ε_j + deg ζ`, for the energy plus the weight of the coweight `m`,
  `m_{t+1} − m_t = σ_t + 1`.  So the eigenspaces of this grading are finite-dimensional, and their
  dimensions are the numbers of pairs `(j, ζ)` (`Induced.WeightBasis.finrank_closed`,
  `Induced.WeightBasis.character`).

There is no condition on the level except those of the hypotheses.

## The proof

By the first elimination (`Examples.DSSlnInducedCohomology`) it is enough to consider the hatted
span.  There `Q₀` preserves the depth and `P` raises it by one.  The cohomology of `P` is that on
the complex of the algebra (`Examples.DSSlnShiftedKernel`), tensored with the bottom
(`Induced.WeightBasis.exists_PtX`, `Induced.WeightBasis.mem_span_kernel`).  The statements follow by
the argument of the component of highest depth (`Core.DepthFiltration`).

## Main declarations

* `Data.Stress.shift_flowDeg_Qt`, `Induced.Gh_mem_hatX`, `Induced.hatX_le_Gh`.
* `Induced.WeightBasis.exists_PtX`, `Induced.WeightBasis.exists_QtX`, `Induced.Concentrated`,
  **`Induced.WeightBasis.concentrated`**.
* `Induced.WeightBasis.mem_span_kernel`, `Induced.WeightBasis.exists_lift`,
  **`Induced.WeightBasis.exists_closed_basis`**, `Induced.WeightBasis.finrank_closed`.
* `Induced.degX`, `Induced.WeightBasis.eigenspace_degX`, **`Induced.WeightBasis.character`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc DepthFiltration
open Module (End finrank)
open scoped TensorProduct
open Finset (range)

noncomputable section

/-! ## §1  The gradings on the complex of the algebra -/

theorem Shift.sub_const {M : Type*} [AddCommGroup M] [Module ℂ M] {A T : End ℂ M} {s : ℂ}
    (h : Shift A T s) (a : ℂ) : Shift (A - a • 1) T s := fun x => by
  have h1 := h x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, h1]
  abel

section Algebra

variable {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D : Data W N ℓ} {S : M}

theorem Data.Stress.shift_flowDeg_Q_zero (hS : D.Stress S) (σ : Fin N → ℕ) :
    Shift (D.flowDeg σ S) (D.Q 0) 0 := fun x => by
  rw [zero_smul, add_zero, Data.flowDeg, LinearMap.add_apply, LinearMap.add_apply, map_add,
    hS.Q_om_mode, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, D.Q_zero_comm_diag]

/-- **The differential with a shifted character preserves the energy plus the weight.** -/
theorem Data.Stress.shift_flowDeg_Qt (hS : D.Stress S) (σ : Fin N → ℕ) :
    Shift (D.flowDeg σ S) (D.Qt 1 σ) 0 :=
  (hS.shift_flowDeg_Q_zero σ).add (hS.shift_flowDeg_Pt σ)

/-- An operator that is shifted by the letters preserves the span of the hatted monomials, which is
spanned by its eigenvectors. -/
theorem Data.hatSpan_of_shift (hF : D.Free) {T : End ℂ M} {δ : Sp N × ℕ → ℕ}
    (h : ∀ x, Shift T (op W D.gen₃ x) (δ x : ℂ)) (h0 : T W.vacuum = 0) :
    (∀ v ∈ D.hatSpan, T v ∈ D.hatSpan) ∧
      D.hatSpan ≤ ⨆ d : ℕ, End.eigenspace T (d : ℂ) := by
  have key : ∀ v ∈ D.hatSpan, v ∈ D.hatSpan ∧ T v ∈ D.hatSpan ∧
      v ∈ ⨆ d : ℕ, End.eigenspace T (d : ℂ) := fun v hv => by
    refine Submodule.span_induction (p := fun v _ => v ∈ D.hatSpan ∧ T v ∈ D.hatSpan ∧
      v ∈ ⨆ d : ℕ, End.eigenspace T (d : ℂ)) ?_ ?_ ?_ ?_
      (D.mem_span_shState (fun _ => 0) hF.trace hv)
    · rintro _ ⟨p, rfl⟩
      have h1 := D.eigen_shState (f := fun _ => 0) h h0 p
      have h2 := D.shState_mem (fun _ => 0) hF p
      exact ⟨h2, by rw [h1]; exact Submodule.smul_mem _ _ h2,
        Submodule.mem_iSup_of_mem _ (End.mem_eigenspace_iff.mpr h1)⟩
    · exact ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _,
        Submodule.zero_mem _⟩
    · rintro x y _ _ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
      exact ⟨Submodule.add_mem _ h1 h4, by rw [map_add]; exact Submodule.add_mem _ h2 h5,
        Submodule.add_mem _ h3 h6⟩
    · rintro c x _ ⟨h1, h2, h3⟩
      exact ⟨Submodule.smul_mem _ _ h1, by rw [map_smul]; exact Submodule.smul_mem _ _ h2,
        Submodule.smul_mem _ _ h3⟩
  exact ⟨fun v hv => (key v hv).2.1, fun v hv => (key v hv).2.2⟩

end Algebra

/-! ## §2  The gradings on the hatted span of the module -/

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E) {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {σ : Fin N → ℕ} {S₀ : M₀}
  {e₀ c₀ c₁ : ℂ} {δ ε : J → ℕ}

theorem Gh_mem_hatX {y : M} (hy : y ∈ I.hatX) : D.Gh y ∈ I.hatX := by
  refine Submodule.iSup_induction _ (motive := fun y => D.Gh y ∈ I.hatX) hy (fun f x hx => ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    fun a c ha hc => by rw [map_add]; exact Submodule.add_mem _ ha hc
  obtain ⟨v, hv, rfl⟩ := hx
  rw [I.Gh_R]
  refine I.R_mem_hatX f (Submodule.iSup_induction _ (motive := fun v => D₀.Gh v ∈ D₀.hatSpan)
    (D₀.hatSpan_le_ghost hv) (fun g x hx => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
  rw [End.mem_eigenspace_iff.mp hx.2]
  exact Submodule.smul_mem _ _ hx.1

theorem hatX_le_Gh : I.hatX ≤ ⨆ g : ℕ, End.eigenspace D.Gh (g : ℂ) :=
  I.hatX_le_ghost.trans (iSup_mono fun _ => inf_le_right)

/-- An operator on the module that acts through an operator on the algebra, shifted by natural
numbers on the vectors of the basis of the bottom: it preserves the hatted span, which is spanned by
its eigenvectors. -/
theorem hatX_of_shift (b : Module.Basis J ℂ E) {T : End ℂ M} {T₀ : End ℂ M₀} {n : J → ℕ}
    (hT : ∀ j, ∀ x ∈ D₀.hatSpan, T (I.R (b j) x) = I.R (b j) ((T₀ + (n j : ℂ) • 1) x))
    (h₀ : ∀ x ∈ D₀.hatSpan, T₀ x ∈ D₀.hatSpan)
    (hsup : D₀.hatSpan ≤ ⨆ d : ℕ, End.eigenspace T₀ (d : ℂ)) :
    (∀ y ∈ I.hatX, T y ∈ I.hatX) ∧ I.hatX ≤ ⨆ d : ℕ, End.eigenspace T (d : ℂ) := by
  cases nonempty_fintype J
  constructor
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := I.exists_components b hy
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [hT j _ (hv j)]
    refine I.R_mem_hatX _ (Submodule.add_mem _ (h₀ _ (hv j)) ?_)
    rw [LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.smul_mem _ _ (hv j)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := I.exists_components b hy
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨t, g, hg, hsum⟩ := GradedCount.exists_sum (hsup (hv j))
    have h1 := GradedCount.mem_of_sum_mem (c := fun d : ℕ => (d : ℂ)) Nat.cast_injective h₀ t g
      (fun d _ => End.mem_eigenspace_iff.mp (hg d)) (by rw [hsum]; exact hv j)
    rw [← hsum, map_sum]
    refine Submodule.sum_mem _ fun d hd => Submodule.mem_iSup_of_mem (d + n j) ?_
    rw [End.mem_eigenspace_iff, hT j _ (h1 d hd), LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, End.mem_eigenspace_iff.mp (hg d), ← add_smul, map_smul]
    push_cast
    rfl

namespace WeightBasis

variable {I} (H : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) (hF : D₀.Free) (hS : D₀.Stress S₀)

include H hF

theorem depth_hatX : (∀ y ∈ I.hatX, (D.Dρ - c₀ • 1) y ∈ I.hatX) ∧
    I.hatX ≤ ⨆ d : ℕ, End.eigenspace (D.Dρ - c₀ • 1) (d : ℂ) := by
  have h := D₀.hatSpan_of_shift hF (T := D₀.Dρ) (fun x => D₀.shift_gen₃ x.1 _) D₀.Dρ_vacuum
  exact I.hatX_of_shift b (fun j x hx => H.Dρ_R j hx) h.1 h.2

include hS

theorem flow_hatX : (∀ y ∈ I.hatX, (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) y ∈ I.hatX) ∧
    I.hatX ≤ ⨆ d : ℕ, End.eigenspace (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) (d : ℂ) := by
  have h := D₀.hatSpan_of_shift hF (T := D₀.flowDeg σ S₀) (hS.shift_flowDeg_op σ)
    (D₀.flowDeg_vacuum σ S₀)
  exact I.hatX_of_shift b (fun j x hx => H.flowDeg_R hF hS j hx) h.1 h.2

/-! ## §3  The part of the differential of the character -/

/-- **The complex of the part of the character is exact in nonzero ghost number** on the hatted span
of the module. -/
theorem exists_PtX {z : M} (hz : z ∈ I.hatX) {g : ℂ} (hg : g ≠ 0) (hgz : D.Gh z = g • z) {d : ℂ}
    (hdz : (D.Dρ - c₀ • 1) z = d • z) (hP : D.Pt 1 σ z = 0) :
    ∃ y ∈ I.hatX, D.Pt 1 σ y = z ∧ D.Gh y = (g - 1) • y ∧ (D.Dρ - c₀ • 1) y = (d - 1) • y ∧
      ∀ e : ℂ, (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) z = e • z →
        (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) y = e • y := by
  cases nonempty_fintype J
  obtain ⟨v, hv, hsum⟩ := I.exists_components b hz
  have hG : ∀ j, D₀.Gh (v j) = g • v j := fun j => by
    have h := I.components_killed b (T := D.Gh - g • 1) (T₀ := fun _ => D₀.Gh - g • 1)
      (fun j x _ => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        I.Gh_R, map_sub, map_smul]) hv
      (by rw [hsum, LinearMap.sub_apply, hgz, LinearMap.smul_apply, Module.End.one_apply,
        sub_self]) j
    rwa [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h
  have hD : ∀ j, D₀.Dρ (v j) = (d - δ j) • v j := fun j => by
    have h := I.components_killed b (T := D.Dρ - c₀ • 1 - d • 1)
      (T₀ := fun j => D₀.Dρ + (δ j : ℂ) • 1 - d • 1)
      (fun j x hx => by
        rw [LinearMap.sub_apply, H.Dρ_R j hx, LinearMap.smul_apply, Module.End.one_apply,
          LinearMap.sub_apply, map_sub, LinearMap.smul_apply, Module.End.one_apply, map_smul]) hv
      (by rw [hsum, LinearMap.sub_apply, hdz, LinearMap.smul_apply, Module.End.one_apply,
        sub_self]) j
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply] at h
    rw [sub_smul, eq_sub_iff_add_eq]
    exact sub_eq_zero.mp h
  have hPv : ∀ j, D₀.Pt 1 σ (v j) = 0 := fun j =>
    I.components_killed b (T := D.Pt 1 σ) (T₀ := fun _ => D₀.Pt 1 σ) (fun j x _ => I.Pt_R σ _ x) hv
      (by rw [hsum, hP]) j
  choose y hy hyP hyG hyD hyE using fun j => D₀.exists_Pt σ hF hS (hv j) hg (hG j) (hD j) (hPv j)
  refine ⟨∑ j, I.R (b j) (y j), Submodule.sum_mem _ fun j _ => I.R_mem_hatX _ (hy j), ?_, ?_, ?_,
    fun e he => ?_⟩
  · rw [map_sum, ← hsum]
    exact Finset.sum_congr rfl fun j _ => by rw [I.Pt_R, hyP]
  · rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [I.Gh_R, hyG, map_smul]
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H.Dρ_R j (hy j), LinearMap.add_apply, hyD, LinearMap.smul_apply, Module.End.one_apply,
      ← add_smul, map_smul]
    congr 1
    ring
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := I.components_killed b (T := D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1 - e • 1)
      (T₀ := fun j => D₀.flowDeg σ S₀ + (ε j : ℂ) • 1 - e • 1)
      (fun j x hx => by
        rw [LinearMap.sub_apply, H.flowDeg_R hF hS j hx, LinearMap.smul_apply,
          Module.End.one_apply, LinearMap.sub_apply, map_sub, LinearMap.smul_apply,
          Module.End.one_apply, map_smul]) hv
      (by rw [hsum, LinearMap.sub_apply, he, LinearMap.smul_apply, Module.End.one_apply,
        sub_self]) j
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply] at h
    have h1 := hyE j (e - ε j) (by
      rw [sub_smul, eq_sub_iff_add_eq]
      exact sub_eq_zero.mp h)
    rw [H.flowDeg_R hF hS j (hy j), LinearMap.add_apply, h1, LinearMap.smul_apply,
      Module.End.one_apply, ← add_smul, map_smul]
    congr 1
    ring

/-! ## §4  Exactness in nonzero ghost number -/

omit hF hS H [Finite J] in
theorem comm_Q_zero (x : M) : (D.Dρ - c₀ • 1) (D.Q 0 x) = D.Q 0 ((D.Dρ - c₀ • 1) x) := by
  have h := D.shift_Q_zero.sub_const c₀ x
  rwa [zero_smul, add_zero] at h

omit hF hS H [Finite J] in
theorem comm_Pt (x : M) :
    (D.Dρ - c₀ • 1) (D.Pt 1 σ x) = D.Pt 1 σ ((D.Dρ - c₀ • 1) x) + D.Pt 1 σ x := by
  have h := (D.shift_Pt 1 σ).sub_const c₀ x
  rwa [one_smul] at h

omit hF hS H [Finite J] in
theorem Gh_Q_zero {g : ℂ} {x : M} (hx : D.Gh x = (g - 1) • x) : D.Gh (D.Q 0 x) = g • D.Q 0 x := by
  have h := (D.shift_Gh_Qt 0 fun _ => 0).apply_eigen hx
  rwa [D.Qt_zero_char, sub_add_cancel] at h

omit hS in
/-- The depths on the hatted span are not negative. -/
theorem depth_neg {y : M} (hy : y ∈ I.hatX) (h : (D.Dρ - c₀ • 1) y = (-1 : ℂ) • y) : y = 0 := by
  obtain ⟨B, hB⟩ := exists_mem_below (H.depth_hatX hF).1 hy ((H.depth_hatX hF).2 hy)
  have hind := (End.eigenspaces_iSupIndep (D.Dρ - c₀ • 1)).comp (Int.cast_injective (α := ℂ))
  refine Submodule.disjoint_def.mp (hind (-1)) y (End.mem_eigenspace_iff.mpr (by
    rw [h, Int.cast_neg, Int.cast_one])) ?_
  refine (iSup₂_le fun d _ => ?_ : below (D.Dρ - c₀ • 1) I.hatX B ≤ _) hB
  refine le_iSup₂_of_le (d : ℤ) (by omega) ?_
  rw [Function.comp_apply, Int.cast_natCast]
  exact inf_le_right

/-- **Exactness on the hatted span** in nonzero ghost number. -/
theorem exists_QtX {z : M} (hz : z ∈ I.hatX) {g : ℂ} (hg : g ≠ 0) (hgz : D.Gh z = g • z)
    (hQ : D.Qt 1 σ z = 0) : ∃ y ∈ I.hatX, D.Qt 1 σ y = z ∧ D.Gh y = (g - 1) • y := by
  have hstab : ∀ x ∈ I.hatX ⊓ End.eigenspace D.Gh g,
      (D.Dρ - c₀ • 1) x ∈ I.hatX ⊓ End.eigenspace D.Gh g := fun x hx =>
    ⟨(H.depth_hatX hF).1 x hx.1, End.mem_eigenspace_iff.mpr (by
      have h := (D.shift_Gh (u := D.hρ) (δ := 0) D.hρ_even (by
        rw [hρ, map_sum, Finset.sum_eq_zero fun t _ => ?_, zero_smul]
        rw [map_smul, D.Gh_Jhat, zero_smul, smul_zero]) 0) x
      rw [zero_smul, add_zero] at h
      change D.Gh (D.Dρ x) = D.Dρ (D.Gh x) at h
      rw [LinearMap.sub_apply, map_sub, h, LinearMap.smul_apply, Module.End.one_apply, map_smul,
        End.mem_eigenspace_iff.mp hx.2, map_smul, smul_sub, smul_comm c₀])⟩
  have hz' : z ∈ I.hatX ⊓ End.eigenspace D.Gh g := ⟨hz, End.mem_eigenspace_iff.mpr hgz⟩
  obtain ⟨B, hB⟩ := exists_mem_below hstab hz' ((H.depth_hatX hF).2 hz)
  obtain ⟨y, hy, h⟩ := exists_preimage (U := I.hatX ⊓ End.eigenspace D.Gh g)
    (U' := I.hatX ⊓ End.eigenspace D.Gh (g - 1)) (Q₀ := D.Q 0) (P := D.Pt 1 σ)
    (A := D.Dρ - c₀ • 1) comm_Q_zero comm_Pt
    (fun y hy => ⟨I.Q_zero_mem_hatX hF hy.1, End.mem_eigenspace_iff.mpr
      (Gh_Q_zero (End.mem_eigenspace_iff.mp hy.2))⟩)
    (fun d u hu hAu hPu => by
      obtain ⟨y, hy, h1, h2, h3, -⟩ := H.exists_PtX hF hS hu.1 hg (End.mem_eigenspace_iff.mp hu.2)
        hAu hPu
      exact ⟨y, ⟨hy, End.mem_eigenspace_iff.mpr h2⟩, h1, h3⟩)
    (fun y hy h => H.depth_neg hF hy.1 h) (LinearMap.congr_fun (D.Qt_sq 1 σ)) B z hB hQ
  have hy' := below_le _ hy
  exact ⟨y, hy'.1, h, End.mem_eigenspace_iff.mp hy'.2⟩

/-- A closed vector of the hatted span is a closed vector of ghost number zero plus an exact
vector. -/
theorem exists_zero_part {w : M} (hw : w ∈ I.hatX) (hQ : D.Qt 1 σ w = 0) :
    ∃ w₀ ∈ I.hatX, D.Gh w₀ = 0 ∧ ∃ x ∈ I.hatX, w = w₀ + D.Qt 1 σ x := by
  obtain ⟨B, hB⟩ := exists_mem_below (A := D.Gh) (fun _ h => I.Gh_mem_hatX h) hw (I.hatX_le_Gh hw)
  clear hw
  have hsq := LinearMap.congr_fun (D.Qt_sq 1 σ)
  induction B generalizing w with
  | zero =>
    rw [below_zero, Submodule.mem_bot] at hB
    exact ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, by
      rw [hB, map_zero, add_zero]⟩
  | succ B ih =>
    rw [below_succ] at hB
    obtain ⟨w', hw', u, hu, rfl⟩ := Submodule.mem_sup.mp hB
    have hGu : D.Gh u = (B : ℂ) • u := End.mem_eigenspace_iff.mp hu.2
    have hQu : D.Qt 1 σ u = 0 := top_killed (A := D.Gh) (Q₀ := 0) (P := D.Qt 1 σ)
      (fun x => by simp) (fun x => by
        have h := D.shift_Gh_Qt 1 σ x
        rwa [one_smul] at h) (below_le_top B hw') hGu (by rw [zero_add]; exact hQ)
    cases B with
    | zero =>
      rw [below_zero, Submodule.mem_bot] at hw'
      refine ⟨u, hu.1, by rw [hGu, Nat.cast_zero, zero_smul], 0, Submodule.zero_mem _, ?_⟩
      rw [hw', map_zero, zero_add, add_zero]
    | succ B =>
      obtain ⟨x, hx, hxu, -⟩ := H.exists_QtX hF hS hu.1 (Nat.cast_ne_zero.mpr
        B.succ_ne_zero) hGu hQu
      obtain ⟨w₀, hw₀, hg₀, x', hx', h⟩ := ih (w := w') (by rwa [map_add, hQu, add_zero] at hQ) hw'
      refine ⟨w₀, hw₀, hg₀, x' + x, Submodule.add_mem _ hx' hx, ?_⟩
      rw [map_add, hxu, h, add_assoc]

/-- **Exactness of the complex in nonzero ghost number**: every closed vector of the complex of a
ghost number `g ≠ 0` is exact. -/
theorem exact_of_ghost_ne_zero {z : M} (hz : z ∈ I.space) (hQ : D.Qt 1 σ z = 0) {g : ℂ} (hg : g ≠ 0)
    (hgz : D.Gh z = g • z) : ∃ y ∈ I.space, D.Qt 1 σ y = z := by
  obtain ⟨w, hw, hQw, y, hy, h⟩ := closed_decomp (I.hypX b hF σ)
    (z := z) (by rw [I.total_hatVec b hF σ]; exact hz) hQ
  rw [I.inert_hatVec b] at hw
  rw [I.total_hatVec b hF σ] at hy
  obtain ⟨w₀, -, hg₀, x, hx, h2⟩ := H.exists_zero_part hF hS hw hQw
  have hy' : y + x ∈ I.space := Submodule.add_mem _ hy (I.hatX_le_space hx)
  have h3 : z - w₀ = D.Qt 1 σ (y + x) := by
    rw [map_add, ← h, h2]
    abel
  have h5 := congrArg D.Gh h3
  rw [map_sub, hgz, hg₀, sub_zero, D.shift_Gh_Qt 1 σ, one_smul, ← map_add] at h5
  refine ⟨g⁻¹ • (D.Gh (y + x) + (y + x)), Submodule.smul_mem _ _
    (Submodule.add_mem _ (I.Gh_mem_space hy') hy'), ?_⟩
  rw [map_smul, ← h5, smul_smul, inv_mul_cancel₀ hg, one_smul]

omit [Finite J] H hF hS in
variable (I σ) in
/-- **The cohomology of the complex is concentrated in ghost number zero**: every closed vector of
the complex of a ghost number `g ≠ 0` is exact. -/
def _root_.VOA.DSSln.Data.Induced.Concentrated : Prop :=
  ∀ v ∈ I.space, D.Qt 1 σ v = 0 → ∀ g : ℂ, g ≠ 0 → D.Gh v = g • v →
    ∃ y ∈ I.space, D.Qt 1 σ y = v

/-- **The cohomology of the complex of an induced module is concentrated in ghost number zero**, for
every shift of the character. -/
theorem concentrated : I.Concentrated σ := fun _ hv hQ _ hg hgv =>
  H.exact_of_ghost_ne_zero hF hS hv hQ hg hgv

/-! ## §5  A basis of closed vectors -/

omit H hS hF in
/-- The number `ε_j + deg ζ` for a vector of the basis of the bottom and a monomial in the letters
that are not paired. -/
def _root_.VOA.DSSln.closedDeg (σ : Fin N → ℕ) (ε : J → ℕ) (p : J × (KerSlot σ →₀ ℕ)) : ℕ :=
  ε p.1 + kerDeg σ 2 p.2

omit hS in
theorem depth_mem_hatX_Gh {x : M} (hx : x ∈ I.hatX ⊓ End.eigenspace D.Gh 0) :
    (D.Dρ - c₀ • 1) x ∈ I.hatX ⊓ End.eigenspace D.Gh 0 :=
  ⟨(H.depth_hatX hF).1 x hx.1, End.mem_eigenspace_iff.mpr (by
    have h1 : D.Gh x = 0 := by rw [End.mem_eigenspace_iff.mp hx.2, zero_smul]
    have h := (D.shift_Gh (u := D.hρ) (δ := 0) D.hρ_even (by
      rw [hρ, map_sum, Finset.sum_eq_zero fun t _ => ?_, zero_smul]
      rw [map_smul, D.Gh_Jhat, zero_smul, smul_zero]) 0) x
    rw [zero_smul, add_zero, h1, map_zero] at h
    rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, Module.End.one_apply, map_smul, h1,
      smul_zero, sub_zero, zero_smul]
    exact h)⟩

omit H hF hS in
/-- **The kernel of the part of the character** on the vectors of ghost number zero of the hatted
span of the module is spanned by the vectors `R (b_j) u_ζ`, for vectors `u_ζ` that span the kernel
on the algebra. -/
theorem mem_span_kernel {Y : Type*} {u : Y → M₀} (hspan : ∀ z ∈ D₀.hatSpan, D₀.Pt 1 σ z = 0 →
    D₀.Gh z = 0 → z ∈ Submodule.span ℂ (Set.range u)) {x : M} (hx : x ∈ I.hatX)
    (hP : D.Pt 1 σ x = 0) (hG : D.Gh x = 0) :
    x ∈ Submodule.span ℂ (Set.range fun p : J × Y => I.R (b p.1) (u p.2)) := by
  cases nonempty_fintype J
  obtain ⟨v, hv, rfl⟩ := I.exists_components b hx
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 := I.components_killed b (T := D.Pt 1 σ) (T₀ := fun _ => D₀.Pt 1 σ)
    (fun j x _ => I.Pt_R σ _ x) hv hP j
  have h2 := I.components_killed b (T := D.Gh) (T₀ := fun _ => D₀.Gh)
    (fun j x _ => I.Gh_R _ x) hv hG j
  refine Submodule.span_induction (p := fun x _ => I.R (b j) x ∈ Submodule.span ℂ
    (Set.range fun p : J × Y => I.R (b p.1) (u p.2))) ?_ ?_ ?_ ?_ (hspan (v j) (hv j) h1 h2)
  · rintro _ ⟨ζ, rfl⟩
    exact Submodule.subset_span ⟨(j, ζ), rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- **Lifts to closed vectors.**  A vector `k` of the hatted span of ghost number zero that is
killed by the part of the character, of the depth `d` and of the degree `e`, is the part of highest
depth of a closed vector of the degree `e`. -/
theorem exists_lift {k : M} (hkX : k ∈ I.hatX) (hkG : D.Gh k = 0) (hkP : D.Pt 1 σ k = 0) {d : ℕ}
    (hkA : (D.Dρ - c₀ • 1) k = (d : ℂ) • k) {e : ℂ}
    (hkZ : (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) k = e • k) :
    ∃ s ∈ I.hatClosedX σ, (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) s = e • s ∧
      k - s ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) d := by
  let A : End ℂ M := D.Dρ - c₀ • 1
  let Z : End ℂ M := D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1
  have hZQ : ∀ {e : ℂ} {x : M}, Z x = e • x → Z (D.Q 0 x) = e • D.Q 0 x := fun {e x} hx => by
    have h := (((I.stress hS).shift_flowDeg_Q_zero σ).sub_const (e₀ + c₁)).apply_eigen hx
    rwa [add_zero] at h
  have hkG' : D.Gh k = (0 : ℂ) • k := by rw [hkG, zero_smul]
  have hlift : ∃ y ∈ below A (I.hatX ⊓ (End.eigenspace D.Gh 0 ⊓ End.eigenspace Z e)) d,
      D.Qt 1 σ (k - y) = 0 := by
    refine exists_closed_lift (Q₀ := D.Q 0) (P := D.Pt 1 σ)
      (U := I.hatX ⊓ (End.eigenspace D.Gh 1 ⊓ End.eigenspace Z e))
      (U' := I.hatX ⊓ (End.eigenspace D.Gh 0 ⊓ End.eigenspace Z e)) comm_Q_zero comm_Pt
      (fun y hy => ?_) (fun d u hu hAu hPu => ?_) (fun y hy h => H.depth_neg hF hy.1 h)
      (LinearMap.congr_fun (D.Qt_sq 1 σ))
      ⟨hkX, End.mem_eigenspace_iff.mpr hkG', End.mem_eigenspace_iff.mpr hkZ⟩ hkA hkP
    · refine ⟨I.Q_zero_mem_hatX hF hy.1, End.mem_eigenspace_iff.mpr (Gh_Q_zero ?_),
        End.mem_eigenspace_iff.mpr (hZQ (End.mem_eigenspace_iff.mp hy.2.2))⟩
      rw [sub_self]
      exact End.mem_eigenspace_iff.mp hy.2.1
    · obtain ⟨y, hy, h1, h2, h3, h4⟩ := H.exists_PtX hF hS hu.1 one_ne_zero
        (End.mem_eigenspace_iff.mp hu.2.1) hAu hPu
      rw [sub_self] at h2
      exact ⟨y, ⟨hy, End.mem_eigenspace_iff.mpr h2, End.mem_eigenspace_iff.mpr
        (h4 _ (End.mem_eigenspace_iff.mp hu.2.2))⟩, h1, h3⟩
  obtain ⟨y, hy, hyQ⟩ := hlift
  have hy' := below_le _ hy
  refine ⟨k - y, ⟨Submodule.sub_mem _ hkX hy'.1, LinearMap.mem_ker.mpr hyQ,
    LinearMap.mem_ker.mpr ?_⟩,
    ?_, ?_⟩
  · rw [map_sub, hkG', End.mem_eigenspace_iff.mp hy'.2.1, zero_smul, zero_smul, sub_zero]
  · change Z (k - y) = _
    rw [map_sub, show Z k = e • k from hkZ, End.mem_eigenspace_iff.mp hy'.2.2, smul_sub]
  · rw [sub_sub_cancel]
    exact (iSup₂_mono fun _ _ => inf_le_inf_right _ (inf_le_inf_left _ inf_le_left) :
      below A (I.hatX ⊓ (End.eigenspace D.Gh 0 ⊓ End.eigenspace Z e)) d ≤ _) hy

/-- **The reduction has a homogeneous basis** labelled by the vectors `b_j` of the bottom and the
monomials in the letters that are not paired by the shifted character. -/
theorem exists_closed_basis : ∃ s : J × (KerSlot σ →₀ ℕ) → M, LinearIndependent ℂ s ∧
    (∀ p, s p ∈ I.hatClosedX σ ∧ (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) (s p) =
      (closedDeg σ ε p : ℂ) • s p) ∧
    ∀ z ∈ I.hatClosedX σ, z ∈ Submodule.span ℂ (Set.range s) := by
  obtain ⟨u, hu, hu', hspan⟩ := D₀.exists_kernel_basis σ hF hS
  let A : End ℂ M := D.Dρ - c₀ • 1
  let Z : End ℂ M := D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1
  let k : J × (KerSlot σ →₀ ℕ) → M := fun p => I.R (b p.1) (u p.2)
  let d : J × (KerSlot σ →₀ ℕ) → ℕ := fun p => δ p.1 + kerDeg σ 1 p.2
  have hk : LinearIndependent ℂ k := I.R_li b hu
  have hkX : ∀ p, k p ∈ I.hatX := fun p => I.R_mem_hatX _ (hu' p.2).1
  have hkG : ∀ p, D.Gh (k p) = (0 : ℂ) • k p := fun p => by
    rw [zero_smul]
    change D.Gh (I.R (b p.1) (u p.2)) = 0
    rw [I.Gh_R, (hu' p.2).2.2.1, map_zero]
  have hkA : ∀ p, A (k p) = (d p : ℂ) • k p := fun p => by
    refine (H.Dρ_R p.1 (hu' p.2).1).trans ?_
    rw [LinearMap.add_apply, (hu' p.2).2.2.2.1, LinearMap.smul_apply, Module.End.one_apply,
      ← add_smul, map_smul]
    change _ • I.R (b p.1) (u p.2) = ((δ p.1 + kerDeg σ 1 p.2 : ℕ) : ℂ) • I.R (b p.1) (u p.2)
    push_cast
    rw [add_comm]
  have hkZ : ∀ p, Z (k p) = (closedDeg σ ε p : ℂ) • k p := fun p => by
    refine (H.flowDeg_R hF hS p.1 (hu' p.2).1).trans ?_
    rw [LinearMap.add_apply, (hu' p.2).2.2.2.2, LinearMap.smul_apply, Module.End.one_apply,
      ← add_smul, map_smul]
    change _ • I.R (b p.1) (u p.2) = ((ε p.1 + kerDeg σ 2 p.2 : ℕ) : ℂ) • I.R (b p.1) (u p.2)
    push_cast
    rw [add_comm]
  have hkP : ∀ p, D.Pt 1 σ (k p) = 0 := fun p => by
    change D.Pt 1 σ (I.R (b p.1) (u p.2)) = 0
    rw [I.Pt_R, (hu' p.2).2.1, map_zero]
  -- the lifts
  choose s hs hsZ hsub using fun p => H.exists_lift hF hS (hkX p)
    (by rw [hkG, zero_smul] : D.Gh (k p) = 0) (hkP p) (hkA p) (hkZ p)
  refine ⟨s, lifts_li hk hkA hsub, fun p => ⟨hs p, hsZ p⟩, fun z hz => ?_⟩
  have hz0 : z ∈ I.hatX ⊓ End.eigenspace D.Gh 0 := ⟨hz.1, End.mem_eigenspace_iff.mpr (by
    rw [zero_smul]
    exact hz.2.2)⟩
  obtain ⟨B, hB⟩ := exists_mem_below (fun x hx => H.depth_mem_hatX_Gh hF hx) hz0
    ((H.depth_hatX hF).2 hz.1)
  refine mem_span_lifts (Q₀ := D.Q 0) (P := D.Pt 1 σ) comm_Q_zero comm_Pt hk hkA
    (fun x hx hPx => ?_) hsub (fun p => (hs p).2.1) B z hB hz.2.1
  exact mem_span_kernel hspan hx.1 hPx (by rw [End.mem_eigenspace_iff.mp hx.2, zero_smul])

/-! ## §6  The dimensions -/

omit [Finite J] H hF hS in
theorem _root_.VOA.DSSln.flowWt_ker_pos (σ : Fin N → ℕ) (z : KerSlot σ) :
    (kerLetter σ z).2 + 1 ≤ flowWt σ (kerLetter σ z) := by
  rcases e : ofLex z with l | ν <;> simp only [kerLetter, e, flowWt] <;> omega

omit H hF hS in
/-- There are finitely many monomials of a given degree. -/
theorem _root_.VOA.DSSln.finite_closedDeg (σ : Fin N → ℕ) (ε : J → ℕ) (h : ℕ) :
    {p : J × (KerSlot σ →₀ ℕ) | closedDeg σ ε p = h}.Finite := by
  have h1 : ∀ m, {ζ : KerSlot σ →₀ ℕ | kerDeg σ 2 ζ = m}.Finite := fun m => by
    refine GradedFamilies.finite_weight (δ := fun z => flowWt σ (kerLetter σ z))
      (fun z => le_trans (Nat.le_add_left 1 _) (flowWt_ker_pos σ z)) (fun m => ?_) m
    refine Set.Finite.of_finite_image (f := kerLetter σ) ?_ (arranged σ).z_inj.injOn
    refine Set.Finite.subset (Set.Finite.prod (Set.finite_univ (α := Sp N)) (Set.finite_Iio m)) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    have h2 := flowWt_ker_pos σ z
    have h3 : flowWt σ (kerLetter σ z) ≤ m := hz
    simp only [Set.mem_Iio]
    omega
  refine Set.Finite.subset (Set.Finite.prod (Set.finite_univ (α := J))
    (Set.finite_iUnion fun m : Fin (h + 1) => h1 m)) ?_
  rintro ⟨j, ζ⟩ hp
  have hp' : ε j + kerDeg σ 2 ζ = h := hp
  exact ⟨Set.mem_univ _, Set.mem_iUnion.mpr ⟨⟨kerDeg σ 2 ζ, by omega⟩, rfl⟩⟩

/-- **The dimension of the space of the closed vectors of a given degree** of ghost number zero in
the hatted span is the number of pairs of a vector of the basis of the bottom and a monomial in the
letters that are not paired. -/
theorem finrank_closed (h : ℕ) :
    Module.Finite ℂ (I.hatClosedX σ ⊓ End.eigenspace (D.flowDeg σ (I.ι S₀)) (e₀ + c₁ + (h : ℂ)) :
      Submodule ℂ M) ∧
    finrank ℂ (I.hatClosedX σ ⊓ End.eigenspace (D.flowDeg σ (I.ι S₀)) (e₀ + c₁ + (h : ℂ)) :
      Submodule ℂ M) = Nat.card {p : J × (KerSlot σ →₀ ℕ) // closedDeg σ ε p = h} := by
  obtain ⟨s, hs, hs', hspan⟩ := H.exists_closed_basis hF hS
  have h1 := GradedFamilies.finrank_inf_eigenspace hs (fun p => (hs' p).2) (fun p => (hs' p).1)
    hspan h (finite_closedDeg σ ε h)
  have e : End.eigenspace (D.flowDeg σ (I.ι S₀)) (e₀ + c₁ + (h : ℂ)) =
      End.eigenspace (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) (h : ℂ) := by
    ext x
    rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_iff_eq_add, ← add_smul, add_comm (h : ℂ)]
  rwa [e]

end WeightBasis

/-! ## §7  The grading of the reduction -/

section Grading

variable (σ) (hF : D₀.Free) (hS : D₀.Stress S₀)

omit [Finite J] in
include hF in
theorem flowDeg_mem_space {y : M} (hy : y ∈ I.space) : D.flowDeg σ (I.ι S₀) y ∈ I.space := by
  have h1 : I.ι (D₀.om S₀) = D.om (I.ι S₀) := by
    have h2 : ∀ r s, I.ι (D₀.B r s (D₀.H.T (D₀.c r s))) = D.B r s (D.H.T (D.c r s)) := fun r s => by
      rw [B, I.ι_mode, I.ι_b, I.ι_T, I.ι_c]
    simp only [om, Gst, map_add, map_neg, map_sum, h2]
  rw [Data.flowDeg, LinearMap.add_apply, ← h1, LinearMap.sum_apply]
  refine Submodule.add_mem _ (I.mode_mem_space hF _ _ hy) (Submodule.sum_mem _ fun t _ => ?_)
  rw [LinearMap.smul_apply, ← I.ι_Jhat]
  exact Submodule.smul_mem _ _ (I.mode_mem_space hF _ _ hy)

omit [Finite J] in
include hS in
theorem flowDeg_Qt (y : M) :
    D.flowDeg σ (I.ι S₀) (D.Qt 1 σ y) = D.Qt 1 σ (D.flowDeg σ (I.ι S₀) y) := by
  have h := (I.stress hS).shift_flowDeg_Qt σ y
  rwa [zero_smul, add_zero] at h

omit [Finite J] in
include hF hS in
theorem flowDeg_mem_closedX {y : M} (hy : y ∈ I.closedX σ) :
    D.flowDeg σ (I.ι S₀) y ∈ I.closedX σ := by
  have h1 : D.Qt 1 σ y = 0 := hy.2.1
  have h2 : D.Gh y = 0 := hy.2.2
  exact ⟨I.flowDeg_mem_space σ hF hy.1, LinearMap.mem_ker.mpr (by
      rw [← I.flowDeg_Qt σ hS, h1, map_zero]),
    LinearMap.mem_ker.mpr (by rw [flowDeg_Gh σ (I.stress hS), h2, map_zero])⟩

omit [Finite J] in
/-- **The grading operator of the reduction**: the energy plus the weight of the coweight that the
differential preserves, on the classes. -/
def degX : End ℂ (I.CohX σ) :=
  Submodule.mapQ ((I.exactX σ).comap (I.closedX σ).subtype)
    ((I.exactX σ).comap (I.closedX σ).subtype)
    ((D.flowDeg σ (I.ι S₀)).restrict (p := I.closedX σ) (q := I.closedX σ)
      fun _ h => I.flowDeg_mem_closedX σ hF hS h)
    fun v hv => by
      obtain ⟨⟨y, hy, e⟩, -⟩ := hv
      have h2 : D.Gh (v : M) = 0 := v.2.2.2
      refine ⟨⟨D.flowDeg σ (I.ι S₀) y, I.flowDeg_mem_space σ hF hy, ?_⟩, LinearMap.mem_ker.mpr ?_⟩
      · rw [← I.flowDeg_Qt σ hS, e]
        rfl
      · change D.Gh (D.flowDeg σ (I.ι S₀) (v : M)) = 0
        rw [flowDeg_Gh σ (I.stress hS), h2, map_zero]

omit [Finite J] in
theorem degX_mk (v : I.closedX σ) : I.degX σ hF hS (I.cohMk σ v) =
    I.cohMk σ ⟨D.flowDeg σ (I.ι S₀) v, I.flowDeg_mem_closedX σ hF hS v.2⟩ := rfl

variable {σ} [FiniteDimensional ℂ E]

variable {I} in
/-- The eigenspaces of the grading operator, in terms of closed vectors. -/
theorem WeightBasis.eigenspace_degX (H : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) (a : ℂ) :
    End.eigenspace (I.degX σ hF hS) a =
      ((I.hatClosedX σ ⊓ End.eigenspace (D.flowDeg σ (I.ι S₀)) a).comap
        (I.hatClosedX σ).subtype).map (I.hatCohX σ hF).toLinearMap := by
  have hmem : ∀ v ∈ I.hatClosedX σ, D.flowDeg σ (I.ι S₀) v ∈ I.hatClosedX σ := fun v hv => by
    have h1 := (H.flow_hatX hF hS).1 v hv.1
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h1
    have h2 := Submodule.add_mem _ h1 (Submodule.smul_mem _ (e₀ + c₁) hv.1)
    rw [sub_add_cancel] at h2
    exact ⟨h2, (I.flowDeg_mem_closedX σ hF hS (I.hatClosedX_le σ hv)).2⟩
  have key : ∀ v : I.hatClosedX σ, I.degX σ hF hS (I.hatCohX σ hF v) =
      I.hatCohX σ hF ⟨D.flowDeg σ (I.ι S₀) v, hmem v v.2⟩ := fun v => rfl
  ext x
  constructor
  · intro hx
    obtain ⟨v, rfl⟩ := (I.hatCohX σ hF).surjective x
    have h1 := End.mem_eigenspace_iff.mp hx
    rw [key, ← map_smul] at h1
    have h2 := congrArg Subtype.val ((I.hatCohX σ hF).injective h1)
    exact ⟨v, ⟨v.2, End.mem_eigenspace_iff.mpr h2⟩, rfl⟩
  · rintro ⟨v, ⟨-, hv⟩, rfl⟩
    refine End.mem_eigenspace_iff.mpr ((key v).trans ?_)
    change _ = a • I.hatCohX σ hF v
    rw [← map_smul]
    exact congrArg _ (Subtype.ext (End.mem_eigenspace_iff.mp hv))

variable {I} in
/-- **The character of the reduction of an induced module**: the grading operator is diagonalizable
with the eigenvalues `e₀ + c₁ + h`, `h ∈ ℕ`, the eigenspaces are finite-dimensional, and the
dimension of the eigenspace is the number of pairs of a vector `b_j` of the basis of the bottom and
a monomial `ζ` in the letters that are not paired by the shifted character with
`ε_j + deg ζ = h`. -/
theorem WeightBasis.character (H : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) :
    ⨆ h : ℕ, End.eigenspace (I.degX σ hF hS) (e₀ + c₁ + (h : ℂ)) = ⊤ ∧
      ∀ h : ℕ, Module.Finite ℂ (End.eigenspace (I.degX σ hF hS) (e₀ + c₁ + (h : ℂ))) ∧
        finrank ℂ (End.eigenspace (I.degX σ hF hS) (e₀ + c₁ + (h : ℂ))) =
          Nat.card {p : J × (KerSlot σ →₀ ℕ) // closedDeg σ ε p = h} := by
  constructor
  · refine top_unique fun x _ => ?_
    obtain ⟨v, rfl⟩ := (I.hatCohX σ hF).surjective x
    obtain ⟨s, -, hs', hspan⟩ := H.exists_closed_basis hF hS
    have h1 : ∀ z ∈ Submodule.span ℂ (Set.range s), ∀ hz : z ∈ I.hatClosedX σ,
        I.hatCohX σ hF ⟨z, hz⟩ ∈
          ⨆ h : ℕ, End.eigenspace (I.degX σ hF hS) (e₀ + c₁ + (h : ℂ)) := by
      intro z hz
      have hle : Submodule.span ℂ (Set.range s) ≤ I.hatClosedX σ :=
        Submodule.span_le.mpr (by
          rintro _ ⟨p, rfl⟩
          exact (hs' p).1)
      refine Submodule.span_induction (p := fun z hz => ∀ hz' : z ∈ I.hatClosedX σ,
        I.hatCohX σ hF ⟨z, hz'⟩ ∈
          ⨆ h : ℕ, End.eigenspace (I.degX σ hF hS) (e₀ + c₁ + (h : ℂ))) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨p, rfl⟩ hz'
        refine Submodule.mem_iSup_of_mem (closedDeg σ ε p) ?_
        rw [H.eigenspace_degX hF hS]
        refine ⟨⟨s p, hz'⟩, ⟨hz', End.mem_eigenspace_iff.mpr ?_⟩, rfl⟩
        have h2 := (hs' p).2
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          sub_eq_iff_eq_add] at h2
        change D.flowDeg σ (I.ι S₀) (s p) = _ • s p
        rw [h2]
        module
      · intro hz'
        have h2 : (⟨0, hz'⟩ : I.hatClosedX σ) = 0 := rfl
        rw [h2, map_zero]
        exact Submodule.zero_mem _
      · intro x y hx hy h1 h2 hz'
        have h3 : (⟨x + y, hz'⟩ : I.hatClosedX σ) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
        rw [h3, map_add]
        exact Submodule.add_mem _ (h1 _) (h2 _)
      · intro c x hx h1 hz'
        have h3 : (⟨c • x, hz'⟩ : I.hatClosedX σ) = c • ⟨x, hle hx⟩ := rfl
        rw [h3, map_smul]
        exact Submodule.smul_mem _ _ (h1 _)
    exact h1 v (hspan v v.2) v.2
  · intro h
    obtain ⟨h1, h2⟩ := H.finrank_closed hF hS h
    rw [H.eigenspace_degX hF hS]
    have h3 := Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe
      (p := I.hatClosedX σ ⊓ End.eigenspace (D.flowDeg σ (I.ι S₀)) (e₀ + c₁ + (h : ℂ)))
      (q := I.hatClosedX σ) inf_le_left).symm
    exact ⟨Module.Finite.map _ _, ((LinearEquiv.finrank_map_eq (I.hatCohX σ hF) _).trans
      (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq).trans h2⟩

end Grading

end Data.Induced

end

end VOA.DSSln
