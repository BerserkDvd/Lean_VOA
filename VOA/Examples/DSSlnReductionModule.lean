/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedAction

/-!
# The Drinfeld–Sokolov reduction of a module as a module of `W_N`

Let the complex of `𝔰𝔩_N` be freely generated, with `ℓ + N ≠ 0`.

* The Drinfeld–Sokolov reduction is concentrated in ghost number zero (`cohZeroToCoh_bijective`).
  So the Miura map is an isomorphism of the cohomology in ghost number zero with the states of `W_N`
  at `α = ℓ + N − 1` (`cohZeroEquivW`), and every state of `W_N` is the image of a closed state of
  ghost number zero in the span of the hatted monomials (`exists_hatClosed_eq`).
* Let `I` be an induced module of the complex, for example the complex of a Weyl module
  (`Examples.DSSlnWeylComplex`) or the complex itself (`Data.self`), and let the character be
  shifted by the modes `σ_r = μ_{r+1} − μ_r` for an integral coweight `μ`.

  **Theorem** (`Induced.reductionModule`).  The twisted modes of the closed states make the
  cohomology in ghost number zero of the complex of `I` with the shifted character into a module of
  `W_N`.

  There is no condition on the level except `ℓ + N ≠ 0`.  The Jacobi identity is that of the twisted
  modes on the complex (`Hom.twMode_jacobi` in `Examples.DSSlnTwistedAction`): the closed states of
  ghost number zero in the span of the hatted monomials are even (`Data.even_of_Gh`).

The coweight of a dominant weight `ν` is `μ_t = ν_{N−1−t}`, with the modes
`f_r = ν_{N−2−r} − ν_{N−1−r}` (`DSSln.charModes`).

## Main declarations

* `DSSln.charModes`, `charModes_eq`.
* `DSSln.Data.miura_Gh`, `exists_ghost_zero`, `cohZeroToCoh`, **`cohZeroToCoh_bijective`**.
* **`DSSln.Data.cohZeroEquivW`**, `coe_cohZeroEquivW`, `exists_hatClosed_eq`, `cohZeroEquivW_mode`.
* **`DSSln.Data.Induced.reductionModule`**, **`reductionModule_mode`**.
* `DSSln.Data.liNilpotent_rev`.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial Miura
open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  The modes of the shifted character -/

/-- **The modes of the shifted character** for a weight `ν`: `f_r = max(ν_{N−2−r} − ν_{N−1−r}, 0)`,
and `f_{N−1} = 0`.  For a dominant weight `f_r = ν_{N−2−r} − ν_{N−1−r}` (`charModes_eq`). -/
def charModes {N : ℕ} (ν : Fin N → ℤ) (r : Fin N) : ℕ :=
  if h : r.val + 1 < N then (ν (Fin.rev ⟨r.val + 1, h⟩) - ν (Fin.rev r)).toNat else 0

theorem charModes_eq {N : ℕ} {ν : Fin N → ℤ} (hν : ∀ a b : Fin N, b.val = a.val + 1 → ν b ≤ ν a)
    (r s : Fin N) (h : s.val = r.val + 1) :
    (charModes ν r : ℤ) = ν (Fin.rev s) - ν (Fin.rev r) := by
  have hs : r.val + 1 < N := h ▸ s.2
  have e : (⟨r.val + 1, hs⟩ : Fin N) = s := Fin.ext h.symm
  rw [charModes, dite_eq_left hs, e]
  refine Int.toNat_of_nonneg (sub_nonneg.mpr (hν _ _ ?_))
  rw [Fin.val_rev, Fin.val_rev]
  omega

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  {D : Data W N ℓ} {S : M}

/-! ## §2  The reduction is concentrated in ghost number zero -/

theorem Gh_hatState (j : Idx₂ N) :
    D.Gh (D.hatState j.1 j.2) = (hatValue ghSp j.1 j.2 : ℂ) • D.hatState j.1 j.2 :=
  D.eigen_hatState D.shift_Gh_op D.Gh_vacuum j.1 j.2

theorem Gh_mem_hatSpan {v : M} (hv : v ∈ D.hatSpan) : D.Gh v ∈ D.hatSpan := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [show D.Gh ((fun j : Idx₂ N => D.hatState j.1 j.2) j) = _ from Gh_hatState j]
    exact Submodule.smul_mem _ _ (D.hatState_mem _ _)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- **The Miura map kills the image of the ghost number.** -/
theorem miura_Gh (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) : D.miura hF (D.Gh v) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [show D.Gh ((fun j : Idx₂ N => D.hatState j.1 j.2) j) = _ from Gh_hatState j, map_smul,
      D.miura_hatState, muState]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := hatDepth_eq_zero h
      have h3 : hatValue (ghSp (N := N)) j.1 j.2 = 0 := by
        rw [hatValue, h1]
        refine Nat.add_eq_zero_iff.mpr ⟨Finset.sum_eq_zero fun l hl => ?_, by simp⟩
        rw [(h2 l hl).1]
        simp [ghSp]
      rw [h3, Nat.cast_zero, zero_smul]
    · rw [smul_zero]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]

theorem hatSpan_le_Gh : D.hatSpan ≤ ⨆ g : ℕ, End.eigenspace D.Gh (g : ℂ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_iSup_of_mem (hatValue ghSp j.1 j.2)
    (End.mem_eigenspace_iff.mpr (Gh_hatState j))

/-- A closed vector of the span of the hatted monomials has the Miura image of a closed vector of
ghost number zero. -/
theorem exists_ghost_zero (hF : D.Free) {χ : ℂ} {f : Fin N → ℕ} {w : M} (hw : w ∈ D.hatSpan)
    (hQ : D.Qt χ f w = 0) : ∃ a ∈ D.hatClosed χ f, D.miura hF a = D.miura hF w := by
  let K : Submodule ℂ M := D.hatSpan ⊓ LinearMap.ker (D.Qt χ f)
  have hK : ∀ x ∈ K, D.Gh x ∈ K := by
    rintro x ⟨h1, h2⟩
    have h2' : D.Qt χ f x = 0 := h2
    refine ⟨Gh_mem_hatSpan h1, LinearMap.mem_ker.mpr ?_⟩
    have h3 := D.shift_Gh_Qt χ f x
    rw [h2', map_zero, smul_zero, add_zero] at h3
    exact h3.symm
  obtain ⟨B, g, hgK, hgE, hgB, hsum⟩ := exists_sum_range hK (v := w) ⟨hw, hQ⟩ (hatSpan_le_Gh hw)
  have hg0 : D.Gh (g 0) = 0 := by rw [hgE 0, Nat.cast_zero, zero_smul]
  refine ⟨g 0, ⟨(hgK 0).1, (hgK 0).2, LinearMap.mem_ker.mpr hg0⟩, ?_⟩
  rw [← hsum, map_sum]
  have h0 : ∀ d, d ≠ 0 → D.miura hF (g d) = 0 := fun d hd => by
    have h := miura_Gh hF (hgK d).1
    rw [hgE d, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hd)
  rcases Nat.eq_zero_or_pos B with hB | hB
  · rw [hgB 0 (by omega), map_zero, hB, Finset.range_zero, Finset.sum_empty]
  · exact (Finset.sum_eq_single 0 (fun d _ hd => h0 d hd)
      (fun h => absurd (Finset.mem_range.mpr hB) h)).symm

/-- The map from the cohomology in ghost number zero to the cohomology of the complex. -/
def cohZeroToCoh : D.CohZero 1 (fun _ => 0) →ₗ[ℂ] (D.differential 1).Coh :=
  Submodule.liftQ ((D.exactZero 1 fun _ => 0).comap (D.closedZero 1 fun _ => 0).subtype)
    ((D.differential 1).prj ∘ₗ LinearMap.codRestrict (D.differential 1).kerQ
      (D.closedZero 1 fun _ => 0).subtype fun a => (D.differential 1).mem_kerQ.mpr (by
        have h : D.Qt 1 (fun _ => 0) (a : M) = 0 := a.2.1
        rw [Qt_zero_shift] at h
        exact h))
    fun a ha => LinearMap.mem_ker.mpr ((D.differential 1).prj_eq_zero.mpr (by
      obtain ⟨⟨y, hy⟩, -⟩ := ha
      rw [Qt_zero_shift] at hy
      exact (D.differential 1).mem_imQ.mpr ⟨y, hy⟩))

theorem Q_one_of_closedZero {a : M} (ha : a ∈ D.closedZero 1 fun _ => 0) : D.Q 1 a = 0 := by
  rw [← Qt_zero_shift]
  exact ha.1

theorem cohZeroToCoh_mk (a : D.closedZero 1 fun _ => 0) :
    cohZeroToCoh (D.cohZeroMk 1 _ a) =
      (D.differential 1).prj ⟨a, (D.differential 1).mem_kerQ.mpr (Q_one_of_closedZero a.2)⟩ := rfl

/-- The Miura map on the class of a closed state of the span of the hatted monomials. -/
theorem miuraCoh_prj (hF : D.Free) {a : M} (ha : a ∈ D.hatSpan) (hQ : D.Q 1 a = 0) :
    D.miuraCoh hF ((D.differential 1).prj ⟨a, (D.differential 1).mem_kerQ.mpr hQ⟩) =
      D.miura hF a := by
  obtain ⟨w, hw⟩ := (Data.cohEquiv hF).surjective
    ((D.differential 1).prj ⟨a, (D.differential 1).mem_kerQ.mpr hQ⟩)
  rw [← hw, D.miuraCoh_cohEquiv hF]
  rw [D.cohEquiv_apply', ← sub_eq_zero, ← map_sub, (D.differential 1).prj_eq_zero] at hw
  obtain ⟨y, hy⟩ := (D.differential 1).mem_imQ.mp hw
  have hy' : (w : M) - a = D.Qt 1 (fun _ => 0) y := by
    rw [Qt_zero_shift]
    exact hy.symm
  obtain ⟨t, ht, e⟩ := D.exact_hat_t 1 (fun _ => 0) hF
    (Submodule.sub_mem _ (D.wSpan_le_hatSpan hF w.2) ha) hy'
  rw [Qt_zero_shift] at e
  have h := congrArg (D.miura hF) e
  rw [D.miura_Q hF ht, map_sub, sub_eq_zero] at h
  exact h

/-- Every class of the reduction is the class of a closed state of ghost number zero in the span of
the hatted monomials. -/
theorem exists_hatClosed (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0) (x : (D.differential 1).Coh) :
    ∃ a : D.hatClosed 1 fun _ => 0, cohZeroToCoh (D.cohZeroMk 1 _ ⟨a, a.2.2⟩) = x := by
  obtain ⟨w, rfl⟩ := (Data.cohEquiv hF).surjective x
  obtain ⟨a, ha, h⟩ := exists_ghost_zero hF (χ := 1) (f := fun _ => 0)
    (D.wSpan_le_hatSpan hF w.2) (by
    rw [Qt_zero_shift]
    exact Q_wSpan w.2)
  refine ⟨⟨a, ha⟩, D.miuraCoh_injective hF hα ?_⟩
  rw [cohZeroToCoh_mk, miuraCoh_prj hF ha.1 (Q_one_of_closedZero ha.2), D.miuraCoh_cohEquiv hF, h]

/-- **The Drinfeld–Sokolov reduction is concentrated in ghost number zero.** -/
theorem cohZeroToCoh_bijective (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0) :
    Function.Bijective (cohZeroToCoh (D := D)) := by
  refine ⟨?_, fun x => (exists_hatClosed hF hα x).elim fun a h => ⟨_, h⟩⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := (D.hatCohEquiv 1 (fun _ => 0) hF).surjective x
  have h := LinearMap.mem_ker.mp hx
  rw [D.hatCohEquiv_apply, cohZeroToCoh_mk, (D.differential 1).prj_eq_zero] at h
  obtain ⟨y, hy⟩ := (D.differential 1).mem_imQ.mp h
  have h0 : (a : M) = 0 := D.hat_exact_eq_zero 1 (fun _ => 0) hF a.2.1 a.2.2.2 (y := y) (by
    rw [Qt_zero_shift]
    exact hy.symm)
  rw [show a = 0 from Subtype.ext h0, map_zero]

theorem vacuum_mem_hatClosed (f : Fin N → ℕ) : W.vacuum ∈ D.hatClosed 1 f := by
  refine ⟨?_, LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr D.Gh_vacuum⟩
  · have h := D.hatState_mem 0 0
    rwa [hatState, sprod_zero, sprod_zero] at h
  · rw [Qt_apply, D.Q_vacuum, zero_add]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
      rw [(W.creation _).2 _ (Int.natCast_nonneg _), smul_zero]

/-- The products of the closed states of ghost number zero in the span of the hatted monomials. -/
theorem mode_mem_hatClosed (hF : D.Free) {a b : M} (ha : a ∈ D.hatClosed 1 fun _ => 0)
    (hb : b ∈ D.hatClosed 1 fun _ => 0) (k : ℤ) :
    mode (W.Y a) k b ∈ D.hatClosed 1 fun _ => 0 := by
  have h1 : D.Gh a = 0 := ha.2.2
  have h2 : D.Gh b = 0 := hb.2.2
  refine ⟨D.mode_mem_hatSpan hF ha.1 hb.1 k, LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
  · rw [Qt_zero_shift]
    exact (D.differential 1).Q_mode_eq_zero (Q_one_of_closedZero ha.2) k (Q_one_of_closedZero hb.2)
  · rw [Gh_mode, h1, h2, map_zero, map_zero, mode_zero, LinearMap.zero_apply, add_zero]

/-- **The Drinfeld–Sokolov reduction in ghost number zero is `W_N`**, by the Miura map. -/
def cohZeroEquivW (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0) (hN : N ≠ 0) :
    D.CohZero 1 (fun _ => 0) ≃ₗ[ℂ] ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N)
      {Miura.genS (ℓ + N - 1) hα N 1} :=
  (LinearEquiv.ofBijective cohZeroToCoh (cohZeroToCoh_bijective hF hα)).trans
    (D.cohEquivW hF hα hN)

section EquivW

variable (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0) (hN : N ≠ 0)

/-- The class of a closed state of ghost number zero in the span of the hatted monomials goes to its
Miura image. -/
theorem coe_cohZeroEquivW (a : D.hatClosed 1 fun _ => 0) :
    ((cohZeroEquivW hF hα hN (D.cohZeroMk 1 _ ⟨a, a.2.2⟩) :
      (Miura.subalgebra (ℓ + N - 1) hα N).carrier) : FockN N) = D.miura hF a := by
  change ((D.cohEquivW hF hα hN (cohZeroToCoh (D.cohZeroMk 1 _ ⟨a, a.2.2⟩)) :
    (Miura.subalgebra (ℓ + N - 1) hα N).carrier) : FockN N) = _
  rw [D.coe_cohEquivW, cohZeroToCoh_mk]
  exact miuraCoh_prj hF a.2.1 (Q_one_of_closedZero a.2.2)

/-- Every state of `W_N` is the image of the class of a closed state of ghost number zero in the
span of the hatted monomials. -/
theorem exists_hatClosed_eq (u : ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N)
    {Miura.genS (ℓ + N - 1) hα N 1}) :
    ∃ a : D.hatClosed 1 fun _ => 0, cohZeroEquivW hF hα hN (D.cohZeroMk 1 _ ⟨a, a.2.2⟩) = u := by
  obtain ⟨c, rfl⟩ := (cohZeroEquivW hF hα hN).surjective u
  obtain ⟨a, rfl⟩ := (D.hatCohEquiv 1 (fun _ => 0) hF).surjective c
  exact ⟨a, rfl⟩

include hN in
/-- Every state of `W_N` is the Miura image of a closed state of ghost number zero. -/
theorem exists_closed_of_mem (x : ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N)
      {Miura.genS (ℓ + N - 1) hα N 1}) :
    ∃ a : D.hatClosed 1 fun _ => 0, D.miura hF a =
      ((x : (Miura.subalgebra (ℓ + N - 1) hα N).carrier) : FockN N) := by
  obtain ⟨a, rfl⟩ := exists_hatClosed_eq hF hα hN x
  exact ⟨a, (coe_cohZeroEquivW hF hα hN a).symm⟩

/-- The class of the vacuum goes to the vacuum. -/
theorem cohZeroEquivW_vacuum :
    cohZeroEquivW hF hα hN (D.cohZeroMk 1 _ ⟨W.vacuum, (vacuum_mem_hatClosed _).2⟩) =
      (Miura.wAlgebra (ℓ + N - 1) hα N hN).vacuum :=
  Subtype.ext (Subtype.ext ((coe_cohZeroEquivW hF hα hN ⟨W.vacuum, vacuum_mem_hatClosed _⟩).trans
    (D.miura_vacuum hF)))

/-- The class of a product goes to the product of the images. -/
theorem cohZeroEquivW_mode (a b : D.hatClosed 1 fun _ => 0) (k : ℤ) :
    cohZeroEquivW hF hα hN (D.cohZeroMk 1 _
      ⟨mode (W.Y a) k b, (mode_mem_hatClosed hF a.2 b.2 k).2⟩) =
      mode ((Miura.wAlgebra (ℓ + N - 1) hα N hN).Y (cohZeroEquivW hF hα hN (D.cohZeroMk 1 _
        ⟨a, a.2.2⟩))) k (cohZeroEquivW hF hα hN (D.cohZeroMk 1 _ ⟨b, b.2.2⟩)) :=
  D.cohEquivW_smul hF hα hN (cohZeroToCoh (D.cohZeroMk 1 _ ⟨a, a.2.2⟩)) k
    (cohZeroToCoh (D.cohZeroMk 1 _ ⟨b, b.2.2⟩))

end EquivW

end Data

/-! ## §3  The reduction of an induced module as a module of `W_N` -/

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E) {μ : Fin N → ℤ} (hn : D₀.LiNilpotent μ) (hF : D₀.Free) {σ : Fin N → ℕ}
  (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r) (hα : ℓ + N - 1 + 1 ≠ 0)
  (hN : N ≠ 0)

/-- The fields of the states of `W_N` on the reduction of `I` with the shifted character: a state is
the class of a closed state of the complex of the algebra, which acts by its twisted modes. -/
def reductionYM : ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N)
    {Miura.genS (ℓ + N - 1) hα N 1} →ₗ[ℂ] (End ℂ (I.CohX σ))⟦z^±⟧ where
  toFun u := fun e => I.twAct hn hF hσ (-e - 1) ((cohZeroEquivW hF hα hN).symm u)
  map_add' u v := by
    funext e
    rw [map_add, map_add]
    rfl
  map_smul' c u := by
    funext e
    rw [map_smul, map_smul]
    rfl

theorem mode_reductionYM (a : D₀.CohZero 1 fun _ => 0) (n : ℤ) :
    mode (I.reductionYM hn hF hσ hα hN (cohZeroEquivW hF hα hN a)) n = I.twAct hn hF hσ n a := by
  refine LinearMap.ext fun v => ?_
  rw [mode_apply]
  change I.twAct hn hF hσ (-(-n - 1) - 1)
    ((cohZeroEquivW hF hα hN).symm (cohZeroEquivW hF hα hN a)) v = _
  rw [LinearEquiv.symm_apply_apply, show -(-n - 1) - 1 = n by ring]

/-- The fields on the classes: the class of `a` acts on the class of `v` by the twisted modes. -/
theorem reductionYM_mk (a : D₀.closedZero 1 fun _ => 0) (n : ℤ) (v : I.closedX σ) :
    mode (I.reductionYM hn hF hσ hα hN (cohZeroEquivW hF hα hN (D₀.cohZeroMk 1 _ a))) n
      (I.cohMk σ v) = I.cohMk σ
        ⟨I.twMode hn hF n a v, I.twMode_mem_closedX hn hF hσ a.2 n v.2⟩ := by
  rw [mode_reductionYM]
  rfl

theorem reductionYM_vacuum :
    I.reductionYM hn hF hσ hα hN (Miura.wAlgebra (ℓ + N - 1) hα N hN).vacuum = 1 := by
  have h0 : W₀.vacuum ∈ End.eigenspace (mode (W₀.Y (D₀.hcur μ)) 0) ((0 : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, (W₀.creation _).2 0 le_rfl, Int.cast_zero, zero_smul]
  have h1 : ∀ k : ℕ, 1 ≤ k → D₀.liE μ k W₀.vacuum = 0 := fun k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact liE_succ_eq_zero μ (fun m => (W₀.creation _).2 _ (by positivity)) k
  apply FormalDist.ext
  intro e
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h2 := I.reductionYM_mk hn hF hσ hα hN ⟨W₀.vacuum, (vacuum_mem_hatClosed _).2⟩ (-e - 1) v
  rw [cohZeroEquivW_vacuum hF hα hN, mode_apply, show -(-e - 1) - 1 = e by ring] at h2
  refine h2.trans ?_
  have h3 : I.twMode hn hF (-e - 1) W₀.vacuum (v : M) = if e = 0 then (v : M) else 0 := by
    rw [I.twMode_of_mem hn hF h0 _ h1, Finset.sum_range_one, liE, LiOp.E_zero,
      Module.End.one_apply, I.ι_vacuum, vacuum_mode, Nat.cast_zero]
    exact if_congr (by omega) rfl rfl
  rw [FormalDist.one_apply]
  by_cases he : e = 0
  · rw [ite_eq_left he]
    exact congrArg (I.cohMk σ) (Subtype.ext (h3.trans (ite_eq_left he)))
  · rw [ite_eq_right he]
    exact (congrArg (I.cohMk σ) (Subtype.ext (h3.trans (ite_eq_right he)) :
      (⟨I.twMode hn hF (-e - 1) W₀.vacuum v, _⟩ : I.closedX σ) = 0)).trans (map_zero _)

theorem reductionYM_truncation (u : ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N)
    {Miura.genS (ℓ + N - 1) hα N 1}) (x : I.CohX σ) :
    ∃ B : ℤ, ∀ n : ℤ, B ≤ n → mode (I.reductionYM hn hF hσ hα hN u) n x = 0 := by
  obtain ⟨a, rfl⟩ := exists_hatClosed_eq hF hα hN u
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨B, hB⟩ := I.twMode_truncation hn hF a (v : M)
  exact ⟨B, fun n h => (I.reductionYM_mk hn hF hσ hα hN ⟨a, a.2.2⟩ n v).trans
    ((congrArg (I.cohMk σ) (Subtype.ext (hB n h) : (⟨I.twMode hn hF n a v, _⟩ : I.closedX σ) =
      0)).trans (map_zero _))⟩

theorem reductionYM_jacobi (u v : ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N)
    {Miura.genS (ℓ + N - 1) hα N 1}) (x : I.CohX σ) (k m n : ℤ) :
    ∃ I₀ : ℕ, ∀ B : ℕ, I₀ ≤ B → ∀ J : ℕ, I₀ ≤ J →
      ∑ i ∈ range B, ((-1 : ℂ) ^ i * cbz k i) •
          (mode (I.reductionYM hn hF hσ hα hN u) (k + m - i)
              (mode (I.reductionYM hn hF hσ hα hN v) (n + i) x) -
            negOnePow k • mode (I.reductionYM hn hF hσ hα hN v) (k + n - i)
              (mode (I.reductionYM hn hF hσ hα hN u) (m + i) x)) =
        ∑ i ∈ range J, cbz m i • mode (I.reductionYM hn hF hσ hα hN
          (mode ((Miura.wAlgebra (ℓ + N - 1) hα N hN).Y u) (k + i) v)) (m + n - i) x := by
  obtain ⟨a, rfl⟩ := exists_hatClosed_eq hF hα hN u
  obtain ⟨b, rfl⟩ := exists_hatClosed_eq hF hα hN v
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨I₀, h⟩ := I.twMode_jacobi hn hF (D₀.even_of_Gh a.2.1 a.2.2.2)
    (D₀.even_of_Gh b.2.1 b.2.2.2) (y : M) k m n
  refine ⟨I₀, fun B hB J hJ => ?_⟩
  -- the operators of the twisted modes on the closed vectors
  let T : (D₀.hatClosed 1 fun _ => 0) → ℤ → End ℂ (I.closedX σ) := fun c j =>
    (I.twMode hn hF j (c : M₀)).restrict (p := I.closedX σ) (q := I.closedX σ)
      fun _ hv => I.twMode_mem_closedX hn hF hσ c.2.2 j hv
  have hT : ∀ (c : D₀.hatClosed 1 fun _ => 0) (j : ℤ) (z : I.closedX σ),
      mode (I.reductionYM hn hF hσ hα hN (cohZeroEquivW hF hα hN (D₀.cohZeroMk 1 _ ⟨c, c.2.2⟩))) j
        (I.cohMk σ z) = I.cohMk σ (T c j z) := fun c j z =>
    I.reductionYM_mk hn hF hσ hα hN ⟨c, c.2.2⟩ j z
  change ∑ i ∈ range B, ((-1 : ℂ) ^ i * cbz k i) • (mode (I.reductionYM hn hF hσ hα hN
      (cohZeroEquivW hF hα hN (D₀.cohZeroMk 1 _ ⟨a, a.2.2⟩))) (k + m - i)
        (mode (I.reductionYM hn hF hσ hα hN (cohZeroEquivW hF hα hN (D₀.cohZeroMk 1 _
          ⟨b, b.2.2⟩))) (n + i) (I.cohMk σ y)) -
      negOnePow k • mode (I.reductionYM hn hF hσ hα hN (cohZeroEquivW hF hα hN (D₀.cohZeroMk 1 _
        ⟨b, b.2.2⟩))) (k + n - i) (mode (I.reductionYM hn hF hσ hα hN (cohZeroEquivW hF hα hN
          (D₀.cohZeroMk 1 _ ⟨a, a.2.2⟩))) (m + i) (I.cohMk σ y))) =
    ∑ i ∈ range J, cbz m i • mode (I.reductionYM hn hF hσ hα hN (mode ((Miura.wAlgebra (ℓ + N - 1)
      hα N hN).Y (cohZeroEquivW hF hα hN (D₀.cohZeroMk 1 _ ⟨a, a.2.2⟩))) (k + i)
        (cohZeroEquivW hF hα hN (D₀.cohZeroMk 1 _ ⟨b, b.2.2⟩)))) (m + n - i) (I.cohMk σ y)
  simp only [← cohZeroEquivW_mode hF hα hN a b, hT]
  have h1 : ∀ i : ℕ, mode (I.reductionYM hn hF hσ hα hN (cohZeroEquivW hF hα hN (D₀.cohZeroMk 1 _
      ⟨mode (W₀.Y a) (k + i) b, (mode_mem_hatClosed hF a.2 b.2 (k + i)).2⟩))) (m + n - i)
        (I.cohMk σ y) =
      I.cohMk σ
        (T ⟨mode (W₀.Y a) (k + i) b, mode_mem_hatClosed hF a.2 b.2 (k + i)⟩ (m + n - i) y) :=
    fun i => hT ⟨mode (W₀.Y a) (k + i) b, mode_mem_hatClosed hF a.2 b.2 (k + i)⟩ _ y
  have h2 : ∑ i ∈ range B, ((-1 : ℂ) ^ i * cbz k i) • (T a (k + m - i) (T b (n + i) y) -
      negOnePow k • T b (k + n - i) (T a (m + i) y)) = ∑ i ∈ range J, cbz m i •
        T ⟨mode (W₀.Y a) (k + i) b, mode_mem_hatClosed hF a.2 b.2 (k + i)⟩ (m + n - i) y :=
    Subtype.ext (by
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub]
      exact h B hB J hJ)
  simp only [h1]
  have h3 := congrArg (I.cohMk σ) h2
  simp only [map_sum, map_sub, map_smul] at h3
  exact h3

/-- **The reduction of an induced module as a module of `W_N`**, at every level `ℓ ≠ −N`: the
cohomology in ghost number zero for the character shifted by the modes `σ_r = μ_{r+1} − μ_r`, on
which the classes of the closed states of the complex of the algebra act by their twisted modes. -/
def reductionModule : WeakModule (Miura.wAlgebra (ℓ + N - 1) hα N hN) (I.CohX σ) :=
  WeakModule.ofJacobiSum (I.reductionYM hn hF hσ hα hN) (I.reductionYM_vacuum hn hF hσ hα hN)
    (I.reductionYM_truncation hn hF hσ hα hN) (I.reductionYM_jacobi hn hF hσ hα hN)

/-- **The states of `W_N` act by the twisted modes of the closed states.** -/
theorem reductionModule_mode (a : D₀.CohZero 1 fun _ => 0) (n : ℤ) (v : I.CohX σ) :
    mode ((I.reductionModule hn hF hσ hα hN).YM (cohZeroEquivW hF hα hN a)) n v =
      I.twAct hn hF hσ n a v :=
  LinearMap.congr_fun (I.mode_reductionYM hn hF hσ hα hN a n) v

end Data.Induced

/-! ## §4  The weight of a shifted character -/

namespace Data

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D : Data W (n + 2) ℓ} {S : M}

theorem kappa_ne (hα : ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0) : ℓ + ((n + 2 : ℕ) : ℂ) ≠ 0 := by
  rwa [show ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 = ℓ + ((n + 2 : ℕ) : ℂ) by ring] at hα

theorem liNilpotent_rev (hS : D.Stress S) (hF : D.Free) (ν : Fin (n + 2) → ℤ) :
    D.LiNilpotent fun t => ν (Fin.rev t) :=
  fun v => hS.exists_liE_eq_zero _ hF v

end Data

end

end VOA.DSSln
