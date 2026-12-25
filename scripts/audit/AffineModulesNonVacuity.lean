/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
/-
Non-vacuity witnesses for the modules of affine vertex algebras (audit probe; not part of
`lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met.  The headlines on
`𝔰𝔩_N` at irrational level are instantiated here at the level `√2`, for every `N = n + 2`, with
every hypothesis discharged:

* the Weyl modules of the irreducible representations of all dominant highest weights are
  irreducible (`weyl_sqrt_two`);
* the theorem on complete reducibility is applied to the direct sum of two Weyl modules, for any two
  irreducible representations (`decomposition_sqrt_two`).  Its hypotheses are verified in
  `sum_grading` and `completeFamily`.  If the highest weights are different, two summands of the
  decomposition are not zero (`two_summands`).

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/AffineModulesNonVacuity.lean
-/
import Mathlib.NumberTheory.Real.Irrational
import VOA.Examples.SpectralFlowSln
import VOA.Examples.WeylDecomposition

namespace VOA.AffineModulesNonVacuity

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent TypeAWeyl
open LieAlgebra.SpecialLinear
open Module (End)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The level `√2`. -/
def level : ℂ := ((√2 : ℝ) : ℂ)

theorem level_irrational (q : ℚ) : level ≠ q := fun h =>
  irrational_sqrt_two ⟨q, by rw [level] at h; exact_mod_cast h.symm⟩

/-- An irreducible finite-dimensional representation of `𝔰𝔩_N` with a highest weight vector of
weight `μ`. -/
structure Irrep (n : ℕ) (μ : Fin (n + 2) → ℤ) where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℂ E]
  [finite : FiniteDimensional ℂ E]
  ρ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ E
  irreducible : (repAction ρ).Irreducible
  e : E
  highest : IsHighestVector ρ μ e

attribute [instance] Irrep.group Irrep.module Irrep.finite

variable {n : ℕ} {μ : Fin (n + 2) → ℤ}

/-- For every dominant weight there is one. -/
theorem exists_irrep (hμ : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) : Nonempty (Irrep n μ) := by
  obtain ⟨E, _, _, ρ, e, _, hρ, he⟩ := DSSln.exists_irreducible_rep hμ
  exact ⟨⟨E, ρ, hρ, e, he⟩⟩

/-- **Witness** for `AffineGeneral.MatrixCurrent.weyl_irreducible`. -/
theorem weyl_sqrt_two (F : Irrep n μ) :
    ((weylSmooth (data (Fin (n + 2))).invariant (k := level) F.ρ).toWeakModule
      (data (Fin (n + 2))) (level_ne level_irrational)).IsIrreducible :=
  weyl_irreducible F.ρ (level_ne level_irrational) level_irrational F.irreducible

/-! ### The direct sum of two modules -/

section Sum

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ}
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The direct sum of two smooth modules. -/
def sum (S : SmoothModule κ k X) (T : SmoothModule κ k Y) : SmoothModule κ k (X × Y) where
  op m :=
    { toFun := fun x => (S.op m x).prodMap (T.op m x)
      map_add' := fun x y => by
        rw [map_add, map_add]
        rfl
      map_smul' := fun c x => by
        rw [map_smul, map_smul]
        rfl }
  comm m m' x y u := Prod.ext (S.comm m m' x y u.1) (T.comm m m' x y u.2)
  smooth x u := by
    obtain ⟨N, hN⟩ := S.smooth x u.1
    obtain ⟨N', hN'⟩ := T.smooth x u.2
    exact ⟨max N N', fun m hm => Prod.ext (hN m ((le_max_left _ _).trans hm))
      (hN' m ((le_max_right _ _).trans hm))⟩

/-- Subspaces that span the two summands span the direct sum. -/
theorem iSup_prod {ι : Type*} {G : ι → Submodule ℂ X} {G' : ι → Submodule ℂ Y}
    (h : ⨆ i, G i = ⊤) (h' : ⨆ i, G' i = ⊤) : ⨆ i, (G i).prod (G' i) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun u => ?_
  have h1 : (⨆ i, G i).map (LinearMap.inl ℂ X Y) ≤ ⨆ i, (G i).prod (G' i) := by
    rw [Submodule.map_iSup]
    exact iSup_mono fun i => Submodule.map_le_iff_le_comap.mpr fun x hx =>
      ⟨hx, Submodule.zero_mem _⟩
  have h2 : (⨆ i, G' i).map (LinearMap.inr ℂ X Y) ≤ ⨆ i, (G i).prod (G' i) := by
    rw [Submodule.map_iSup]
    exact iSup_mono fun i => Submodule.map_le_iff_le_comap.mpr fun x hx =>
      ⟨Submodule.zero_mem _, hx⟩
  have h3 := Submodule.add_mem _ (h1 ⟨u.1, h ▸ Submodule.mem_top, rfl⟩)
    (h2 ⟨u.2, h' ▸ Submodule.mem_top, rfl⟩)
  rwa [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h3

end Sum

/-- The Weyl module of an irreducible representation, at the level `√2`. -/
abbrev weyl (F : Irrep n μ) :
    SmoothModule (form (Fin (n + 2))) level (WeylModule (data (Fin (n + 2))).invariant level F.ρ) :=
  weylSmooth (data (Fin (n + 2))).invariant F.ρ

/-- The Weyl module satisfies the hypotheses, with its homogeneous pieces. -/
theorem weyl_grading (F : Irrep n μ) : IntegralGrading (weyl F).currents
    (fun d : ℕ => weylPiece (data (Fin (n + 2))).invariant F.ρ d) where
  finite d := finite_weylPiece (data (Fin (n + 2))).invariant F.ρ d
  top := iSup_weylPiece _ F.ρ
  integral := iSup_weightVec_of_shift (weyl_integral F.ρ
    ((irreducible_shift F.irreducible _).integral F.highest.isHighest F.highest.ne_zero))
  lower d e m h x u hu := by
    have h1 := weylSmooth_op_mem (data (Fin (n + 2))).invariant F.ρ hu m x
    rwa [← h] at h1
  below d m h x u hu := by
    have h1 := weylSmooth_op_mem (data (Fin (n + 2))).invariant F.ρ hu m x
    rwa [weylPiece_eq_bot (data (Fin (n + 2))).invariant F.ρ (by omega), Submodule.mem_bot] at h1

variable {μ' : Fin (n + 2) → ℤ}

/-- **The direct sum of two Weyl modules satisfies the hypotheses.** -/
theorem sum_grading (F : Irrep n μ) (F' : Irrep n μ') :
    IntegralGrading (sum (weyl F) (weyl F')).currents
      (fun d : ℕ => (weylPiece (data (Fin (n + 2))).invariant F.ρ (d : ℤ)).prod
        (weylPiece (data (Fin (n + 2))).invariant F'.ρ (d : ℤ))) where
  finite d := by
    have h1 := (weyl_grading F).finite d
    have h2 := (weyl_grading F').finite d
    exact Module.Finite.iff_fg.mpr
      ((Module.Finite.iff_fg.mp h1).prod (Module.Finite.iff_fg.mp h2))
  top := iSup_prod (weyl_grading F).top (weyl_grading F').top
  integral := top_le_iff.mp ((iSup_prod (weyl_grading F).integral
    (weyl_grading F').integral).ge.trans (iSup_mono fun _ _ hu t =>
      Prod.ext (hu.1 t) (hu.2 t)))
  lower d e m h x _ hu :=
    ⟨(weyl_grading F).lower d e m h x _ hu.1, (weyl_grading F').lower d e m h x _ hu.2⟩
  below d m h x _ hu :=
    Prod.ext ((weyl_grading F).below d m h x _ hu.1) ((weyl_grading F').below d m h x _ hu.2)

/-! ### The decomposition -/

/-- The dominant weights of `𝔰𝔩_N`, normalized by `μ_N = 0`. -/
abbrev Weights (n : ℕ) : Type :=
  {ν : Fin (n + 2) → ℤ // (∀ r s : Fin (n + 2), r < s → ν s ≤ ν r) ∧ ν (Fin.last _) = 0}

/-- A choice of representations. -/
def rep (i : Weights n) : Irrep n i.1 := (exists_irrep i.2.1).some

/-- **One irreducible representation for every dominant weight is a complete family**, for every
module. -/
theorem completeFamily {X : Type*} [AddCommGroup X] [Module ℂ X] {v₀ : X}
    (A : VacuumCurrents (form (Fin (n + 2))) level v₀) :
    CompleteFamily A (fun i : Weights n => (rep i).ρ) (fun i => i.1) (fun i => (rep i).e) where
  irreducible i := (rep i).irreducible
  highest i := (rep i).highest
  injective i j h := Subtype.ext (funext fun t => by
    have h1 := h t (Fin.last _)
    rwa [i.2.2, j.2.2, sub_zero, sub_zero] at h1)
  surjective ν h _ := ⟨⟨fun t => ν t - ν (Fin.last _),
    fun r s hrs => sub_le_sub_right (h r s hrs) _, sub_self _⟩, fun _ _ => sub_sub_sub_cancel_right
      _ _ _⟩

open scoped TensorProduct DirectSum

open Classical in
/-- **Witness** for `AffineGeneral.MatrixCurrent.weylDecomposition`: the decomposition of the direct
sum of two Weyl modules at the level `√2`. -/
def decomposition_sqrt_two (F : Irrep n μ) (F' : Irrep n μ') :
    (⨁ i : Weights n, WeylModule (data (Fin (n + 2))).invariant level (rep i).ρ ⊗[ℂ]
      highest (sum (weyl F) (weyl F')).currents i.1) ≃ₗ[ℂ]
    WeylModule (data (Fin (n + 2))).invariant level F.ρ ×
      WeylModule (data (Fin (n + 2))).invariant level F'.ρ :=
  weylDecomposition (completeFamily _) (sum_grading F F') level_irrational
    fun _ => LinearEquiv.refl ℂ _

/-- The highest weight vector of a Weyl module. -/
theorem bottom_mem_highest (F : Irrep n μ) :
    weylBottom (data (Fin (n + 2))).invariant F.ρ F.e ∈ highest (weyl F).currents μ :=
  (weylHomEquiv (data (Fin (n + 2))).invariant F.irreducible (weyl_grading F).smooth
    (weyl_grading F).locallyFinite F.highest ⟨LinearMap.id, fun _ _ _ => rfl⟩).2

/-- A pair of highest weight vectors of the same weight is a highest weight vector. -/
theorem mk_mem_highest {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {S : SmoothModule (form (Fin (n + 2))) level X} {T : SmoothModule (form (Fin (n + 2))) level Y}
    {u : X} {v : Y} (hu : u ∈ highest S.currents μ) (hv : v ∈ highest T.currents μ) :
    (u, v) ∈ highest (sum S T).currents μ := by
  rw [mem_highest] at hu hv ⊢
  exact ⟨fun m hm x => Prod.ext (hu.1 m hm x) (hv.1 m hm x),
    fun i j h m hm => Prod.ext (hu.2.1 i j h m hm) (hv.2.1 i j h m hm),
    fun t => Prod.ext (hu.2.2 t) (hv.2.2 t)⟩

/-- There are highest weight vectors of both weights. -/
theorem two_summands (F : Irrep n μ) (F' : Irrep n μ') :
    highest (sum (weyl F) (weyl F')).currents μ ≠ ⊥ ∧
      highest (sum (weyl F) (weyl F')).currents μ' ≠ ⊥ := by
  refine ⟨fun h => F.highest.ne_zero ?_, fun h => F'.highest.ne_zero ?_⟩
  · have h1 := mk_mem_highest (bottom_mem_highest F)
      (Submodule.zero_mem (highest (weyl F').currents μ))
    rw [h, Submodule.mem_bot, Prod.mk_eq_zero] at h1
    exact weylBottom_injective _ _ (h1.1.trans (map_zero _).symm)
  · have h1 := mk_mem_highest (Submodule.zero_mem (highest (weyl F).currents μ'))
      (bottom_mem_highest F')
    rw [h, Submodule.mem_bot, Prod.mk_eq_zero] at h1
    exact weylBottom_injective _ _ (h1.2.trans (map_zero _).symm)

end

end VOA.AffineModulesNonVacuity

#print axioms VOA.AffineModulesNonVacuity.weyl_sqrt_two
#print axioms VOA.AffineModulesNonVacuity.sum_grading
#print axioms VOA.AffineModulesNonVacuity.completeFamily
#print axioms VOA.AffineModulesNonVacuity.decomposition_sqrt_two
#print axioms VOA.AffineModulesNonVacuity.two_summands
