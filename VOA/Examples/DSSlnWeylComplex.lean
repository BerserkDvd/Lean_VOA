/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.CreationModes
import VOA.AffineGeneral.SmoothEnergy
import VOA.Examples.DSSlnAffine
import VOA.Examples.DSSlnInducedTensor
import VOA.Examples.LevelOneModules

/-!
# The Drinfeld–Sokolov complex of a Weyl module

Let `N = n + 2`, `ℓ + N ≠ 0`, and let `F` be a finite-dimensional representation of `𝔰𝔩_N` on which
the Casimir operator is a scalar.  The Weyl module `V^ℓ(F)` is graded by the degree
(`AffineGeneral.weylGraded`), so there is the square-zero extension of `V^ℓ(𝔰𝔩_N)` by it.  Its
tensor product with the ghosts contains the complex `V^ℓ(F) ⊗ (bc)^{N(N−1)/2}` of the principal
Drinfeld–Sokolov reduction of the Weyl module (`DSSln.weylData`, `DSSln.weylInduced_space`), and
this is the complex of an induced module with the bottom `F` (`DSSln.weylInduced`), because the Weyl
module is a sum of copies of the vacuum module for the creation modes
(`AffineGeneral.CreationModes`).

## Main declarations

* `WeakModule.energy_mode'`, `WeakModule.shifted_energy_mode`.
* `AffineGeneral.weylGraded`, `AffineGeneral.weylGraded_piece`, `AffineGeneral.createOn_current`.
* `DSSln.weylR`, `DSSln.weylR_cre`, `DSSln.weylR_bottom`.
* `DSSln.weylData`, **`DSSln.weylInduced`**, `DSSln.weylInduced_space`, `DSSln.weylInduced_energy`.
-/

namespace VOA.AffineGeneral

open Module (End)
open VOA.AffineLie VacuumCurrents

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §1  The grading of a Weyl module -/

section Graded

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LieData κ ι) {k : ℂ}
  (hk : k + D.h ≠ 0) {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {c : ℂ} (hc : ∀ e, repCasimir D ρ e = c • e)

/-- **The commutator of the energy with the modes of a state**: `[L₀, u₍ₙ₎] = (L₀u)₍ₙ₎ − (n+1)u₍ₙ₎`,
for every state. -/
theorem _root_.VOA.WeakModule.energy_mode' {𝒱 M : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    {W : VertexOperatorAlgebra 𝒱} [AddCommGroup M] [Module ℂ M] (A : WeakModule W M) (u : 𝒱)
    (n : ℤ) (x : M) : A.energy (mode (A.YM u) n x) = mode (A.YM u) n (A.energy x) +
      mode (A.YM (W.L 0 u)) n x - ((n : ℂ) + 1) • mode (A.YM u) n x := by
  have hu : u ∈ ⨆ d, W.grading d := by
    rw [W.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun u => A.energy (mode (A.YM u) n x) =
    mode (A.YM u) n (A.energy x) + mode (A.YM (W.L 0 u)) n x - ((n : ℂ) + 1) • mode (A.YM u) n x)
    hu (fun d v hv => ?_) ?_ fun v w hv hw => ?_
  · rw [A.energy_mode hv, W.L_zero_grading v hv, map_smul, mode_smul, LinearMap.smul_apply]
    module
  · simp only [map_zero, mode_zero, LinearMap.zero_apply, smul_zero, add_zero, sub_zero]
  · simp only [map_add, mode_add, LinearMap.add_apply, hv, hw, smul_add]
    abel

/-- An operator that differs from the energy by a scalar has the same commutators with the modes. -/
theorem _root_.VOA.WeakModule.shifted_energy_mode {𝒱 M : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    {W : VertexOperatorAlgebra 𝒱} [AddCommGroup M] [Module ℂ M] (A : WeakModule W M) {T : End ℂ M}
    {a : ℂ} (hT : ∀ y, T y = A.energy y - a • y) (u : 𝒱) (n : ℤ) (x : M) :
    T (mode (A.YM u) n x) = mode (A.YM u) n (T x) + mode (A.YM (W.L 0 u)) n x -
      ((n : ℂ) + 1) • mode (A.YM u) n x := by
  rw [hT, hT, A.energy_mode', map_sub, map_smul]
  abel

include hc in
/-- **The grading of a Weyl module** by the degree, if the Casimir operator is a scalar on the
bottom. -/
def weylGraded : ((weylSmooth D.invariant (k := k) ρ).toWeakModule D hk).Graded :=
  WeakModule.Graded.ofOperator _ (-weylRep D.invariant ρ (ell0 κ D.invariant))
    (((weylSmooth D.invariant (k := k) ρ).toWeakModule D hk).shifted_energy_mode
      (a := (2 * (k + D.h))⁻¹ * c) fun y => by
        have h := weyl_energy D hk hc y
        rw [SmoothModule.energy] at h
        rw [h, LinearMap.neg_apply]
        abel)
    (fun d => by
      have h : End.eigenspace (-weylRep D.invariant (k := k) ρ (ell0 κ D.invariant)) (d : ℂ) =
          weylPiece D.invariant ρ d := by
        ext u
        rw [End.mem_eigenspace_iff, mem_weylPiece, LinearMap.neg_apply, neg_eq_iff_eq_neg, neg_smul]
      rw [h]
      rcases lt_or_ge d 0 with hd | hd
      · rw [weylPiece_eq_bot D.invariant ρ hd]
        infer_instance
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
        exact finite_weylPiece D.invariant ρ m)
    (by
      refine top_unique ?_
      rw [← iSup_weylPiece D.invariant ρ]
      refine iSup_le fun d => le_iSup_of_le (d : ℤ) fun u hu => ?_
      rw [End.mem_eigenspace_iff, LinearMap.neg_apply, (mem_weylPiece D.invariant ρ).mp hu,
        neg_smul, neg_neg])

theorem weylGraded_piece (d : ℤ) : (weylGraded D hk hc).piece d = weylPiece D.invariant ρ d := by
  ext u
  change u ∈ End.eigenspace (-weylRep D.invariant (k := k) ρ (ell0 κ D.invariant)) (d : ℂ) ↔ _
  rw [End.mem_eigenspace_iff, mem_weylPiece, LinearMap.neg_apply, neg_eq_iff_eq_neg, neg_smul]

end Graded

/-! ## §2  The creation modes of the currents, in terms of the modules of the vertex algebra -/

section Creation

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LieData κ ι) {k : ℂ}
  (hk : k + D.h ≠ 0) {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (B : SmoothModule κ k Y)

/-- The map `u 𝟙 ↦ u y` commutes with the creation modes of the currents. -/
theorem createOn_current (y : Y) (x : 𝔤) (m : ℕ) (v : Vacuum D k) :
    createOn D.invariant B y
        (mode ((affineVOA D k hk).Y (currentState D k x)) (-(m : ℤ) - 1) v) =
      mode ((B.toWeakModule D hk).YM (currentState D k x)) (-(m : ℤ) - 1)
        (createOn D.invariant B y v) := by
  rw [B.toWeakModule_current, ← createOn_op]
  exact congrArg (createOn D.invariant B y) (currentState_smul D hk x _ v)

end Creation

end

end VOA.AffineGeneral

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §3  The complex of a Weyl module -/

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F}

/-- The Weyl module `V^ℓ(F)` as a module of `V^ℓ(𝔰𝔩_N)`. -/
abbrev weylMod (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) :
    WeakModule (affineVOA (slD n) ℓ hℓ) (WeylModule (slD n).invariant ℓ σ) :=
  (weylSmooth (slD n).invariant (k := ℓ) σ).toWeakModule (slD n) hℓ

/-- The currents of `𝔰𝔩_N` on the Weyl module. -/
theorem weylMod_cur (x : sl (Fin (n + 2)) ℂ) (m : ℤ) :
    mode ((weylMod n ℓ hℓ σ).YM (cur n ℓ x)) m =
      (weylSmooth (slD n).invariant (k := ℓ) σ).op m x :=
  (weylSmooth (slD n).invariant (k := ℓ) σ).toWeakModule_current (slD n) hℓ x m

/-- The map `φ ↦ (u 𝟙 ↦ u φ)`, for the words `u` in the creation modes. -/
def weylR (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) :
    F →ₗ[ℂ] Vacuum (slD n) ℓ →ₗ[ℂ] WeylModule (slD n).invariant ℓ σ :=
  createOn (slD n).invariant (weylSmooth (slD n).invariant (k := ℓ) σ) ∘ₗ
    weylBottom (slD n).invariant (k := ℓ) σ

theorem weylR_vacuum (φ : F) : weylR n ℓ σ φ (affSVA n ℓ hℓ).vacuum =
    weylBottom (slD n).invariant (k := ℓ) σ φ := createOn_vacuum _ _

theorem weylR_cre (φ : F) (x : sl (Fin (n + 2)) ℂ) (m : ℕ) (v : Vacuum (slD n) ℓ) :
    weylR n ℓ σ φ (mode ((affSVA n ℓ hℓ).Y (cur n ℓ x)) (-(m : ℤ) - 1) v) =
      mode ((weylMod n ℓ hℓ σ).YM (cur n ℓ x)) (-(m : ℤ) - 1) (weylR n ℓ σ φ v) :=
  createOn_current (slD n) hℓ (weylSmooth (slD n).invariant (k := ℓ) σ)
    (weylBottom (slD n).invariant (k := ℓ) σ φ) x m v

theorem weylR_bottom (φ : F) (x : sl (Fin (n + 2)) ℂ) (m : ℕ) :
    mode ((weylMod n ℓ hℓ σ).YM (cur n ℓ x)) m (weylR n ℓ σ φ (affSVA n ℓ hℓ).vacuum) =
      if m = 0 then weylR n ℓ σ (σ x φ) (affSVA n ℓ hℓ).vacuum else 0 := by
  rw [weylR_vacuum, weylR_vacuum, weylMod_cur, weylSmooth_op,
    weylRep_loop_bottom (slD n).invariant σ (Int.natCast_nonneg m)]
  by_cases h : m = 0
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

section Complex

variable [FiniteDimensional ℂ F] {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)

theorem weyl_gradingHyp :
    TensorVA.TensorGradingHyp (weylGraded (slD n) hℓ hz).extension.toSuper (ghM n).W :=
  DSMor.tensorGradingHyp_of_natSupported _ _
    ((weylGraded (slD n) hℓ hz).extension_natSupported fun d hd => by
      rw [weylGraded_piece]
      exact weylPiece_eq_bot (slD n).invariant σ hd) (ghM n).supported

/-- **The data of the complex of the Weyl module** `V^ℓ(F)`: the square-zero extension of
`V^ℓ(𝔰𝔩_N)` by the Weyl module, tensored with the ghosts. -/
def weylData : Data (TensorVA.tensorSVA (weylGraded (slD n) hℓ hz).extension.toSuper (ghM n).W
    (DSMor.parityCompatible_toSuper _) (ghM n).compatible (weyl_gradingHyp n ℓ hℓ hz)) (n + 2) ℓ :=
  Data.ofModule (weylGraded (slD n) hℓ hz) (ghM n).W (ghM n).compatible (weyl_gradingHyp n ℓ hℓ hz)
    (ghM n).fields (rootEquiv n) ℓ (fun r s => cur n ℓ (proj (unit (r, s)))) (cur_J_J n ℓ hℓ)

/-- **The complex of the Weyl module `V^ℓ(F)`** is that of an induced module with the bottom `F`. -/
def weylInduced : (dsData n ℓ hℓ).Induced (weylData n ℓ hℓ hz) F :=
  Data.Induced.ofModule (weylGraded (slD n) hℓ hz) (ghM n).W (ghM n).compatible
    (ds_gradingHyp n ℓ hℓ) (weyl_gradingHyp n ℓ hℓ hz) (ghM n).fields (rootEquiv n) ℓ
    (fun r s => cur n ℓ (proj (unit (r, s)))) (cur_J_J n ℓ hℓ)
    (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) ℓ hℓ))
    (fun r s => σ (proj (unit (r, s)))) (weylR n ℓ σ)
    (fun φ r s m v => weylR_cre n ℓ hℓ φ (proj (unit (r, s))) m v)
    (fun φ r s m => weylR_bottom n ℓ hℓ φ (proj (unit (r, s))) m)
    (createOn_weyl_bijective ℓ (slD n).invariant σ).1

/-- **The space of the complex** is the copy of `V^ℓ(F) ⊗ ghosts` in the extension. -/
theorem weylInduced_space : (weylInduced n ℓ hℓ hz).space =
    LinearMap.range ((LinearMap.inr ℂ (Vacuum (slD n) ℓ)
      (WeylModule (slD n).invariant ℓ σ)).rTensor (ghM n).V) :=
  Data.Induced.ofModule_space (weylGraded (slD n) hℓ hz) (ghM n).W (ghM n).compatible
    (ds_gradingHyp n ℓ hℓ) (weyl_gradingHyp n ℓ hℓ hz) (ghM n).fields (rootEquiv n) ℓ
    (fun r s => cur n ℓ (proj (unit (r, s)))) (cur_J_J n ℓ hℓ)
    (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) ℓ hℓ))
    (fun r s => σ (proj (unit (r, s)))) (weylR n ℓ σ)
    (fun φ r s m v => weylR_cre n ℓ hℓ φ (proj (unit (r, s))) m v)
    (fun φ r s m => weylR_bottom n ℓ hℓ φ (proj (unit (r, s))) m)
    (createOn_weyl_bijective ℓ (slD n).invariant σ).1
    (createOn_weyl_bijective ℓ (slD n).invariant σ).2

omit [FiniteDimensional ℂ F] in
include hz in
/-- The energy of the Sugawara vector on the bottom of the Weyl module. -/
theorem weylMod_energy (φ : F) :
    mode ((weylMod n ℓ hℓ σ).YM (affineVOA (slD n) ℓ hℓ).conformalVector) 1
      (weylR n ℓ σ φ (affSVA n ℓ hℓ).vacuum) =
        ((2 * (ℓ + (slD n).h))⁻¹ * z) • weylR n ℓ σ φ (affSVA n ℓ hℓ).vacuum := by
  rw [weylR_vacuum]
  have h := weyl_energy_piece (slD n) hℓ hz (weylBottom_mem_piece (slD n).invariant (k := ℓ) σ φ)
  rw [Int.cast_zero, add_zero] at h
  exact h

/-- **The Sugawara vector is a scalar on the bottom of the complex.** -/
theorem weylInduced_energy (φ : F) :
    mode ((TensorVA.tensorSVA (weylGraded (slD n) hℓ hz).extension.toSuper (ghM n).W
      (DSMor.parityCompatible_toSuper _) (ghM n).compatible (weyl_gradingHyp n ℓ hℓ hz)).Y
        ((weylInduced n ℓ hℓ hz).ι
          ((affineVOA (slD n) ℓ hℓ).conformalVector ⊗ₜ[ℂ] (ghM n).W.vacuum))) 1
      ((weylInduced n ℓ hℓ hz).bot φ) =
        ((2 * (ℓ + (slD n).h))⁻¹ * z) • (weylInduced n ℓ hℓ hz).bot φ :=
  Data.Induced.ofModule_scalar (weylGraded (slD n) hℓ hz) (ghM n).W (ghM n).compatible
    (ds_gradingHyp n ℓ hℓ) (weyl_gradingHyp n ℓ hℓ hz) (ghM n).fields (rootEquiv n) ℓ
    (fun r s => cur n ℓ (proj (unit (r, s)))) (cur_J_J n ℓ hℓ)
    (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) ℓ hℓ))
    (fun r s => σ (proj (unit (r, s)))) (weylR n ℓ σ)
    (fun φ r s m v => weylR_cre n ℓ hℓ φ (proj (unit (r, s))) m v)
    (fun φ r s m => weylR_bottom n ℓ hℓ φ (proj (unit (r, s))) m)
    (createOn_weyl_bijective ℓ (slD n).invariant σ).1 (weylMod_energy n ℓ hℓ hz) φ

end Complex

end

end VOA.DSSln
