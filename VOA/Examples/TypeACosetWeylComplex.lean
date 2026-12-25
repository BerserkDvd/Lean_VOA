/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedCoefficientsMiura
import VOA.Examples.DSSlnWeylComplex
import VOA.Examples.GhostAugmentation
import VOA.Examples.TypeACosetCoefficients
import VOA.Examples.WeylModuleSln

/-!
# The complex of `V^k(F) ⊗ P`

Let `V^k(F)` be the Weyl module of a finite-dimensional representation `F` of `𝔰𝔩_N`, `N = n + 2`,
on which the Casimir operator is a scalar, and let `P` be an even vertex algebra with currents of
`𝔰𝔩_N` at level one (`SecondFactor`).  This file defines the diagonal currents of `V^k(F) ⊗ P`,
which have the level `k + 1` (`SecondFactor.weylDiag`), and their complex.  The Weyl module enters
through the square-zero extension of `V^k(𝔰𝔩_N)` by it, tensored with the ghosts, so that the
complex is that of an induced module with a second factor (`Examples.DSSlnInducedCoefficients`).

A vector of `V^k(F) ⊗ P` that is killed by the nonnegative modes of the diagonal currents of the
strictly upper triangular matrices gives a closed vector of ghost number zero
(`SecondFactor.weylEmb_mem`), and so has a Miura image (`SecondFactor.weylMiura`).

## Main declarations

* `SecondFactor.weylDiag`, `SecondFactor.weylDiag_tmul`.
* `SecondFactor.weylCplx`, `weylTen`, `weylClosed`, `weylMiura`.
* `SecondFactor.weylIn`, `weylEmb`, **`SecondFactor.weylEmb_mem`**, `Jhat_weylEmb`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl WeakModule
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

theorem tmul_add_congr {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {a a' x : X} {b b' y : Y} (h : a = a') (h' : b = b') :
    a ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] b = a' ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] b' := by rw [h, h']

namespace SecondFactor

variable {n : ℕ} {P : Type*} [AddCommGroup P] [Module ℂ P] (G : SecondFactor n P)
  (k : ℂ) (hk : k + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
  (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F)

/-! ## §1  The diagonal currents -/

/-- **The diagonal currents** on `V^k(F) ⊗ P`, at the level `k + 1`. -/
def weylDiag : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) (k + 1)
    ((0 : WeylModule (slD n).invariant k σ) ⊗ₜ[ℂ] G.alg.vacuum) :=
  (weylSmooth (slD n).invariant (k := k) σ).currents.tensor G.currents

variable {σ}

theorem weylDiag_tmul (m : ℤ) (x : sl (Fin (n + 2)) ℂ) (u : WeylModule (slD n).invariant k σ)
    (y : P) : (G.weylDiag k σ).op m x (u ⊗ₜ[ℂ] y) =
      (weylSmooth (slD n).invariant (k := k) σ).op m x u ⊗ₜ[ℂ] y +
        u ⊗ₜ[ℂ] G.currents.op m x y := rfl

variable [FiniteDimensional ℂ F] {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-! ## §2  The complex -/

/-- The square-zero extension of `V^k(𝔰𝔩_N)` by the Weyl module. -/
abbrev _root_.VOA.DSSln.weylExt :
    SuperVertexAlgebra (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) :=
  (weylGraded (slD n) hk hz).extension.toSuper

/-- The extension tensored with the ghosts. -/
abbrev _root_.VOA.DSSln.weylSVA : SuperVertexAlgebra
    ((Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] (ghM n).V) :=
  TensorVA.tensorSVA (weylExt k hk hz) (ghM n).W (DSMor.parityCompatible_toSuper _)
    (ghM n).compatible (weyl_gradingHyp n k hk hz)

theorem _root_.VOA.DSSln.weylExt_supported : DSMor.NatSupported (weylExt k hk hz).grading :=
  (weylGraded (slD n) hk hz).extension_natSupported fun d hd => by
    rw [weylGraded_piece]
    exact weylPiece_eq_bot (slD n).invariant σ hd

theorem _root_.VOA.DSSln.weylSVA_compatible : TensorVA.ParityCompatible (weylSVA k hk hz) :=
  parityCompatible_tensorSVA _ _ _ _ _

theorem weylHyp : TensorVA.TensorGradingHyp (weylSVA k hk hz) G.alg :=
  DSMor.tensorGradingHyp_of_natSupported _ _
    (natSupported_tensorSVA _ _ _ _ _ (weylExt_supported k hk hz) (ghM n).supported) G.supported

/-- The super vertex algebra of the complex. -/
abbrev weylCplx : SuperVertexAlgebra
    (((Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] (ghM n).V) ⊗[ℂ] P) :=
  TensorVA.tensorSVA (weylSVA k hk hz) G.alg (weylSVA_compatible k hk hz) G.compatible
    (G.weylHyp k hk hz)

/-- **The data of the complex** of the diagonal currents of `V^k(F) ⊗ P`. -/
def weylTen : Data (G.weylCplx k hk hz) (n + 2) (k + 1) :=
  (weylData n k hk hz).tensorRight (weylSVA k hk hz) G.alg (weylSVA_compatible k hk hz)
    G.compatible (G.weylHyp k hk hz) G.translation 1 G.J G.J_even G.J_J

/-- **The closed vectors of ghost number zero** of the complex of `V^k(F) ⊗ P`. -/
def weylClosed : Submodule ℂ
    (((Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] (ghM n).V) ⊗[ℂ] P) :=
  (weylInduced n k hk hz).closedTen G.alg (dsSVA_compatible n k hk) (weylSVA_compatible k hk hz)
    G.compatible (G.gradingHyp k hk) (G.weylHyp k hk hz) G.translation 1 G.J G.J_even G.J_J

/-- **The Miura map on the closed vectors**, for a linear form on `F`. -/
def weylMiura (ε : F →ₗ[ℂ] ℂ) : G.weylClosed k hk hz →ₗ[ℂ] FockN (n + 2) ⊗[ℂ] P :=
  (weylInduced n k hk hz).closedMiura G.alg (dsSVA_compatible n k hk) (weylSVA_compatible k hk hz)
    G.compatible (G.gradingHyp k hk) (G.weylHyp k hk hz) G.translation 1 G.J G.J_even G.J_J
    (dsData_free n k hk) ε

/-! ## §3  The vectors without ghosts -/

/-- The inclusion of `V^k(F) ⊗ P` in the extension tensored with `P`. -/
abbrev weylIn (P : Type*) [AddCommGroup P] [Module ℂ P] (k : ℂ)
    (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) : WeylModule (slD n).invariant k σ ⊗[ℂ] P →ₗ[ℂ]
      (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] P :=
  (LinearMap.inr ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P

/-- **The embedding of `V^k(F) ⊗ P` in the complex**: the vectors without ghosts. -/
def weylEmb (P : Type*) [AddCommGroup P] [Module ℂ P] (k : ℂ)
    (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) : WeylModule (slD n).invariant k σ ⊗[ℂ] P →ₗ[ℂ]
      ((Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] (ghM n).V) ⊗[ℂ] P :=
  insertMid _ P (ghM n).W.vacuum ∘ₗ weylIn P k σ

omit [FiniteDimensional ℂ F] in
theorem weylEmb_tmul (u : WeylModule (slD n).invariant k σ) (y : P) :
    weylEmb P k σ (u ⊗ₜ[ℂ] y) = (((0 : Vacuum (slD n) k), u) ⊗ₜ[ℂ] (ghM n).W.vacuum) ⊗ₜ[ℂ] y :=
  rfl

/-- The modes of the diagonal currents on the extension tensored with `P`. -/
theorem diagMode_weylIn (r s : Fin (n + 2)) (m : ℤ) (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    diagMode (weylExt k hk hz) G.alg (fun r s => (cur n k (proj (unit (r, s))), 0)) G.J r s m
      (weylIn P k σ u) = weylIn P k σ ((G.weylDiag k σ).op m (proj (unit (r, s))) u) := by
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u y =>
    have h1 : mode ((weylExt k hk hz).Y (cur n k (proj (unit (r, s))), 0)) m
        ((0 : Vacuum (slD n) k), u) =
          (0, (weylSmooth (slD n).invariant (k := k) σ).op m (proj (unit (r, s))) u) := by
      refine ((weylGraded (slD n) hk hz).extension_mode_inl _ _ m).trans (Prod.ext (map_zero _) ?_)
      exact LinearMap.congr_fun (weylMod_cur n k hk (proj (unit (r, s))) m) u
    have h2 : mode (G.alg.Y (G.J r s)) m y = G.currents.op m (proj (unit (r, s))) y :=
      LinearMap.congr_fun (G.J_mode r s m) y
    have h3 : weylIn P k σ ((G.weylDiag k σ).op m (proj (unit (r, s))) (u ⊗ₜ[ℂ] y)) =
        ((0 : Vacuum (slD n) k), (weylSmooth (slD n).invariant (k := k) σ).op m
          (proj (unit (r, s))) u) ⊗ₜ[ℂ] y +
            ((0 : Vacuum (slD n) k), u) ⊗ₜ[ℂ] G.currents.op m (proj (unit (r, s))) y :=
      LinearMap.map_add (weylIn P k σ) _ _
    exact (tmul_add_congr (x := ((0 : Vacuum (slD n) k), u)) (y := y) h1 h2).trans h3.symm

theorem _root_.VOA.DSSln.weylExt_even
    (x : Vacuum (slD n) k × WeylModule (slD n).invariant k σ) :
    x ∈ (weylExt k hk hz).parity 0 := DSMor.mem_parity_zero_toSuper _ x

/-- **The vectors killed by the nonnegative modes of the diagonal currents of the strictly upper
triangular matrices are closed.** -/
theorem weylEmb_mem {u : WeylModule (slD n).invariant k σ ⊗[ℂ] P}
    (hu : u ∈ upper (G.weylDiag k σ)) :
    weylEmb P k σ u ∈ G.weylClosed k hk hz := by
  refine ⟨?_, LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
  · clear hu
    induction u with
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | tmul u y =>
      refine (weylInduced n k hk hz).tmul_mem_space G.alg (dsSVA_compatible n k hk)
        (weylSVA_compatible k hk hz) G.compatible (G.gradingHyp k hk) (G.weylHyp k hk hz)
        G.translation 1 G.J G.J_even G.J_J ?_ y
      rw [weylInduced_space]
      exact ⟨u ⊗ₜ (ghM n).W.vacuum, rfl⟩
  · exact Q_insertMid_eq_zero (weylExt k hk hz) (ghM n).W G.alg (DSMor.parityCompatible_toSuper _)
      (ghM n).compatible (weyl_gradingHyp n k hk hz) (weylSVA_compatible k hk hz) G.compatible
      (G.weylHyp k hk hz) (weylGraded (slD n) hk hz).extensionTranslation (ghM n).fields
      (rootEquiv n) k (fun r s => (cur n k (proj (unit (r, s))), 0))
      (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
      (extension_j_j (weylGraded (slD n) hk hz) k (fun r s => cur n k (proj (unit (r, s))))
        (cur_J_J n k hk)) G.translation 1 G.J G.J_even G.J_J (weylExt_even k hk hz)
      (fun r s hrs m hm => (G.diagMode_weylIn k hk hz r s m u).trans
        ((congrArg (weylIn P k σ) (hu r s hrs m hm)).trans (map_zero _)))
  · exact Gh_insertMid (weylExt k hk hz) (ghM n).W G.alg (DSMor.parityCompatible_toSuper _)
      (ghM n).compatible (weyl_gradingHyp n k hk hz) (weylSVA_compatible k hk hz) G.compatible
      (G.weylHyp k hk hz) (weylGraded (slD n) hk hz).extensionTranslation (ghM n).fields
      (rootEquiv n) (fun r s => (cur n k (proj (unit (r, s))), 0))
      (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
      (extension_j_j (weylGraded (slD n) hk hz) k (fun r s => cur n k (proj (unit (r, s))))
        (cur_J_J n k hk)) G.translation 1 G.J G.J_even G.J_J (weylExt_even k hk hz) _

/-- The nonnegative modes of the diagonal hatted currents on the vectors without ghosts. -/
theorem Jhat_weylEmb (r s : Fin (n + 2)) {m : ℤ} (hm : 0 ≤ m)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    mode ((G.weylCplx k hk hz).Y ((G.weylTen k hk hz).Jhat r s)) m (weylEmb P k σ u) =
      weylEmb P k σ ((G.weylDiag k σ).op m (proj (unit (r, s))) u) :=
  (Jhat_mode_insertMid (weylExt k hk hz) (ghM n).W G.alg (DSMor.parityCompatible_toSuper _)
      (ghM n).compatible (weyl_gradingHyp n k hk hz) (weylSVA_compatible k hk hz) G.compatible
      (G.weylHyp k hk hz) (weylGraded (slD n) hk hz).extensionTranslation (ghM n).fields
      (rootEquiv n) k (fun r s => (cur n k (proj (unit (r, s))), 0))
      (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
      (extension_j_j (weylGraded (slD n) hk hz) k (fun r s => cur n k (proj (unit (r, s))))
        (cur_J_J n k hk)) G.translation 1 G.J G.J_even G.J_J (weylExt_even k hk hz) r s hm
      (weylIn P k σ u)).trans
    (congrArg (insertMid _ P (ghM n).W.vacuum) (G.diagMode_weylIn k hk hz r s m u))

end SecondFactor

end

end VOA.DSSln
