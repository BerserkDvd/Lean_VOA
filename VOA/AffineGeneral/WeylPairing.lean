/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.CurrentTwist
import VOA.AffineGeneral.SmoothEnergy

/-!
# Contravariant pairings of Weyl modules

Let `θ` be a homomorphism of the Lie algebra `𝔤` that preserves the invariant form, and let `E`,
`E'` be representations of `𝔤` with a pairing `b : E × E' → ℂ` such that
`b(xe, e') = −b(e, (θx)e')`.  This file extends `b` to a pairing of the Weyl modules `V^k(E)` and
`V^k(E')` with

  `B(x₍ₙ₎u, v) = −B(u, (θx)₍₋ₙ₎v)`   (`weylPairing`, `weylPairing_op`).

For `θ = 1` and the dual representation `E'` of `E` it gives a map from `V^k(E)` to the
contragredient module of `V^k(E')`; for the Chevalley involution it is the contravariant form in the
sense of Shapovalov.

* The pairing is contravariant for all states of the affine vertex algebra `V^k(𝔤)`
  (`weylPairing_contravariant`).
* If `V^k(E)` is irreducible and `b ≠ 0`, no nonzero vector of `V^k(E)` pairs to zero with all of
  `V^k(E')` (`weylPairing_injective`).

## The construction

The dual space of `V^k(E')` has operators with the relations of the affine Lie algebra at the same
level, `(x₍ₙ₎f)(v) = −f((θx)₍₋ₙ₎v)` (`dualOp`).  The projection of `V^k(E')` to its bottom, composed
with `b`, maps `E` to vectors of this space that satisfy the highest weight condition, and the
universal property of the Weyl module extends this map.  The dual space is not a smooth module, so
the universal property is needed without the smoothness (`weylLiftOf`).

## Main declarations

* `weylLiftOf`, `bottomProj`, `dualOp`, `dualOp_comm`.
* **`weylPairing`**, `weylPairing_bottom`, `weylPairing_op`, `weylRep_ell0_op`, `weylPairing_ell0`.
* `weylOrd` — a Weyl module as an ordinary module.
* **`weylPairing_contravariant`**, **`weylPairing_injective`**.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VOA.AffineGeneral

open Module (End Dual)
open Finsupp
open VOA.AffineLie VOA.PBWTheorem VacuumCurrents

noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
  (hκ : κ.IsInvariant) {k : ℂ}

/-! ## §1  The universal property for currents that are not smooth -/

section Lift

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {X : Type*}
  [AddCommGroup X] [Module ℂ X] (op : ℤ → 𝔤 →ₗ[ℂ] End ℂ X)
  (hop : ∀ (m n : ℤ) (x y : 𝔤) (u : X), op m x (op n y u) = op n y (op m x u) +
    op (m + n) ⁅x, y⁆ u + (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • u)
  {j : E →ₗ[ℂ] X} (h0 : ∀ x e, op 0 x (j e) = j (ρ x e))
  (hpos : ∀ (n : ℤ) (x : 𝔤) (e : E), 0 < n → op n x (j e) = 0)

/-- **The universal property of the Weyl module**, for operators with the relations of the affine
Lie algebra: the statement of `weylLift` without the condition that on every vector the modes of
large index vanish. -/
def weylLiftOf : WeylModule hκ k ρ →ₗ[ℂ] X :=
  loopEval X ∘ₗ indLift (loopRep hκ op hop) (Finsupp.lsingle 0 ∘ₗ j) fun Z e => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply, lsingle_apply,
      loopRep_single_of_nonneg hκ op hop Z.2 fun n x hn => hpos n x e hn, h0]
    change _ = single 0 (j (ρ (Z.1.carrier.1 0) e + (k * Z.1.carrier.2.1) • e))
    rw [map_add, map_smul]

theorem weylLiftOf_bottom (e : E) :
    weylLiftOf hκ op hop h0 hpos (weylBottom hκ ρ e) = j e := by
  refine (congrArg (loopEval X) (indLift_bottom _ _ _ e)).trans ?_
  rw [LinearMap.comp_apply, lsingle_apply, loopEval_single]

theorem weylLiftOf_op (n : ℤ) (x : 𝔤) (u : WeylModule hκ k ρ) :
    weylLiftOf hκ op hop h0 hpos ((weylSmooth hκ ρ).op n x u) =
      op n x (weylLiftOf hκ op hop h0 hpos u) := by
  refine (congrArg (loopEval X) (indLift_rep _ _ _ (ofLoop κ hκ x n) u)).trans ?_
  rw [loopRep_ofLoop, loopEval_loopOp]
  rfl

end Lift

/-! ## §2  The projection to the bottom -/

section Projection

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E)

/-- **The projection of a Weyl module to its bottom**, along the pieces of positive degree. -/
def bottomProj : WeylModule hκ k ρ →ₗ[ℂ] E :=
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  Finsupp.lapply 0 ∘ₗ (weylEquiv hκ ρ (Module.Basis.ofVectorSpace ℂ 𝔤)).toLinearMap

theorem bottomProj_bottom (e : E) : bottomProj hκ (k := k) ρ (weylBottom hκ ρ e) = e := by
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  have h := weylEquiv_symm_single hκ (k := k) ρ (Module.Basis.ofVectorSpace ℂ 𝔤) 0 e
  rw [Multiset.sort_zero, weylWord_nil, LinearEquiv.symm_apply_eq] at h
  change weylEquiv hκ ρ (Module.Basis.ofVectorSpace ℂ 𝔤) (weylBottom hκ ρ e) 0 = e
  rw [← h, single_eq_same]

theorem bottomProj_of_mem {d : ℤ} (hd : d ≠ 0) {u : WeylModule hκ k ρ}
    (hu : u ∈ weylPiece hκ ρ d) : bottomProj hκ ρ u = 0 := by
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  refine weylEquiv_eq_zero hκ ρ (Module.Basis.ofVectorSpace ℂ 𝔤) hu ?_
  change ((0 : ℕ) : ℤ) ≠ d
  exact fun h => hd h.symm

/-- The creation modes have no component in the bottom. -/
theorem bottomProj_op_neg {n : ℤ} (hn : n < 0) (x : 𝔤) (u : WeylModule hκ k ρ) :
    bottomProj hκ ρ ((weylSmooth hκ ρ).op n x u) = 0 := by
  have hu : u ∈ ⨆ d : ℕ, weylPiece hκ ρ d := by
    rw [iSup_weylPiece]
    exact Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | mem d u hu => exact bottomProj_of_mem hκ ρ (by omega) (weylSmooth_op_mem hκ ρ hu n x)
  | zero => rw [map_zero, map_zero]
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]

/-- The projection to the bottom intertwines the zero modes. -/
theorem bottomProj_op_zero (x : 𝔤) (u : WeylModule hκ k ρ) :
    bottomProj hκ ρ ((weylSmooth hκ ρ).op 0 x u) = ρ x (bottomProj hκ ρ u) := by
  have hu : u ∈ ⨆ d : ℕ, weylPiece hκ ρ d := by
    rw [iSup_weylPiece]
    exact Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | mem d u hu =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.cast_zero, weylPiece_zero] at hu
      obtain ⟨e, rfl⟩ := hu
      rw [(weylBottom_isBottomMap hκ ρ).zero_mode, bottomProj_bottom, bottomProj_bottom]
    · have h1 := weylSmooth_op_mem hκ ρ hu 0 x
      rw [bottomProj_of_mem hκ ρ (by omega) h1, bottomProj_of_mem hκ ρ (by omega) hu, map_zero]
  | zero => simp only [map_zero]
  | add u v _ _ hu hv => simp only [map_add, hu, hv]

end Projection

/-! ## §3  The dual currents -/

section DualCurrents

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (A : SmoothModule κ k X) (θ : 𝔤 →ₗ⁅ℂ⁆ 𝔤)

/-- **The currents on the dual space** of a smooth module, twisted by `θ`:
`(x₍ₙ₎f)(u) = −f((θx)₍₋ₙ₎u)`. -/
def dualOp (n : ℤ) : 𝔤 →ₗ[ℂ] End ℂ (Dual ℂ X) where
  toFun x := -(A.op (-n) (θ x)).dualMap
  map_add' x y := by
    refine LinearMap.ext fun f => LinearMap.ext fun u => ?_
    change -f (A.op (-n) (θ (x + y)) u) = -f (A.op (-n) (θ x) u) + -f (A.op (-n) (θ y) u)
    rw [map_add, map_add, LinearMap.add_apply, map_add, neg_add]
  map_smul' c x := by
    refine LinearMap.ext fun f => LinearMap.ext fun u => ?_
    change -f (A.op (-n) (θ (c • x)) u) = c • -f (A.op (-n) (θ x) u)
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_neg]

theorem dualOp_apply (n : ℤ) (x : 𝔤) (f : Dual ℂ X) (u : X) :
    dualOp A θ n x f u = -f (A.op (-n) (θ x) u) := rfl

include hκ in
/-- The dual currents satisfy the relations of the affine Lie algebra at the same level, if `θ`
preserves the form. -/
theorem dualOp_comm (hθ : ∀ x y, κ (θ x) (θ y) = κ x y) (m n : ℤ) (x y : 𝔤) (f : Dual ℂ X) :
    dualOp A θ m x (dualOp A θ n y f) = dualOp A θ n y (dualOp A θ m x f) +
      dualOp A θ (m + n) ⁅x, y⁆ f + (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • f := by
  refine LinearMap.ext fun u => ?_
  have h := A.comm (-n) (-m) (θ y) (θ x) u
  rw [← LieHom.map_lie, hθ, hκ.symm y x, ← lie_skew y x, map_neg, map_neg,
    show -n + -m = -(m + n) by ring] at h
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, dualOp_apply, dualOp_apply,
    neg_neg, h, dualOp_apply, dualOp_apply, neg_neg, dualOp_apply, map_add, map_add, map_smul,
    LinearMap.neg_apply, map_neg]
  congr 2
  by_cases h0 : m + n = 0
  · rw [ite_eq_left h0, ite_eq_left (by omega), show n = -m by omega]
    push_cast
    ring
  · rw [ite_eq_right h0, ite_eq_right (by omega)]

end DualCurrents

/-! ## §4  The pairing of two Weyl modules -/

section Pairing

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {ρ' : 𝔤 →ₗ⁅ℂ⁆ End ℂ E'} (θ : 𝔤 →ₗ⁅ℂ⁆ 𝔤)
  (hθ : ∀ x y, κ (θ x) (θ y) = κ x y) (b : E →ₗ[ℂ] E' →ₗ[ℂ] ℂ)
  (hb : ∀ x e e', b (ρ x e) e' = -b e (ρ' (θ x) e'))

/-- **The contravariant pairing of two Weyl modules** `V^k(E)` and `V^k(E')`, twisted by `θ`, given
by a pairing `b` of the representations with `b(xe, e') = −b(e, (θx)e')`. -/
def weylPairing : WeylModule hκ k ρ →ₗ[ℂ] WeylModule hκ k ρ' →ₗ[ℂ] ℂ :=
  weylLiftOf hκ (dualOp (weylSmooth hκ (k := k) ρ') θ) (dualOp_comm hκ _ θ hθ)
    (j := (bottomProj hκ ρ').dualMap ∘ₗ b)
    (fun x e => LinearMap.ext fun u => by
      change -b e (bottomProj hκ ρ' ((weylSmooth hκ ρ').op (-0) (θ x) u)) =
        b (ρ x e) (bottomProj hκ ρ' u)
      rw [neg_zero, bottomProj_op_zero, hb])
    fun n x e hn => LinearMap.ext fun u => by
      change -b e (bottomProj hκ ρ' ((weylSmooth hκ ρ').op (-n) (θ x) u)) = 0
      rw [bottomProj_op_neg hκ ρ' (by omega), map_zero, neg_zero]

theorem weylPairing_bottom (e : E) (u : WeylModule hκ k ρ') :
    weylPairing hκ θ hθ b hb (weylBottom hκ ρ e) u = b e (bottomProj hκ ρ' u) :=
  LinearMap.congr_fun (weylLiftOf_bottom _ _ _ _ _ e) u

/-- **The currents are adjoint up to the twist.** -/
theorem weylPairing_op (n : ℤ) (x : 𝔤) (u : WeylModule hκ k ρ) (v : WeylModule hκ k ρ') :
    weylPairing hκ θ hθ b hb ((weylSmooth hκ ρ).op n x u) v =
      -weylPairing hκ θ hθ b hb u ((weylSmooth hκ ρ').op (-n) (θ x) v) :=
  LinearMap.congr_fun (weylLiftOf_op _ _ _ _ _ n x u) v

/-- The commutator of the derivation with the currents. -/
theorem weylRep_ell0_op (n : ℤ) (x : 𝔤) (u : WeylModule hκ k ρ) :
    weylRep hκ ρ (ell0 κ hκ) ((weylSmooth hκ ρ).op n x u) =
      (weylSmooth hκ ρ).op n x (weylRep hκ ρ (ell0 κ hκ) u) +
        (n : ℂ) • (weylSmooth hκ ρ).op n x u := by
  have hu : u ∈ ⨆ d : ℕ, weylPiece hκ ρ d := by
    rw [iSup_weylPiece]
    exact Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | mem d u hu =>
    have h1 := (mem_weylPiece hκ ρ).mp (weylSmooth_op_mem hκ ρ hu n x)
    rw [h1, (mem_weylPiece hκ ρ).mp hu, map_smul]
    push_cast
    module
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add u v _ _ hu hv => simp only [map_add, hu, hv, smul_add]; abel

/-- **The derivation is self-adjoint** for the pairing of two Weyl modules: the pairing respects the
degrees. -/
theorem weylPairing_ell0 (u : WeylModule hκ k ρ) (v : WeylModule hκ k ρ') :
    weylPairing hκ θ hθ b hb (weylRep hκ ρ (ell0 κ hκ) u) v =
      weylPairing hκ θ hθ b hb u (weylRep hκ ρ' (ell0 κ hκ) v) := by
  let S : Submodule ℂ (WeylModule hκ k ρ) :=
    LinearMap.eqLocus (weylPairing hκ θ hθ b hb ∘ₗ weylRep hκ ρ (ell0 κ hκ))
      ((weylRep hκ ρ' (ell0 κ hκ)).dualMap ∘ₗ weylPairing hκ θ hθ b hb)
  have hS : S = ⊤ := by
    refine weyl_current_induction hκ ρ (fun e => ?_) fun n x u hu => ?_
    · refine LinearMap.ext fun v => ?_
      change weylPairing hκ θ hθ b hb (weylRep hκ ρ (ell0 κ hκ) (weylBottom hκ ρ e)) v =
        weylPairing hκ θ hθ b hb (weylBottom hκ ρ e) (weylRep hκ ρ' (ell0 κ hκ) v)
      rw [weylRep_ell0_bottom, map_zero, LinearMap.zero_apply, weylPairing_bottom]
      have hv : v ∈ ⨆ d : ℕ, weylPiece hκ ρ' d := by
        rw [iSup_weylPiece]
        exact Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | mem d v hv =>
        rw [(mem_weylPiece hκ ρ').mp hv, map_smul]
        by_cases hd : d = 0
        · rw [hd, Nat.cast_zero, Int.cast_zero, neg_zero, zero_smul, map_zero]
        · rw [bottomProj_of_mem hκ ρ' (by exact_mod_cast hd) hv, smul_zero, map_zero]
      | zero => simp only [map_zero]
      | add v w _ _ hv hw => simp only [map_add, ← hv, ← hw, add_zero]
    · refine LinearMap.ext fun v => ?_
      have hu' : ∀ v, weylPairing hκ θ hθ b hb (weylRep hκ ρ (ell0 κ hκ) u) v =
          weylPairing hκ θ hθ b hb u (weylRep hκ ρ' (ell0 κ hκ) v) := LinearMap.congr_fun hu
      change weylPairing hκ θ hθ b hb (weylRep hκ ρ (ell0 κ hκ) ((weylSmooth hκ ρ).op n x u)) v =
        weylPairing hκ θ hθ b hb ((weylSmooth hκ ρ).op n x u) (weylRep hκ ρ' (ell0 κ hκ) v)
      rw [weylRep_ell0_op, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        weylPairing_op, weylPairing_op, weylPairing_op, hu', weylRep_ell0_op, map_add, map_smul]
      push_cast
      simp only [smul_eq_mul]
      ring
  have h1 : u ∈ S := hS ▸ Submodule.mem_top
  exact LinearMap.congr_fun h1 v

end Pairing

/-! ## §5  Contravariance -/

section Contravariance

universe u v

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
  [FiniteDimensional ℂ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LieData κ ι) {k : ℂ}
  (hk : k + D.h ≠ 0) {E : Type v} {E' : Type u} [AddCommGroup E] [Module ℂ E] [AddCommGroup E']
  [Module ℂ E'] {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {ρ' : 𝔤 →ₗ⁅ℂ⁆ End ℂ E'} (θ : 𝔤 →ₗ⁅ℂ⁆ 𝔤)
  (hθ : ∀ x y, κ (θ x) (θ y) = κ x y) (b : E →ₗ[ℂ] E' →ₗ[ℂ] ℂ)
  (hb : ∀ x e e', b (ρ x e) e' = -b e (ρ' (θ x) e'))

/-- **A Weyl module is an ordinary module** of the affine vertex algebra, if the representation is
finite-dimensional and the Casimir operator is a scalar on it. -/
def weylOrd [FiniteDimensional ℂ E'] {c : ℂ} (hc : ∀ e, repCasimir D ρ' e = c • e) :
    OrdVModule (affineVOA D k hk) (WeylModule D.invariant k ρ') :=
  OrdVModule.ofEnergy ((weylSmooth D.invariant ρ').toWeakModule D hk) ((2 * (k + D.h))⁻¹ * c)
    (fun d : ℕ => weylPiece D.invariant ρ' d)
    (fun d x hx => by
      have h := weyl_energy_piece D hk hc hx
      rwa [Int.cast_natCast] at h)
    (iSup_weylPiece D.invariant ρ') fun d => finite_weylPiece D.invariant ρ' d

/-- **The pairing of two Weyl modules is contravariant** for all states of the affine vertex
algebra. -/
theorem weylPairing_contravariant [FiniteDimensional ℂ E'] {c : ℂ}
    (hc : ∀ e, repCasimir D ρ' e = c • e) :
    Contravariant ((weylSmooth D.invariant (k := k) ρ).toWeakModule D hk)
      ((weylSmooth D.invariant (k := k) ρ').toWeakModule D hk) (vacuumTwist D θ hθ k)
      (weylPairing D.invariant θ hθ b hb) :=
  contravariant_of_generators (N := weylOrd D hk hc) (affineVOA_generatedBy D hk)
    (vacuumTwist_isTwist D θ hθ hk) (by
      rintro _ ⟨x, rfl⟩
      refine ⟨1, currentState_mem_grading D k x, isContra_of_current ?_ ?_ fun n u v => ?_⟩
      · rw [vacuumTwist_current]
        exact currentState_mem_grading D k (θ x)
      · rw [vacuumTwist_current]
        exact affine_qp D k hk _ (currentState_mem_grading D k (θ x))
      · rw [SmoothModule.toWeakModule_current, vacuumTwist_current]
        change _ = -weylPairing D.invariant θ hθ b hb u (mode (((weylSmooth D.invariant
          (k := k) ρ').toWeakModule D hk).YM (currentState D k (θ x))) (-n) v)
        rw [SmoothModule.toWeakModule_current]
        exact weylPairing_op _ _ _ _ _ n x u v)

/-- **The pairing is nondegenerate** in the first argument, if the first Weyl module is irreducible
and the pairing of the representations is not zero. -/
theorem weylPairing_injective
    (hirr : ((weylSmooth D.invariant (k := k) ρ).toWeakModule D hk).IsIrreducible) (hne : b ≠ 0) :
    Function.Injective (weylPairing D.invariant (k := k) θ hθ b hb) := by
  have h1 := (((weylSmooth D.invariant (k := k) ρ).irreducible_iff D hk).mp hirr).2
    (LinearMap.ker (weylPairing D.invariant θ hθ b hb)) fun n x u hu => by
      refine LinearMap.mem_ker.mpr (LinearMap.ext fun v => ?_)
      rw [weylPairing_op, LinearMap.mem_ker.mp hu, LinearMap.zero_apply, neg_zero,
        LinearMap.zero_apply]
  refine LinearMap.ker_eq_bot.mp (h1.resolve_right fun h => hne ?_)
  refine LinearMap.ext fun e => LinearMap.ext fun e' => ?_
  have h2 : weylBottom D.invariant (k := k) ρ e ∈
      LinearMap.ker (weylPairing D.invariant (k := k) θ hθ b hb) := h ▸ Submodule.mem_top
  have h3 := LinearMap.congr_fun (LinearMap.mem_ker.mp h2) (weylBottom D.invariant ρ' e')
  rwa [weylPairing_bottom, bottomProj_bottom] at h3

end Contravariance

end

end VOA.AffineGeneral
