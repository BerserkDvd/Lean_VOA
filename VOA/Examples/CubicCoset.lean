/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CosetStressModes
import VOA.Examples.CubicDetection
import VOA.Core.DiagonalProjection
import VOA.Core.VacuumMoments

/-!
# Primary fields of weight three in diagonal cosets
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} {v : M} {w : N} (D : LieData κ ι)

variable (t : InvariantCubic 𝔤)
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (X : VacuumCurrents κ k V.vacuum) (Y : VacuumCurrents κ l W.vacuum)

/-- The cubic on the tensor product. -/
def tensorCubic (A : VacuumCurrents κ k v) (B : VacuumCurrents κ l w) : M ⊗[ℂ] N :=
  cubic D t (A.left w) (B.right v)

theorem tensorCubic_mem (hd : D.h ≠ 0) (A : VacuumCurrents κ k v) (B : VacuumCurrents κ l w) :
    tensorCubic D t A B ∈ (A.tensor B).invariants :=
  cubic_mem D t _ _ (tensor_commutes A B) hd

theorem tensorCubic_ne_zero (hv : V.vacuum ≠ 0) (hw : W.vacuum ≠ 0)
    {x y z : 𝔤} (ht : t.form z y x ≠ 0)
    (hk : k ≠ 0) (hk' : k + D.h ≠ 0) (hk'' : 2 * k + D.h ≠ 0)
    (hl : l ≠ 0) (hl' : l + D.h ≠ 0) (hl'' : 2 * l + D.h ≠ 0) :
    tensorCubic D t X Y ≠ 0 := by
  apply cubic_ne_zero D t _ _ (tensor_commutes X Y) _ ht hk hk' hk'' hl hl' hl''
  intro e
  have h := congrArg (DiagonalProjection.project (VacuumMoments.bra V hv)) e
  rw [DiagonalProjection.project_tmul, VacuumMoments.bra_vacuum, one_smul, map_zero] at h
  exact hw h

/-- The full primary equations for the modes of a specified state. -/
def PrimaryThree (U : SuperVertexAlgebra M) (ω u : M) : Prop :=
  mode (U.Y ω) 1 u = (3 : ℂ) • u ∧
    ∀ n : ℤ, 0 < n → mode (U.Y ω) (n + 1) u = 0

theorem tensorCubic_primary (hd : D.h ≠ 0)
    (rx : Realized V.toPreVertexAlgebra.toSuper X) (ry : Realized W.toPreVertexAlgebra.toSuper Y)
    (ha : ∀ n, X.Covariant (V.L n) n) (hb : ∀ n, Y.Covariant (W.L n) n) :
    PrimaryThree (ambient V W) (cosetOmega D V W X Y) (tensorCubic D t X Y) := by
  have e := coset_mode D V W X Y rx ry (tensorCubic_mem D t hd X Y)
  constructor
  · refine (e 0 (by decide)).trans ?_
    exact cubic_weight D t _ _ (ambientL_vacuum V W 0 le_rfl)
      (covariant_left X V W (ha 0)) (covariant_right Y V W (hb 0))
  · intro n hn
    rw [e n (by omega)]
    exact cubic_pos D t _ _ hn hd (tensor_commutes X Y)
      (ambientL_vacuum V W n (by omega)) (covariant_left X V W (ha n))
      (covariant_right Y V W (hb n))

/-- A nonzero vector killed by L₁ is independent of the derivative of a
quasi-primary weight-two vector, even at zero central charge. -/
theorem ne_derivative {ω u : M ⊗[ℂ] N}
    (hω : ambientL V W 0 ω = (2 : ℂ) • ω) (h₁ : ambientL V W 1 ω = 0)
    (hu : u ≠ 0) (hp : ambientL V W 1 u = 0) (a : ℂ) :
    u ≠ a • ambientL V W (-1) ω := by
  have hc := tensorConformal_virasoro V W 1 (-1)
  rw [LieRing.of_associative_ring_bracket] at hc
  norm_num only [Int.cast_one, Int.cast_neg, add_neg_cancel, zero_add,
    one_pow, sub_self, zero_div, zero_mul, zero_smul, ite_self, add_zero,
    sub_neg_eq_add, one_add_one_eq_two] at hc
  simp only [tensorConformal_mode] at hc
  have e := congrArg (fun f : End ℂ (M ⊗[ℂ] N) => f ω) hc
  change ambientL V W 1 (ambientL V W (-1) ω) - ambientL V W (-1) (ambientL V W 1 ω) =
    (2 : ℂ) • ambientL V W 0 ω at e
  rw [h₁, map_zero, sub_zero, hω] at e
  intro he
  rw [he, map_smul, e, smul_comm a, smul_comm a] at hp
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hz := (smul_eq_zero.mp ((smul_eq_zero.mp hp).resolve_left h2)).resolve_left h2
  exact hu (he.trans (by rw [← map_smul, hz, map_zero]))

end
end VOA.AffineGeneral.VacuumCurrents
