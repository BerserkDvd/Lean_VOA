/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeDiagonal
import VOA.Examples.GhostPowerEnergy
import VOA.Examples.Sl2RelativeComparison

/-!
# The tensor-product comparison for a general current action

The energy identity gives a homotopy on the complement of energy zero.
The horizontal ghost constraints remove extra zero-weight states. The
surviving representatives are precisely the invariant matter states
tensored with both vacua. See Notes/AffineGauging.md.
-/

namespace VOA.AffineGeneral.Gauging
open Sl2SemiInfinite ComplexFermion VacuumCurrents
open Module (End)
open scoped TensorProduct
noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N R : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup R] [Module ℂ R] {k l : ℂ}
open VOA.RelativeCochain VOA.RelativeCochain.Spectral
open RelativeEnergy (GhostPower)
variable {n : ℕ} {U : Space M} {W : Space N}
    (D : LieData κ (Fin n)) (X : Action U κ k) (Z : Action W κ l)
    (P : GhostPower n) (hl : k + l = -(2 * D.h)) (hk : k + D.h ≠ 0)


abbrev ghostSpace : Space P.space := ⟨P.sva,P.cov,P.par,P.nat⟩

def Action.energy (D : LieData κ ι) (X : Action U κ k) : End ℂ M :=
  mode (U.va.Y (sugawara D X.C)) 1

theorem Action.even_sugawara : sugawara D X.C ∈ U.va.parity 0 := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  rw [← X.real (-1) (D.basis i)]
  exact U.va.parity_mode _ (X.even _) _ (X.even _) (-1)

/-- The auxiliary Sugawara action with one-dimensional ground space. -/
structure Auxiliary (D : LieData κ (Fin n)) (Z : Action W κ l) where
  ground : Ground ℂ N Empty
  vac : ground.vac = W.va.vacuum
  energy : Z.energy D = ground.H

local notation "T" => U.tensor W
local notation "B" => ghostSpace P
local notation "A" => gauge D (X.tensor Z) B P.fields hl
local notation "L" => dual («B» := B) D X Z P.fields hl hk
local notation "S" => X.C.invariants

variable (H : Auxiliary D Z)

def insertion (hl : k + l = -(2 * D.h)) (H : Auxiliary D Z) :
    Gauge.Insertion (gauge D (X.tensor Z) (ghostSpace P) P.fields hl) S where
  embed := ((TensorProduct.mk ℂ _ _).flip P.sva.vacuum).comp
    (((TensorProduct.mk ℂ _ _).flip W.va.vacuum).comp X.C.invariants.subtype)
  inj := by
    intro x y e
    change ((x.val ⊗ₜ[ℂ] W.va.vacuum) ⊗ₜ[ℂ] P.sva.vacuum) =
      ((y.val ⊗ₜ[ℂ] W.va.vacuum) ⊗ₜ[ℂ] P.sva.vacuum) at e
    have t := congrArg (fun z => right H.ground.ε (right P.ground.ε z)) e
    have ep : P.ground.ε P.sva.vacuum = 1 := P.ground.norm
    simp only [right_pure, ep, ← H.vac, H.ground.norm, one_smul] at t
    exact Subtype.ext t
  bare x := bare T B P.fields _
  singlet x a m hm := by
    have e := K_tmul (W := ghostSpace P) P.fields D (X.tensor Z) hl a m
      (x.val ⊗ₜ[ℂ] W.va.vacuum) P.sva.vacuum
    erw [tensor_tmul X.C Z.C m (D.basis a), x.property m hm, Z.C.vacuum m hm,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, TensorProduct.zero_tmul] at e
    exact e

local notation "I" => insertion D X Z P hl H

def model : Realization (A).rel S H.ground P.ground where
  embed := (A).relative.subtype
  faithful := Submodule.subtype_injective _
  horizontal x a := by
    apply RelativeEnergy.unsigned (T).va
    have e := (((A).mem_relative _).mp x.2).1 a
    change TensorVA.tenY (T).va P.sva ((T).va.vacuum ⊗ₜ[ℂ] P.gen a 0) (-1) x.val = 0 at e
    rw [tenY_right_unit_field (T).va P.sva (P.odd a 0)] at e
    exact e
  i := (I).i
  pure x := by rw [H.vac]; rfl
  closed := (I).closed
  deg := (I).degree
  separate _ hj := (A).internal.submodule_iSupIndep.pairwiseDisjoint hj

theorem split_energy :
    (L).E = total (total (X.energy D) (Z.energy D)) P.ground.H := by
  rw [Gauge.Dual.E, quad («B» := B) D X Z P.fields hl hk, stress_tensor T B P.fields]
  have e := RelativeEnergy.mode_sum (T).va P.sva
    (sugawara D X.C ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] sugawara D Z.C)
    (Gauge.stress P.fields) P.stress_even
  rw [← P.stress_energy]
  exact e.trans (congrArg (fun z => total z P.L)
    (RelativeEnergy.mode_sum U.va W.va _ _ (Z.even_sugawara D)))

theorem identity : (model D X Z P hl H).Identity (X.energy D) (L).G := by
  intro x
  change (energy (A).rel (L).G x).val = total (total (X.energy D) H.ground.H) P.ground.H x.val
  rw [Gauge.Dual.energy_identity, split_energy, H.energy]

set_option maxHeartbeats 800000 in
-- The retraction elaborates the nested tensor action and both descriptions of cohomology.
theorem comparison (hk : k + D.h ≠ 0)
    (reg : Regular (X.energy D)) (ker : ∀ x, X.energy D x = 0 ↔ x ∈ S) :
    Function.Bijective (I).mapH ∧
    Function.Bijective (fun x =>
      (inclusion (A).rel (I).i (I).degree (I).closed).HMap 0 (classOf x)) ∧
    (∀ j : ℤ, j ≠ 0 → Subsingleton ((A).rel.Cohomology j)) ∧
    (∀ x, (A).rel.d x = 0 → ∃! v, ∃ y, (A).rel.d y = x - (I).i v) := by
  let r := (model D X Z P hl H).contraction reg ker
    (dual («B» := B) D X Z P.fields hl hk).lower
    (identity D X Z P hl hk H) (dual («B» := B) D X Z P.fields hl hk).local_energy
  exact ⟨(r.totalEquiv (I).closed).bijective, r.zero_bijective (I).degree (I).closed,
    fun j hj => ((A).rel.isAcyclicAt_iff_subsingleton j).mp (r.acyclic hj),
    fun x hx => r.representatives hx⟩

end
end VOA.AffineGeneral.Gauging
