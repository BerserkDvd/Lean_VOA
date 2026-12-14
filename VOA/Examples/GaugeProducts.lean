/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeReduction

/-! # All integer products, translation and the relative conformal boundary -/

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


namespace Action

theorem mode_mem {x y : M} (hx : x ∈ X.C.invariants) (hy : y ∈ X.C.invariants) (m : ℤ) :
    mode (U.va.Y x) m y ∈ X.C.invariants := by
  have hom {p : ZMod 2} {z : M} (hz : z ∈ U.va.parity p) (h : z ∈ X.C.invariants) :
      mode (U.va.Y z) m y ∈ X.C.invariants := by
    intro r hr a
    have e := U.cov.mode_commutator_bound (X.even a) hz 0
      (fun j _ => by rw [X.real]; exact h j (by omega) a) r m
    simp only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty,
      sub_eq_zero, X.real r a] at e
    have t := LinearMap.congr_fun e y
    rwa [Module.End.mul_apply, Module.End.mul_apply, hy r hr a, map_zero] at t
  obtain ⟨u,hu,v,hv,rfl⟩ := (BRST.parGrading U.va).exists_parity_decomp x
  have h : u ∈ X.C.invariants := by
    intro r hr a
    have e := hx r hr a
    rw [← X.real, map_add] at e
    rw [← X.real]
    apply Submodule.disjoint_def.mp (U.va.parity_isInternal.submodule_iSupIndep.pairwiseDisjoint
      (show (0:ZMod 2) + 0 ≠ 0 + 1 by decide)) _ (U.va.parity_mode _ (X.even a) _ hu r)
    rw [eq_neg_of_add_eq_zero_left e]
    exact Submodule.neg_mem _ (U.va.parity_mode _ (X.even a) _ hv r)
  rw [map_add, mode_add, LinearMap.add_apply]
  exact Submodule.add_mem _ (hom hu h) (hom hv ((X.C.invariants.add_mem_iff_right h).mp hx))

def product (m : ℤ) (x y : X.C.invariants) : X.C.invariants :=
  ⟨mode (U.va.Y x.val) m y.val, X.mode_mem x.2 y.2 m⟩

def vacuum : X.C.invariants := ⟨U.va.vacuum, X.C.vacuum⟩

end Action

local notation "T" => U.tensor W
local notation "B" => ghostSpace P
local notation "A" => gauge D (X.tensor Z) B P.fields hl
local notation "L" => dual («B» := B) D X Z P.fields hl hk
local notation "S" => X.C.invariants

variable (H : Auxiliary D Z)
local notation "I" => insertion D X Z P hl H

theorem map_mode (x y : S) (m : ℤ) :
    (I).mapH (X.product m x y) = (A).stable.prod m ((I).mapH x) ((I).mapH y) := by
  apply Gauge.Insertion.map_mode
  change ((mode (U.va.Y x.val) m y.val ⊗ₜ[ℂ] W.va.vacuum) ⊗ₜ[ℂ] P.sva.vacuum) =
    TensorVA.tenY (T).va P.sva ((x.val ⊗ₜ[ℂ] W.va.vacuum) ⊗ₜ[ℂ] P.sva.vacuum) (-m-1)
      ((y.val ⊗ₜ[ℂ] W.va.vacuum) ⊗ₜ[ℂ] P.sva.vacuum)
  rw [tenY_left_unit]
  exact congrArg (fun z => z ⊗ₜ[ℂ] P.sva.vacuum)
    (tenY_left_unit U.va W.va x.val y.val W.va.vacuum (-m-1)).symm

theorem map_vacuum : (I).mapH X.vacuum = Gauge.Insertion.vacuumClass («A» := A) :=
  (I).map_vacuum X.vacuum rfl

theorem map_translation (x : S) :
    (I).mapH (X.product (-2) x X.vacuum) =
      (A).stable.prod (-2) ((I).mapH x) (Gauge.Insertion.vacuumClass («A» := A)) := by
  rw [map_mode, map_vacuum]

include hk in
/-- Subtract the inserted coset state from the total stress state. The
result has a relative primitive in degree -1, even before spectral tests. -/
theorem conformal_boundary (ω : M) :
    ∃ y : (A).relative, y ∈ (A).rel.degSub (-1) ∧
    ((A).rel.d y).val =
      (((ω ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] sugawara D Z.C) ⊗ₜ[ℂ] P.sva.vacuum) +
       (T).va.vacuum ⊗ₜ[ℂ] Gauge.stress P.fields) -
      (((ω - sugawara D X.C) ⊗ₜ[ℂ] W.va.vacuum) ⊗ₜ[ℂ] P.sva.vacuum) := by
  obtain ⟨y,hy,e⟩ := (L).boundary
  refine ⟨y,hy,e.trans ?_⟩
  rw [quad («B» := B) D X Z P.fields hl hk, stress_tensor T B P.fields]
  change ((sugawara D X.C ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] sugawara D Z.C)
    ⊗ₜ[ℂ] P.sva.vacuum) + _ = _
  simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul]
  abel

end
end VOA.AffineGeneral.Gauging
