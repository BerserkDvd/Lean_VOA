/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2GhostGround
import VOA.Examples.Sl2CosetConcreteTranslation

/-! # The ghost term in the homotopy has the correct conformal zero mode -/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite Sl2CosetConcrete SympFerm Ghost
open Module (End)
open scoped TensorProduct
noncomputable section

local notation "Yg" => sl2GhostSVA.Y

/-- The state of :∂c b: in the repository's mode convention. -/
def stress : Sl2GhostSpace :=
  ∑ a : Fin 3, mode (Yg (cGhost a)) (-2) (bGhost a)

theorem stress_even : stress ∈ sl2GhostSVA.parity 0 := by
  refine Submodule.sum_mem _ fun a _ => ?_
  exact sl2GhostSVA.parity_mode _ (cGhost_odd a) _ (bGhost_odd a) (-2)

theorem b_stress (a : Fin 3) (n : ℤ) (hn : 0 ≤ n) :
    mode (Yg (bGhost a)) n stress = if n = 1 then bGhost a else 0 := by
  have e (j : Fin 3) :
      mode (Yg (bGhost a)) n (mode (Yg (cGhost j)) (-2) (bGhost j)) =
        if a = j ∧ n = 1 then bGhost j else 0 := by
    have hz : mode (Yg (bGhost a)) n (bGhost j) = 0 := by
      simpa using! ghostGenerator_nonneg_product a j 0 0 n hn
    have h := LinearMap.congr_fun (bGhost_cGhost_modes_anticomm a j n (-2)) (bGhost j)
    simp only [Module.End.mul_apply, LinearMap.add_apply, hz, map_zero, add_zero,
      show n + -2 + 1 = 0 ↔ n = 1 by omega] at h
    rw [h]; split <;> rfl
  unfold stress
  rw [map_sum]
  simp only [e]
  by_cases h : n = 1 <;> simp [h]

theorem c_stress (a : Fin 3) (n : ℤ) (hn : 0 ≤ n) :
    mode (Yg (cGhost a)) n stress =
      if n = 0 then -translationCovariant_sl2GhostSVA.T (cGhost a) else 0 := by
  have e (j : Fin 3) :
      mode (Yg (cGhost a)) n (mode (Yg (cGhost j)) (-2) (bGhost j)) =
        if a = j ∧ n = 0 then -translationCovariant_sl2GhostSVA.T (cGhost j) else 0 := by
    have h := LinearMap.congr_fun (cGhost_modes_anticomm a j n (-2)) (bGhost j)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.zero_apply,
      cGhost_bGhost_product a j n hn] at h
    rw [eq_neg_of_add_eq_zero_left h]
    split
    · rw [translation_vacuum_coefficient]; rfl
    · rw [map_zero, neg_zero]
  unfold stress
  rw [map_sum]
  simp only [e]
  by_cases h : n = 0 <;> simp [h]

def L : End ℂ Sl2GhostSpace := mode (Yg stress) 1

theorem b_comm (a : Fin 3) (m : ℤ) :
    mode (Yg (bGhost a)) m * L - L * mode (Yg (bGhost a)) m =
      (m : ℂ) • mode (Yg (bGhost a)) m := by
  have h := translationCovariant_sl2GhostSVA.mode_commutator_two
    (bGhost_odd a) stress_even
    (fun j hj => by rw [b_stress _ _ (by omega), ite_eq_right (by omega)]) m 1
  rw [b_stress a 0 (by omega), b_stress a 1 (by omega), ite_eq_right zero_ne_one,
    map_zero, mode_zero,
    zero_add] at h
  simpa [L, koszul_zero_right] using! h

theorem c_comm (a : Fin 3) (m : ℤ) :
    mode (Yg (cGhost a)) m * L - L * mode (Yg (cGhost a)) m =
      ((m : ℂ) + 1) • mode (Yg (cGhost a)) m := by
  have h := translationCovariant_sl2GhostSVA.mode_commutator_two
    (cGhost_odd a) stress_even
    (fun j hj => by rw [c_stress _ _ (by omega), ite_eq_right (by omega)]) m 1
  rw [koszul_zero_right, one_smul, c_stress _ 0 (by omega), c_stress _ 1 (by omega),
    ite_eq_left rfl, ite_eq_right one_ne_zero, map_zero, mode_zero, smul_zero, add_zero, map_neg,
    mode_neg, translation_mode, add_sub_cancel_right, neg_smul, neg_neg] at h
  rw [L, h, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_add, Int.cast_one]

/-- Negative modes on the three actual pairs generate the Fock space. -/
theorem generated (S : Submodule ℂ Sl2GhostSpace) (hv : sl2GhostSVA.vacuum ∈ S)
    (hs : ∀ a i m x, x ∈ S → mode (Yg (ghostGenerator a i)) m x ∈ S) :
    S = ⊤ := by
  let P (x y z : FockSF) : Prop := (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z ∈ S
  have word (T : Submodule ℂ FockSF) (ht : vacSF ∈ T)
      (hc : ∀ i k x, x ∈ T → ghField i k x ∈ T) : ∀ x, x ∈ T := by
    suffices ⊤ ≤ T from fun x => this (Submodule.mem_top)
    rw [← stWordSF_span, Submodule.span_le]
    rintro _ ⟨l,rfl⟩
    induction l with
    | nil => exact ht
    | cons p l ih =>
      have h := hc p.2 (p.1 : ℤ) _ ih
      rw [ghField, ite_eq_left (by omega), Int.toNat_natCast] at h
      exact h
  have step (a : Fin 3) (i : Fin 2) (k : ℤ) (x) (hx : x ∈ S) :
      Yg (ghostGenerator a i) k x ∈ S := by
    simpa only [mode_apply, show -(-k-1)-1 = k by omega] using! hs a i (-k-1) x hx
  have hz (z : FockSF) : P vacSF vacSF z := by
    apply word (S.comap (TensorProduct.mk ℂ GhostPairSpace FockSF ghostPairSVA.vacuum)) hv _ z
    intro i k z h
    have e := step 2 i k _ h
    change TensorVA.tenY ghostPairSVA bcGhostSVA
      (ghostPairSVA.vacuum ⊗ₜ[ℂ] stWordSF [(0,i)]) k
      (ghostPairSVA.vacuum ⊗ₜ[ℂ] z) ∈ S at e
    rw [tenY_right_unit, field_one] at e
    exact e
  have hy (y z : FockSF) : P vacSF y z := by
    let t := ((TensorProduct.mk ℂ GhostPairSpace FockSF).flip z).comp
      (TensorProduct.mk ℂ FockSF FockSF vacSF)
    apply word (S.comap t) (hz z) _ y
    intro i k y h
    have e := step 1 i k _ h
    change TensorVA.tenY ghostPairSVA bcGhostSVA
      ((bcGhostSVA.vacuum ⊗ₜ[ℂ] stWordSF [(0,i)]) ⊗ₜ[ℂ] bcGhostSVA.vacuum) k
      ((bcGhostSVA.vacuum ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) ∈ S at e
    rw [tenY_left_unit] at e
    change TensorVA.tenY bcGhostSVA bcGhostSVA
      (bcGhostSVA.vacuum ⊗ₜ[ℂ] stWordSF [(0,i)]) k
      (bcGhostSVA.vacuum ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z ∈ S at e
    rw [tenY_right_unit, field_one] at e
    exact e
  have all (x y z : FockSF) : P x y z := by
    let t := ((TensorProduct.mk ℂ GhostPairSpace FockSF).flip z).comp
      ((TensorProduct.mk ℂ FockSF FockSF).flip y)
    apply word (S.comap t) (hy y z) _ x
    intro i k x h
    have e := step 0 i k _ h
    change TensorVA.tenY ghostPairSVA bcGhostSVA
      ((stWordSF [(0,i)] ⊗ₜ[ℂ] bcGhostSVA.vacuum) ⊗ₜ[ℂ] bcGhostSVA.vacuum) k
      ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) ∈ S at e
    rw [tenY_left_unit] at e
    change TensorVA.tenY bcGhostSVA bcGhostSVA (stWordSF [(0,i)] ⊗ₜ[ℂ] bcGhostSVA.vacuum)
      k (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z ∈ S at e
    rw [tenY_left_unit, field_one] at e
    exact e
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => exact S.add_mem h k
  | tmul u z =>
    induction u using TensorProduct.inductionOn with
    | tmul x y => exact all x y z
    | add _ _ h k => rw [TensorProduct.add_tmul]; exact S.add_mem h k

theorem wt_act {M : Type*} [AddCommGroup M] [Module ℂ M] (V : SuperVertexAlgebra M)
    (w : ℂ) (x : M) (hx : x ∈ V.grading w) :
    DSMor.wtOp V.grading V.isInternal x = w • x :=
  Module.End.mem_eigenspace_iff.mp (DSMor.grading_le_eigen_wtOp _ V.isInternal w hx)

theorem wt_comm {u : Sl2GhostSpace} {d : ℂ} (hu : u ∈ sl2GhostSVA.grading d) (m : ℤ) :
    mode (Yg u) m * ghosts.H - ghosts.H * mode (Yg u) m =
      ((m : ℂ) + 1 - d) • mode (Yg u) m := by
  classical
  let := sl2GhostSVA.isInternal.chooseDecomposition _
  apply LinearMap.ext
  intro x
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj sl2GhostSVA.grading x
  rw [← hs, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  have h := homogProj_mem sl2GhostSVA.grading w x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
  have e (k : ℂ) (y) (hy : y ∈ sl2GhostSVA.grading k) : ghosts.H y = k • y :=
    wt_act _ k y hy
  rw [e _ _ h, e _ _ (sl2GhostSVA.grading_mode _ hu _ h m), map_smul, ← sub_smul]
  congr 1
  ring

theorem stress_energy : L = ghosts.H := by
  let S := LinearMap.ker (L - ghosts.H)
  have top : S = ⊤ := by
    apply generated
    · change L sl2GhostSVA.vacuum - ghosts.H sl2GhostSVA.vacuum = 0
      rw [show ghosts.H sl2GhostSVA.vacuum = 0 from ghosts.zero]
      exact sub_eq_zero.mpr (sl2GhostSVA.smul_vacuum_eq_zero stress (by decide : (0 : ℤ) ≤ 1))
    · intro a i m x hx
      let A := mode (Yg (ghostGenerator a i)) m
      have comm : A * L - L * A = A * ghosts.H - ghosts.H * A := by
        unfold A
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [ghostGenerator_zero, b_comm, wt_comm (bGhost_weight a), add_sub_cancel_right]
        · rw [ghostGenerator_one, c_comm, wt_comm (cGhost_weight a), sub_zero]
      have e := LinearMap.congr_fun comm x
      change A (L x) - L (A x) = A (ghosts.H x) - ghosts.H (A x) at e
      rw [sub_eq_zero.mp (show L x - ghosts.H x = 0 from hx)] at e
      exact sub_eq_zero.mpr (sub_right_injective e)
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mp (show L x - ghosts.H x = 0 from
    (show x ∈ S by rw [top]; trivial))

end
end VOA.RelativeEnergy
