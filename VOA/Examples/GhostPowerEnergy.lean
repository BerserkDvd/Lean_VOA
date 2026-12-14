/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GhostPowers
import VOA.Examples.GaugePrimitive
import VOA.Examples.Sl2GhostEnergy

/-! # Stress tensor of the generated bc system in every positive rank -/

namespace VOA.RelativeEnergy.GhostPower
open Sl2SemiInfinite Sl2CosetConcrete
open Module (End)
noncomputable section

variable {r : ℕ} (P : GhostPower r)
local notation "Yg" => P.sva.Y
local notation "B" => P.fields.ψ
local notation "C" => P.fields.χ
local notation "Sg" => AffineGeneral.Gauge.stress P.fields

theorem stress_even : Sg ∈ P.sva.parity 0 := by
  refine Submodule.sum_mem _ fun a _ => ?_
  exact P.sva.parity_mode _ (P.fields.odd a 1) _ (P.fields.odd a 0) (-2)

theorem b_stress (a : Fin r) (n : ℤ) (hn : 0 ≤ n) :
    mode (Yg (B a)) n Sg = if n = 1 then B a else 0 := by
  have e (j : Fin r) :
      mode (Yg (B a)) n (mode (Yg (C j)) (-2) (B j)) =
        if a = j ∧ n = 1 then B j else 0 := by
    have hz : mode (Yg (B a)) n (B j) = 0 := by
      simpa using! P.product a j 0 0 n hn
    have h := LinearMap.congr_fun (P.fields.car a j 0 1 n (-2)) (B j)
    simp only [Module.End.mul_apply, LinearMap.add_apply, hz, map_zero, add_zero,
      zero_add, true_and, show n + -2 + 1 = 0 ↔ n = 1 by omega] at h
    rw [h]; split <;> rfl
  unfold AffineGeneral.Gauge.stress
  rw [map_sum]
  simp only [e]
  by_cases h : n = 1 <;> simp [h]

theorem c_stress (a : Fin r) (n : ℤ) (hn : 0 ≤ n) :
    mode (Yg (C a)) n Sg =
      if n = 0 then -P.cov.T (C a) else 0 := by
  have e (j : Fin r) :
      mode (Yg (C a)) n (mode (Yg (C j)) (-2) (B j)) =
        if a = j ∧ n = 0 then -P.cov.T (C j) else 0 := by
    have h := LinearMap.congr_fun (P.fields.car a j 1 1 n (-2)) (B j)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.zero_apply,
      P.fields.product a j 1 0 n hn,
      show (1:Fin 2) + 1 = 0 by decide, zero_ne_one, false_and, and_false, true_and, ite_false] at h
    rw [eq_neg_of_add_eq_zero_left h]
    split
    · rw [translation_vacuum_coefficient]; rfl
    · rw [map_zero, neg_zero]
  unfold AffineGeneral.Gauge.stress
  rw [map_sum]
  simp only [e]
  by_cases h : n = 0 <;> simp [h]

def L : End ℂ P.space := mode (Yg Sg) 1

theorem b_comm (a : Fin r) (m : ℤ) :
    mode (Yg (B a)) m * P.L - P.L * mode (Yg (B a)) m =
      (m : ℂ) • mode (Yg (B a)) m := by
  have h := P.cov.mode_commutator_two
    (P.fields.odd a 0) P.stress_even
    (fun j hj => by rw [P.b_stress _ _ (by omega), ite_eq_right (by omega)]) m 1
  rw [P.b_stress a 0 (by omega), P.b_stress a 1 (by omega), ite_eq_right zero_ne_one, map_zero,
    mode_zero,
    zero_add] at h
  simpa [L, koszul_zero_right] using! h

theorem c_comm (a : Fin r) (m : ℤ) :
    mode (Yg (C a)) m * P.L - P.L * mode (Yg (C a)) m =
      ((m : ℂ) + 1) • mode (Yg (C a)) m := by
  have h := P.cov.mode_commutator_two
    (P.fields.odd a 1) P.stress_even
    (fun j hj => by rw [P.c_stress _ _ (by omega), ite_eq_right (by omega)]) m 1
  rw [koszul_zero_right, one_smul, P.c_stress _ 0 (by omega), P.c_stress _ 1 (by omega),
    ite_eq_left rfl, ite_eq_right one_ne_zero, map_zero, mode_zero, smul_zero, add_zero, map_neg,
    mode_neg, translation_mode, add_sub_cancel_right, neg_smul, neg_neg] at h
  rw [L, h, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_add, Int.cast_one]

theorem wt_comm {u : P.space} {d : ℂ} (hu : u ∈ P.sva.grading d) (m : ℤ) :
    mode (Yg u) m * P.ground.H - P.ground.H * mode (Yg u) m =
      ((m : ℂ) + 1 - d) • mode (Yg u) m := by
  classical
  let := P.sva.isInternal.chooseDecomposition _
  apply LinearMap.ext
  intro x
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj P.sva.grading x
  rw [← hs, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  have h := homogProj_mem P.sva.grading w x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
  have e (k : ℂ) (y) (hy : y ∈ P.sva.grading k) : P.ground.H y = k • y :=
    wt_act _ k y hy
  rw [e _ _ h, e _ _ (P.sva.grading_mode _ hu _ h m), map_smul, ← sub_smul]
  congr 1
  ring

theorem stress_energy : P.L = P.ground.H := by
  let S := LinearMap.ker (P.L - P.ground.H)
  have top : S = ⊤ := by
    apply top_unique
    intro y _
    apply P.generated S _ _ y
    · change P.L P.sva.vacuum - P.ground.H P.sva.vacuum = 0
      rw [show P.ground.H P.sva.vacuum = 0 from P.ground.zero]
      exact sub_eq_zero.mpr (P.sva.smul_vacuum_eq_zero Sg (by decide : (0 : ℤ) ≤ 1))
    · intro a i k x hx
      let m := -k-1
      suffices hm : mode (Yg (P.fields.gen a i)) m x ∈ S by
        rw [mode_apply, show -m-1 = k by unfold m; omega] at hm
        exact hm
      let A := mode (Yg (P.fields.gen a i)) m
      have comm : A * P.L - P.L * A = A * P.ground.H - P.ground.H * A := by
        unfold A
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · have h : P.fields.gen a 0 ∈ P.sva.grading 1 := P.weight a 0
          rw [P.b_comm, P.wt_comm h, add_sub_cancel_right]
        · have h : P.fields.gen a 1 ∈ P.sva.grading 0 := P.weight a 1
          rw [P.c_comm, P.wt_comm h, sub_zero]
      have e := LinearMap.congr_fun comm x
      change A (P.L x) - P.L (A x) = A (P.ground.H x) - P.ground.H (A x) at e
      rw [sub_eq_zero.mp (show P.L x - P.ground.H x = 0 from hx)] at e
      exact sub_eq_zero.mpr (sub_right_injective e)
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mp (show P.L x - P.ground.H x = 0 from
    (show x ∈ S by rw [top]; trivial))

end
end VOA.RelativeEnergy.GhostPower
