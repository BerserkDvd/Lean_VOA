/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DiagonalCubic

/-!
# Detecting a cubic coset vector

Three positive modes of one factor extract a scalar multiple of the
invariant tensor times the vacuum. This works in quotients too.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open InvariantCubic
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {k l : ℂ} {v : M}
  (D : LieData κ ι) (t : InvariantCubic 𝔤)
  (A : VacuumCurrents κ k v) (C : VacuumCurrents κ l v) (h : A.Commutes C)

local notation "F" => A.op (-1)
local notation "G" => C.op (-1)

private theorem rotate_eval (f : 𝔤 → 𝔤 → 𝔤 → M) :
    eval D t (fun a b c => f b c a) = eval D t f :=
  (eval_swap D t (fun a b c => f a c b)).trans (eval_flip D t f)

private theorem full_contract (x y z : 𝔤) (u : M) :
    eval D t (fun a b c => κ x c • κ y b • κ z a • u) = t.form z y x • u := by
  conv_rhs => rw [t.swap, t.flip, t.swap, ← dual_sum D z, ← dual_sum D y, ← dual_sum D x]
  simp only [eval, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.mul_sum, Finset.sum_smul, smul_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [t.swap, t.flip, t.swap]
  congr 1
  ring

private theorem two_create (y b c : 𝔤) :
    A.op 1 y (F b (F c v)) =
      k • (κ y c • F b v) + F ⁅⁅y, b⁆,c⁆ v + k • (κ y b • F c v) := by
  rw [one_create, one_create_vac, zero_create, A.vacuum 0 le_rfl,
    map_zero, zero_add, map_smul, mul_smul, mul_smul]

theorem pair_one (y z : 𝔤) :
    A.op 1 y (pair D t F F v z) =
      (2 * k + D.h) • eval D t (fun a b c => κ z a • κ y b • F c v) := by
  have h := eval_double D t y (fun u w => κ z w • F u v)
    (by
      intros
      constructor
      · intros; simp
      · intros; rw [map_smul, LinearMap.smul_apply, smul_comm])
  rw [← rotate_eval D t (fun a b c => κ z c • F ⁅⁅y, a⁆,b⁆ v),
    ← rotate_eval D t (fun a b c => κ y a • κ z c • F b v)] at h
  simp only [smul_comm (κ y _) (κ z _)] at h
  rw [pair, map_eval]
  simp only [map_smul, two_create, smul_add, smul_comm _ k, eval_add, eval_smul, h]
  rw [eval_flip D t (fun a b c => κ z a • κ y b • F c v)]
  module

theorem triple_pure (x y z : 𝔤) :
    A.op 1 x (A.op 1 y (A.op 1 z (cube D t F F v))) =
      (3 * (k + D.h) * (2 * k + D.h) * k * t.form z y x) • v := by
  rw [cube_one D t F F v _ (A.op 0) z k k 1 (one_create A z)
    (one_create_vac A z) (zero_create A) (by
      intros; simp [zero_create, A.vacuum 0 le_rfl])]
  simp only [map_add, map_smul, pair_one, map_eval, one_create_vac, mul_smul,
    smul_comm _ k, smul_comm (κ z _) (κ x _), smul_comm (κ z _) (κ y _),
    smul_comm (κ y _) (κ x _), eval_smul, full_contract]
  module


include h in
theorem triple_mixed (x y z : 𝔤) :
    A.op 1 x (A.op 1 y (A.op 1 z (cube D t F G v))) = 0 := by
  simp only [cube, map_eval, ← h (-1) (-1), ← h 1 (-1), two_create, map_add,
    map_smul, one_create_vac, A.vacuum 1 (by decide), smul_zero, add_zero, map_zero]
  simp [eval]

include h in
theorem triple_other (x y z : 𝔤) :
    A.op 1 x (A.op 1 y (A.op 1 z (cube D t G F v))) = 0 := by
  simp only [cube, map_eval, ← h 1 (-1), map_smul, one_create_vac,
    A.vacuum 1 (by decide), smul_zero, map_zero]
  simp [eval]

include h in
theorem triple_right (x y z : 𝔤) :
    A.op 1 x (A.op 1 y (A.op 1 z (cube D t G G v))) = 0 := by
  simp only [cube, map_eval, ← h 1 (-1), A.vacuum 1 (by decide), map_zero]
  simp [eval]

include h in
theorem cubic_detect (x y z : 𝔤) :
    A.op 1 x (A.op 1 y (A.op 1 z (cubic D t A C))) =
      (l * (2 * l + D.h) * (l + D.h) *
        (3 * (k + D.h) * (2 * k + D.h) * k * t.form z y x)) • v := by
  simp only [cubic, map_add, map_sub, map_smul, triple_pure, triple_mixed D t A C h,
    triple_other D t A C h, triple_right D t A C h, smul_zero, sub_zero, add_zero, mul_smul]

include h in
theorem cubic_ne_zero (hv : v ≠ 0) {x y z : 𝔤} (ht : t.form z y x ≠ 0)
    (hk : k ≠ 0) (hk' : k + D.h ≠ 0) (hk'' : 2 * k + D.h ≠ 0)
    (hl : l ≠ 0) (hl' : l + D.h ≠ 0) (hl'' : 2 * l + D.h ≠ 0) :
    cubic D t A C ≠ 0 := by
  intro he
  have e := cubic_detect D t A C h x y z
  rw [he, map_zero, map_zero, map_zero] at e
  replace e := e.symm
  simp [hv, ht, hk, hk', hk'', hl, hl', hl''] at e

end
end VOA.AffineGeneral.VacuumCurrents
