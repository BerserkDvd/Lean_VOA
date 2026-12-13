/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2ProjectedSugawara
import VOA.Examples.Sl2CurrentDetection
import VOA.Examples.Sl2CosetConcreteSimpleSugawara

/-!
# A level-one identity at weight four

We compare three successive first current modes on the two sides.
The third test vanishes already in the universal vacuum module.
Separation is used only to descend from this test to equality of states.
-/
namespace VOA.Sl2DiagonalProjection

open AffineVOA Sl2SemiInfinite Sl2CosetConcrete AffineSl2GeneralRigidity
open DiagonalProjection VacuumMoments

noncomputable section
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : VertexOperatorAlgebra M}
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper 1)
  (hω : sugawaraState B = W.conformalVector)

local notation "J" => Jop B
local notation "Q" => quadraticCreation B

private theorem create (a : Fin 3) : J a (-1) W.vacuum = B.current a :=
  W.smul_vacuum_neg_one _

private theorem pole (a b : Fin 3) : J a 1 (B.current b) = kappa a b • W.vacuum := by
  simpa only [one_mul] using! B.current_product_one a b

private theorem bracket (a b : Fin 3) :
    J a 0 (B.current b) = ∑ c, fabc a b c • B.current c :=
  B.current_product_zero a b

private theorem swap (a b : Fin 3) (x : M) :
    J a 1 (J b (-1) x) =
      J b (-1) (J a 1 x) + (∑ c, fabc a b c • J c 0 x) + kappa a b • x := by
  have e := Jop_comm B a b 1 (-1) x
  rw [show (1 : ℤ) + -1 = 0 by decide, ite_eq_left rfl, Int.cast_one, one_mul, one_mul] at e
  rw [sub_eq_iff_eq_add.mp e]
  abel

private theorem liftBracket (a b : Fin 3) :
    J a 1 (J b (-3) W.vacuum) = J a (-1) (B.current b) - J b (-1) (B.current a) := by
  have e := Jop_comm B a b 1 (-3) W.vacuum
  have f := Jop_comm B a b (-1) (-1) W.vacuum
  have h0 : J a 1 W.vacuum = 0 := W.smul_vacuum_nonneg _ (by decide : (0 : ℤ) ≤ 1)
  rw [h0, map_zero, sub_zero, ite_eq_right (by decide), add_zero] at e
  rw [create, create, ite_eq_right (by decide), add_zero] at f
  exact e.trans f.symm

include hω

private theorem current_omega (a : Fin 3) : J a 1 W.conformalVector = B.current a := by
  rw [← hω]
  simpa only [ite_true, one_smul] using current_sugawara B
    (by norm_num) a 1 (by decide)

private theorem zero_omega (a : Fin 3) : J a 0 W.conformalVector = 0 := by
  rw [← hω, sugawaraState, map_smul]
  exact (congrArg _ (current_quadratic_zero B a)).trans (smul_zero _)

private theorem current_L (a : Fin 3) (n : ℤ) (x : M) :
    J a 1 (W.L n x) = W.L n (J a 1 x) + J a (n+1) x := by
  have h := current_sugawara_comm B (voaTranslation W) (by norm_num) a 1 (n+1)
  rw [hω, Int.cast_one, one_smul, show (1 : ℤ)+(n+1)-1=n+1 by omega] at h
  have e := congrArg (fun f : Module.End ℂ M => f x) h
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

theorem quadratic_vac : Q W.vacuum = (6 : ℂ) • W.conformalVector := by
  rw [← hω, sugawaraState, smul_smul]
  change Q (W.toPreVertexAlgebra.toSuper.vacuum) = _
  rw [quadraticCreation_vacuum]
  norm_num

omit hω in
private theorem Q_expand (x : M) :
    Q x = J 0 (-1) (J 1 (-1) x) + J 1 (-1) (J 0 (-1) x) +
      (1/2 : ℂ) • J 2 (-1) (J 2 (-1) x) := by
  norm_num [quadraticCreation, Fin.sum_univ_three, kappaInv, Module.End.mul_apply, Jop]

omit hω in
private theorem swap_zero (a b : Fin 3) (x : M) :
    J a 0 (J b (-1) x) =
      J b (-1) (J a 0 x) + ∑ c, fabc a b c • J c (-1) x := by
  have e := Jop_comm B a b 0 (-1) x
  rw [zero_add, ite_eq_right (by decide), add_zero] at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

private theorem on_quadratic (a : Fin 3) :
    J a 1 (Q W.conformalVector) = Q (B.current a) + (6 : ℂ) • J a (-1) W.conformalVector := by
  fin_cases a <;>
    simp only [Q_expand, Fin.sum_univ_three, swap, swap_zero, current_omega B hω,
      zero_omega B hω, map_zero, map_add, map_smul] <;>
    norm_num [kappa, fabc] <;> module

omit hω in
private theorem on_current (a b : Fin 3) :
    J b 1 (Q (B.current a)) = (6 : ℂ) • J b (-1) (B.current a) +
      (4 : ℂ) • J a (-1) (B.current b) - (3 * kappa b a) • Q W.vacuum := by
  fin_cases a <;> fin_cases b <;>
    simp only [Q_expand, Fin.sum_univ_three, swap, swap_zero, pole, bracket, create,
      map_add, map_smul] <;> norm_num [kappa, fabc] <;> module

set_option maxHeartbeats 800000 in
-- Expand the three current colours on each of the 27 triples in a single proof.
omit hω in
private theorem symmetric (a b c : Fin 3) :
    J c 1 (J a (-1) (B.current b) + J b (-1) (B.current a)) =
      (4 * kappa b a) • B.current c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [Fin.sum_univ_three, swap, pole, bracket, create, map_add, map_smul] <;>
    norm_num [kappa, fabc] <;> module


omit hω in
private theorem omega_vac : W.L (-2) W.vacuum = W.conformalVector :=
  W.smul_vacuum_neg_one _

/-- The discrepancy at weight four vanishes after three first-mode tests. -/
private theorem third_test (a b c : Fin 3) :
    J c 1 (J b 1 (J a 1 ((10 : ℂ) • W.L (-2) W.conformalVector -
      (6 : ℂ) • W.L (-4) W.vacuum - (3 : ℂ) • Q W.conformalVector))) = 0 := by
  have h0 : J a 1 W.vacuum = 0 := W.smul_vacuum_nonneg _ (by decide : (0 : ℤ) ≤ 1)
  have hh : J b 1 (J a 1 ((10 : ℂ) • W.L (-2) W.conformalVector -
      (6 : ℂ) • W.L (-4) W.vacuum - (3 : ℂ) • Q W.conformalVector)) =
      (56 * kappa b a) • W.conformalVector -
        (14 : ℂ) • (J a (-1) (B.current b) + J b (-1) (B.current a)) := by
    simp only [map_sub, map_smul, map_add, current_L B hω, h0, map_zero, zero_add,
      show (-2 : ℤ) + 1 = -1 by decide, show (-4 : ℤ) + 1 = -3 by decide,
      current_omega B hω, liftBracket, swap, zero_omega B hω, smul_zero, Finset.sum_const_zero,
      on_quadratic B hω, on_current, quadratic_vac B hω, pole, omega_vac]
    module
  rw [hh, map_sub, map_smul, map_smul, current_omega B hω, symmetric]
  module

omit hω in
private theorem current_grade (a : Fin 3) (n : ℤ) {x : M} {d : ℤ} (hx : x ∈ W.grading d) :
    J a n x ∈ W.grading (d-n) := by
  simpa only [show (1 : ℤ) + d - n - 1 = d - n by omega] using!
    W.smul_mem_grading (weight_one B a) hx n

omit hω in
private theorem grade_four :
    (10 : ℂ) • W.L (-2) W.conformalVector - (6 : ℂ) • W.L (-4) W.vacuum -
      (3 : ℂ) • Q W.conformalVector ∈ W.grading 4 := by
  refine Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
  · exact W.smul_mem_grading W.conformal_mem W.conformal_mem (-1)
  · exact W.smul_mem_grading W.conformal_mem W.vacuum_mem (-3)
  rw [Q_expand]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.smul_mem _ _ ?_)
  all_goals exact current_grade B _ (-1) (current_grade B _ (-1) W.conformal_mem)

/-- The degree-four identity in a separating level-one representation. -/
theorem level_one_quadratic_of_separates {hv : W.vacuum ≠ 0}
    (hs : Separates (nonnegModes W B.current) (bra W hv)) :
    (10 : ℂ) • W.L (-2) W.conformalVector - (6 : ℂ) • W.L (-4) W.vacuum =
      (3 : ℂ) • Q W.conformalVector := by
  apply sub_eq_zero.mp
  refine eq_zero_weight B hs (by decide) (grade_four B) fun a => ?_
  refine eq_zero_weight B hs (by decide) (current_grade B a 1 (grade_four B)) fun b => ?_
  exact eq_zero_weight B hs (by decide) (current_grade B b 1
    (current_grade B a 1 (grade_four B))) (third_test B hω a b)

omit hω in
/-- Unconditional specialization to the simple level-one affine VOA. -/
theorem level_one_quadratic (h : (1 : ℂ) + 2 ≠ 0) :
    (10 : ℂ) • (simple 1 h).L (-2) (simple 1 h).conformalVector -
        (6 : ℂ) • (simple 1 h).L (-4) (simple 1 h).vacuum =
      (3 : ℂ) • quadraticCreation (simpleAction 1 h).toAffineSl2Action
        (simple 1 h).conformalVector :=
  level_one_quadratic_of_separates (simpleAction 1 h).toAffineSl2Action
    (simpleAction_sugawara 1 h) (simple_separates 1 h)

end
end VOA.Sl2DiagonalProjection
