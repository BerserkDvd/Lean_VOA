/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CurrentQuadratic
import VOA.Examples.SingletDetection
import VOA.Examples.Sl3SingletThree
import VOA.Examples.Sl3WeightFour
import VOA.Examples.MatrixGroundProbe

/-!
# The quadratic creation operator at level one for sl₃

There are two weight-three singlets and at most three in weight four.
The translations of the former and a Virasoro quasi-primary account
for the whole latter space. Two positive modes thus suffice to
compare the current and Virasoro expressions.
-/

namespace VOA.Sl3CubicCoset
open AffineGeneral AffineGeneral.VacuumCurrents
open Module (End finrank)
open scoped TensorProduct
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (V : VertexOperatorAlgebra M)
local notation "ω" => V.conformalVector
local notation "v" => V.vacuum
local notation "L" => V.L

private theorem vir_tests (hc : V.centralCharge = 2)
    (h1 : L 1 ω = 0) (h2 : L 2 ω = v) :
    let u := (5 : ℂ) • L (-2) ω - (3 : ℂ) • L (-4) v
    L 1 u = 0 ∧ L 2 u = (32 : ℂ) • ω := by
  have comm (m n : ℤ) (x : M) := congrArg (fun f : End ℂ M => f x) (V.L_virasoro m n)
  have h0 : L 0 ω = (2 : ℂ) • ω := by simpa using V.L_zero_grading ω V.conformal_mem
  have hv1 : L 1 v = 0 := (V.creation ω).2 _ (by decide)
  have hv2 : L 2 v = 0 := (V.creation ω).2 _ (by decide)
  have ht : L (-2) v = ω := V.smul_vacuum_neg_one _
  have e := comm 1 (-2) ω
  have f := comm 1 (-4) v
  have g := comm 2 (-2) ω
  have i := comm 2 (-4) v
  have j := comm (-1) (-2) v
  norm_num [Ring.lie_def,LinearMap.sub_apply,End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,h1,h2,hv1,hv2,ht,V.L_neg_one_vacuum,hc,h0] at e f g i j
  constructor
  · simp only [map_sub,map_smul]
    linear_combination (norm := module) (5 : ℂ) • e - (3 : ℂ) • f + (15 : ℂ) • j
  · simp only [map_sub,map_smul]
    linear_combination (norm := module) (5 : ℂ) • g - (3 : ℂ) • i

variable (A : VacuumCurrents AffineSl3.form 1 V.vacuum)
local notation "Q" => creationSquare sl3Data A
local notation "S" => horizontal V A

private theorem horizontal_iff (d : ℕ) (x : M) :
    x ∈ S d ↔ x ∈ V.grading d ∧ ∀ a, A.op 0 a x = 0 := by
  simp only [horizontal,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker]
  rw [← V.toPreVertexAlgebra.gradingC_intCast,Int.cast_natCast]
  rfl

theorem quadratic_of_bounds (hv : v ≠ 0) (hc : V.centralCharge = 2)
    (hs : ω = sugawara sl3Data A)
    (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
    (ha : ∀ m, A.Covariant (L m) m)
    (hz : ∀ m a x, L m (A.op 0 a x) = A.op 0 a (L m x))
    (hb : finrank ℂ (S 4) ≤ finrank ℂ (S 3) + 1) :
    Q ω = (5 : ℂ) • L (-2) ω - (3 : ℂ) • L (-4) v := by
  have hv1 : L 1 v = 0 := (V.creation ω).2 _ (by decide)
  have hv2 : L 2 v = 0 := (V.creation ω).2 _ (by decide)
  have h1 : L 1 ω = 0 := hs.symm ▸ sugawara_first sl3Data A hv1 (ha 1)
  have h2 : L 2 ω = v := by
    rw [hs,sugawara_second sl3Data A hv2 (ha 2)]
    norm_num [centralChargeA,show sl3Data.h = 3 from rfl]
  have hne : ω ≠ 0 := fun e => hv (h2.symm.trans ((congrArg (L 2) e).trans (map_zero _)))
  have h0 (a) : A.op 0 a ω = 0 := by rw [hs,zero_sugawara]
  have ho (a) : A.op 1 a ω = A.op (-1) a v := by rw [hs,one_sugawara _ _ level_one]
  have hq : Q v = (8 : ℂ) • ω := by
    rw [creationSquare_vacuum sl3Data A level_one,← hs]
    norm_num [show sl3Data.h = 3 from rfl]
  have q1 : L 1 (Q ω) = 0 := by rw [creationSquare_first sl3Data A (ha 1) h0,h1,map_zero]
  have q2 : L 2 (Q ω) = (32 : ℂ) • ω := by
    rw [creationSquare_second sl3Data A (ha 2) h0 ho,h2,hq,Fintype.card_fin]
    push_cast
    module
  have hq4 : Q ω ∈ S 4 := by
    rw [horizontal_iff]
    refine ⟨?_,fun a => by rw [creationSquare_zero,h0,map_zero]⟩
    rw [← V.toPreVertexAlgebra.gradingC_intCast,Int.cast_natCast,creationSquare_apply]
    apply Submodule.sum_mem
    intro i _
    have hw2 : ω ∈ V.toPreVertexAlgebra.toSuper.grading 2 := by
      have h := V.conformal_mem
      rw [← V.toPreVertexAlgebra.gradingC_intCast] at h
      norm_num at h
      exact h
    have e := current_shift V A hr hw (-1) (sl3Data.basis i) _ _
      (current_shift V A hr hw (-1) (sl3Data.dual i) _ _ hw2)
    norm_num at e ⊢
    exact e
  let u := (5 : ℂ) • L (-2) ω - (3 : ℂ) • L (-4) v
  obtain ⟨u1,u2⟩ := vir_tests V hc h1 h2
  have hu : u ∈ S 4 := by
    rw [horizontal_iff]
    constructor
    · apply Submodule.sub_mem
      · apply Submodule.smul_mem
        exact V.smul_mem_grading V.conformal_mem V.conformal_mem (-1)
      · apply Submodule.smul_mem
        exact V.smul_mem_grading V.conformal_mem V.vacuum_mem (-3)
    · intro a
      unfold u
      rw [map_sub,map_smul,map_smul,← hz,← hz,h0,A.vacuum 0 le_rfl,map_zero,map_zero,
        smul_zero,smul_zero,sub_zero]
  have hu' : L 2 u ≠ 0 :=
    u2.symm ▸ smul_ne_zero (by norm_num : (32 : ℂ) ≠ 0) hne
  apply sub_eq_zero.mp
  refine V.detect_of_translation (by decide : 0 < (3 : ℕ)) (S 3) (S 4)
    (fun x hx => ((horizontal_iff V A 3 x).mp hx).1) ?_ hb (L 2) hu u1 hu'
    ((S 4).sub_mem hq4 hu) ?_ ?_
  · intro x hx
    obtain ⟨hx0,hx1⟩ := (horizontal_iff V A 3 x).mp hx
    exact (horizontal_iff V A 4 _).mpr ⟨V.L_neg_one_raise hx0,
      fun a => by rw [← hz,hx1,map_zero]⟩
  · rw [map_sub,q1,u1,sub_zero]
  · rw [map_sub,q2,u2,sub_self]

end

theorem level_one_quadratic :
    creationSquare sl3Data levelOneAction levelOneVOA.conformalVector =
      (5 : ℂ) • levelOneVOA.L (-2) levelOneVOA.conformalVector -
      (3 : ℂ) • levelOneVOA.L (-4) levelOneVOA.vacuum := by
  refine quadratic_of_bounds levelOneVOA levelOneAction
    (simpleVOA_isSimple sl3Data 1 level_one).vacuum_ne_zero ?_
    (simple_sugawara sl3Data 1 level_one) (simple_realized sl3Data 1 level_one)
    (simple_weightOne sl3Data 1 level_one) (simple_covariant sl3Data 1 level_one)
    (MatrixCurrent.simple_zero_L sl3Data 1 level_one) ?_
  · change centralChargeA sl3Data 1 = 2
    norm_num [centralChargeA,show sl3Data.h = 3 from rfl]
  · exact singlet_four_upper.trans (by rw [singlet_three])

end
end VOA.Sl3CubicCoset
