/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DiagonalCubic

/-!
# Virasoro primarity of the diagonal cubic

The contraction of any two slots with the metric vanishes. This
removes the central terms in the positive Virasoro modes.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open InvariantCubic
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {k l : ℂ} {v : M}
  (D : LieData κ ι) (t : InvariantCubic 𝔤)
  (A : VacuumCurrents κ k v) (C : VacuumCurrents κ l v) (h : A.Commutes C)

local notation "F" => A.op (-1)
local notation "G" => C.op (-1)

private theorem skew (f : 𝔤 → 𝔤 → 𝔤 → M)
    (hf : ∀ a b c, f b a c = -f a b c) : eval D t f = 0 := by
  have e := eval_swap D t f
  rw [show (fun a b c => f b a c) = (fun a b c => -f a b c) by funext a b c; exact hf a b c] at e
  have h2 : (2 : ℂ) • eval D t f = 0 := by
    rw [two_smul]
    simp only [eval, smul_neg, Finset.sum_neg_distrib] at e
    exact neg_eq_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem trace_free (hd : D.h ≠ 0) :
    eval D t (fun a b c => κ a b • c) = 0 := by
  apply D.form_right_nondegenerate
  intro x
  have e := eval_double D t x (fun u w => κ u w)
    (by intros; constructor <;> intros <;> simp)
  have eq : eval D t (fun a b c => κ ⁅⁅x, a⁆, b⁆ c) = 0 := by
    rw [← eval_swap D t (fun a b c => κ ⁅⁅x, a⁆, b⁆ c),
        ← eval_flip D t (fun a b c => κ ⁅⁅x, b⁆, a⁆ c),
        ← eval_swap D t (fun a b c => κ ⁅⁅x, c⁆, a⁆ b)]
    apply skew
    intro a b c
    rw [D.invariant.invariant ⁅x, c⁆, D.invariant.invariant ⁅x, c⁆, ← lie_skew a b, map_neg]
  rw [eq] at e
  have he := (smul_eq_zero.mp e.symm).resolve_left hd
  rw [map_eval, ← eval_flip D t (fun a b c => κ x (κ a b • c)),
    ← eval_swap D t (fun a b c => κ x (κ a c • b))]
  simp only [map_smul, smul_eq_mul, mul_comm (κ x _)] at he ⊢
  exact he

private theorem trace_term (hd : D.h ≠ 0) (f : 𝔤 →ₗ[ℂ] End ℂ M) (α : ℂ) :
    eval D t (fun a b c => (α * κ a b) • f c v) = 0 := by
  have e := congrArg ((LinearMap.applyₗ v).comp f) (trace_free D t hd)
  rw [map_eval, map_zero] at e
  simp only [map_smul, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply] at e
  simp only [mul_smul, eval_smul, e, smul_zero]


private theorem first_term (hd : D.h ≠ 0) (r : ℤ) :
    eval D t (fun a b c => A.op r a (F b (G c v))) =
      eval D t (fun a b c => F a (A.op r b (G c v))) := by
  have e : eval D t (fun a b c => A.op (r + -1) ⁅a, b⁆ (G c v)) = 0 := by
    apply skew
    intro a b c
    rw [← lie_skew a b, map_neg, LinearMap.neg_apply, neg_neg]
  simp only [A.comm r (-1), eval_add, e, add_zero]
  rw [eval_swap D t (fun a b c => F a (A.op r b (G c v)))]
  by_cases hr : r + -1 = 0
  · simp only [hr, ite_true, trace_term D t hd G, add_zero]
  · simp [hr, eval]

private theorem middle_term (hd : D.h ≠ 0) (r : ℤ) (hr : 0 ≤ r) :
    eval D t (fun a b c => F a (A.op r b (F c v))) = 0 := by
  rw [← eval_swap D t (fun a b c => F a (A.op r b (F c v))),
    ← eval_flip D t (fun a b c => F b (A.op r a (F c v)))]
  have e : eval D t (fun a b c => F c (A.op (r + -1) ⁅a, b⁆ v)) = 0 := by
    apply skew
    intro a b c
    rw [← lie_skew a b, map_neg, LinearMap.neg_apply, map_neg, neg_neg]
  simp only [A.comm r (-1), A.vacuum r hr, map_zero, zero_add, map_add, map_smul, eval_add, e]
  by_cases h' : r + -1 = 0
  · simp only [h', ite_true, trace_term D t hd F]
  · simp [h', eval]

/-- Covariance of the creation modes under a conformal generator. -/
def Covariant (P : End ℂ M) (n : ℤ) : Prop :=
  ∀ a u, P (F a u) = F a (P u) + A.op (n + -1) a u

variable {P : End ℂ M}

private theorem cube_pos {n : ℤ} (hn : 0 < n) (hd : D.h ≠ 0)
    (hp : P v = 0) (ha : A.Covariant P n) (hc : C.Covariant P n)
    (hm : eval D t (fun a b c => F a (A.op (n + -1) b (G c v))) = 0) :
    P (cube D t F G v) = 0 := by
  unfold Covariant at ha hc
  rw [cube, map_eval]
  simp only [ha, hc, hp, C.vacuum (n + -1) (by omega), map_zero, zero_add,
    eval_add, first_term D t A C hd, hm]

theorem cubic_pos {n : ℤ} (hn : 0 < n) (hd : D.h ≠ 0) (hc : A.Commutes C)
    (hp : P v = 0) (ha : A.Covariant P n) (hb : C.Covariant P n) :
    P (cubic D t A C) = 0 := by
  have mixed (B : VacuumCurrents κ k v) (E : VacuumCurrents κ l v)
      (he : B.Commutes E) :
      eval D t (fun a b c => B.op (-1) a (B.op (n + -1) b (E.op (-1) c v))) = 0 := by
    simp only [← he (n + -1) (-1), B.vacuum (n + -1) (by omega), map_zero]
    simp [eval]
  have mixed' : eval D t (fun a b c => G a (C.op (n + -1) b (F c v))) = 0 := by
    simp only [hc (-1) (n + -1), C.vacuum (n + -1) (by omega), map_zero]
    simp [eval]
  simp only [cubic, map_add, map_sub, map_smul,
    cube_pos D t A A hn hd hp ha ha (middle_term D t A hd _ (by omega)),
    cube_pos D t A C hn hd hp ha hb (mixed A C hc),
    cube_pos D t C A hn hd hp hb ha mixed',
    cube_pos D t C C hn hd hp hb hb (middle_term D t C hd _ (by omega)),
    smul_zero, add_zero, sub_zero]

private theorem cube_weight (hp : P v = 0) (ha : A.Covariant P 0) (hc : C.Covariant P 0) :
    P (cube D t F G v) = (3 : ℂ) • cube D t F G v := by
  unfold Covariant at ha hc
  simp only [cube, map_eval, ha, hc, hp, zero_add, map_zero, map_add, eval_add]
  module

theorem cubic_weight (hp : P v = 0) (ha : A.Covariant P 0) (hb : C.Covariant P 0) :
    P (cubic D t A C) = (3 : ℂ) • cubic D t A C := by
  simp only [cubic, map_add, map_sub, map_smul, cube_weight D t A A hp ha ha,
    cube_weight D t A C hp ha hb, cube_weight D t C A hp hb ha, cube_weight D t C C hp hb hb]
  module

end
end VOA.AffineGeneral.VacuumCurrents
