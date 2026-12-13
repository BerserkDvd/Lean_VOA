/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.LieData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Symmetric invariant cubics and the adjoint Casimir

For an invariant cubic, the cross term of the Casimir on any two
slots acts by minus the dual Coxeter number. This computes the extra
term when a positive current crosses two creation operators.
-/

namespace VOA.AffineGeneral

noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- An invariant symmetric trilinear form on a Lie algebra. -/
structure InvariantCubic (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] where
  form : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] ℂ
  swap : ∀ a b c, form a b c = form b a c
  flip : ∀ a b c, form a b c = form a c b
  inv : ∀ x a b c : 𝔤, form ⁅x, a⁆ b c + form a ⁅x, b⁆ c + form a b ⁅x, c⁆ = 0

namespace InvariantCubic

variable (D : LieData κ ι) (t : InvariantCubic 𝔤)

local notation "b" => LieData.basis D
local notation "d" => LieData.dual D
local notation "T" => InvariantCubic.form t

theorem dual_sum (x : 𝔤) : ∑ i, κ x (b i) • d i = x := by
  apply sub_eq_zero.mp
  apply D.form_right_nondegenerate
  intro y
  rw [map_sub, map_sum]
  simp only [map_smul, smul_eq_mul, D.form_dual_coordinates]
  have e := congrArg (κ x) (D.reconstruct y)
  simp only [map_sum, map_smul, smul_eq_mul] at e
  rw [D.invariant.symm y x, ← e, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dual_exchange (f : 𝔤 → 𝔤 → M)
    (hf : ∀ y, IsLinearMap ℂ fun x => f x y) (hg : ∀ x, IsLinearMap ℂ (f x)) :
    ∑ i, f (b i) (d i) = ∑ i, f (d i) (b i) := by
  have e (g : 𝔤 → M) (h : IsLinearMap ℂ g) (i : ι) :
      g (d i) = ∑ j, D.kappaInv i j • g (b j) := by
    change h.mk' _ (d i) = ∑ j, D.kappaInv i j • h.mk' _ (b j)
    rw [show d i = _ from D.dualGenerator_expand i, map_sum]
    simp only [map_smul]
  simp_rw [fun i => e _ (hg (b i)) i, fun i => e _ (hf (b i)) i]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [D.kappaInv_symm]

/-- The pairwise Casimir applied to the first two arguments of the form. -/
def cross (x y z : 𝔤) : ℂ := ∑ i, T ⁅b i,x⁆ ⁅d i,y⁆ z

theorem cross_symm (x y z : 𝔤) : cross D t x y z = cross D t y x z := by
  unfold cross
  rw [dual_exchange D (fun u v => T ⁅u, x⁆ ⁅v, y⁆ z)]
  · exact Finset.sum_congr rfl fun i _ => t.swap _ _ _
  · intro v
    constructor <;> intros <;> simp [add_lie, smul_lie]
  · intro u
    constructor <;> intros <;> simp [add_lie, smul_lie]

theorem cross_sum (x y z : 𝔤) :
    cross D t x y z + cross D t x z y = -(2 * D.h) * T x y z := by
  have e := congrArg (fun u => T u y z) (D.casimir x)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e
  rw [cross_symm D t x y z, cross_symm D t x z y, cross, cross, neg_mul, ← e,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [t.swap ⁅b i,y⁆, t.swap ⁅b i,z⁆, t.flip ⁅d i,x⁆ ⁅b i,z⁆]
  linear_combination t.inv (b i) ⁅d i,x⁆ y z

theorem cross_eq (x y z : 𝔤) :
    cross D t x y z = -D.h * T x y z := by
  have e₁ := cross_sum D t x y z
  have e₂ := cross_sum D t y x z
  have e₃ := cross_sum D t z x y
  rw [cross_symm D t y x z, t.swap y x z] at e₂
  rw [cross_symm D t z x y, cross_symm D t z y x, t.swap z x y, t.flip x z y] at e₃
  linear_combination (e₁ + e₂ - e₃) / 2

/-- The transpose of the adjoint action is its negative. -/
theorem dual_ad (x y : 𝔤) : ∑ i, κ ⁅x,b i⁆ y • d i = ⁅y, x⁆ := by
  conv_rhs => rw [← dual_sum D ⁅y, x⁆]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.invariant.symm ⁅x,b i⁆, D.invariant.invariant]

theorem skew_trace (y z : 𝔤) : ∑ i, T ⁅b i,y⁆ (d i) z = 0 := by
  have e : ∑ i, T ⁅b i,y⁆ (d i) z = ∑ i, T ⁅y,b i⁆ (d i) z := by
    calc
      _ = ∑ i, ∑ j, κ ⁅b i,y⁆ (d j) * T (b j) (d i) z := by
        apply Finset.sum_congr rfl
        intro i _
        have h := congrArg (fun u => T u (d i) z) (D.reconstruct ⁅b i,y⁆)
        simpa only [D.form_dual_coordinates, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul] using h.symm
      _ = ∑ j, T (b j) ⁅y,d j⁆ z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg (fun u => T (b j) u z) (dual_ad D y (d j))
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
        simpa only [← lie_skew y, map_neg, neg_mul, Finset.sum_neg_distrib,
          LinearMap.neg_apply, neg_eq_iff_eq_neg] using h
      _ = _ := by
        rw [dual_exchange D (fun u v => T u ⁅y, v⁆ z)]
        · exact Finset.sum_congr rfl fun i _ => t.swap _ _ _
        · intro v
          constructor <;> intros <;> simp
        · intro u
          constructor <;> intros <;> simp [lie_add, lie_smul]
  have h : ∑ i, T ⁅y,b i⁆ (d i) z = -∑ i, T ⁅b i,y⁆ (d i) z := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← lie_skew (b i) y, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg]
  linear_combination (e.trans h) / 2

theorem double_bracket (x y z : 𝔤) :
    ∑ i, T ⁅⁅b i,y⁆,x⁆ (d i) z = D.h * T x y z := by
  rw [← neg_neg (D.h * T x y z), ← neg_mul, ← cross_eq D t,
    cross_symm, cross]
  conv_rhs => rw [← add_zero (-_), ← skew_trace D t y ⁅x, z⁆, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := t.inv x ⁅b i,y⁆ (d i) z
  rw [← lie_skew ⁅b i,y⁆ x, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
    ← lie_skew (d i) x, map_neg, LinearMap.neg_apply]
  linear_combination -h

/-- Contract any three-slot expression against the raised tensor. -/
def eval (f : 𝔤 → 𝔤 → 𝔤 → M) : M :=
  ∑ i, ∑ j, ∑ k, T (d i) (d j) (d k) • f (b i) (b j) (b k)

theorem eval_swap (f : 𝔤 → 𝔤 → 𝔤 → M) :
    eval D t (fun u v w => f v u w) = eval D t f := by
  unfold eval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun k _ => by rw [t.swap]

theorem eval_flip (f : 𝔤 → 𝔤 → 𝔤 → M) :
    eval D t (fun u v w => f u w v) = eval D t f := by
  unfold eval
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [t.flip]

theorem eval_add (f g : 𝔤 → 𝔤 → 𝔤 → M) :
    eval D t (fun u v w => f u v w + g u v w) = eval D t f + eval D t g := by
  simp only [eval, smul_add, Finset.sum_add_distrib]

theorem eval_smul (c : ℂ) (f : 𝔤 → 𝔤 → 𝔤 → M) :
    eval D t (fun u v w => c • f u v w) = c • eval D t f := by
  simp only [eval, Finset.smul_sum, smul_comm c]

theorem map_eval {N : Type*} [AddCommGroup N] [Module ℂ N]
    (p : M →ₗ[ℂ] N) (f : 𝔤 → 𝔤 → 𝔤 → M) :
    p (eval D t f) = eval D t (fun u v w => p (f u v w)) := by
  simp only [eval, map_sum, map_smul]

private theorem move_ad (x : 𝔤) (p : 𝔤 →ₗ[ℂ] ℂ) {f : 𝔤 → M} (hf : IsLinearMap ℂ f) :
    ∑ i, p (d i) • f ⁅x,b i⁆ = ∑ j, -p ⁅x,d j⁆ • f (b j) := by
  have e (a : 𝔤) : f a = ∑ j, κ a (d j) • f (b j) := by
    have h := congrArg (hf.mk' _) (D.reconstruct a)
    simpa only [map_sum, map_smul, D.form_dual_coordinates] using! h.symm
  simp_rw [fun i => e ⁅x,b i⁆, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  have h := congrArg p (dual_ad D x (d j))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [← lie_skew (d j) x, map_neg] at h
  rw [← h]
  simp only [mul_comm]

/-- The raised tensor is fixed by the diagonal finite Lie algebra. -/
theorem eval_invariant (x : 𝔤) (f : 𝔤 → 𝔤 → 𝔤 → M)
    (ha : ∀ v w, IsLinearMap ℂ fun u => f u v w)
    (hb : ∀ u w, IsLinearMap ℂ fun v => f u v w)
    (hc : ∀ u v, IsLinearMap ℂ (f u v)) :
    eval D t (fun u v w => f ⁅x, u⁆ v w) + eval D t (fun u v w => f u ⁅x, v⁆ w) +
      eval D t (fun u v w => f u v ⁅x, w⁆) = 0 := by
  have first : eval D t (fun u v w => f ⁅x, u⁆ v w) =
      ∑ i, ∑ j, ∑ k, -T ⁅x,d i⁆ (d j) (d k) • f (b i) (b j) (b k) := by
    rw [eval, Finset.sum_comm, Finset.sum_comm (f := fun i j =>
      ∑ k, -T ⁅x,d i⁆ (d j) (d k) • f (b i) (b j) (b k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i k =>
      -T ⁅x,d i⁆ (d j) (d k) • f (b i) (b j) (b k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e (u : 𝔤) : T (d j) (d k) u = T u (d j) (d k) := by
      rw [t.flip (d j), t.swap (d j)]
    simpa only [e] using
      move_ad D x (T (d j) (d k)) (ha (b j) (b k))
  have second : eval D t (fun u v w => f u ⁅x, v⁆ w) =
      ∑ i, ∑ j, ∑ k, -T (d i) ⁅x,d j⁆ (d k) • f (b i) (b j) (b k) := by
    unfold eval
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j k =>
      -T (d i) ⁅x,d j⁆ (d k) • f (b i) (b j) (b k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa only [t.flip (d i) (d k)] using move_ad D x (T (d i) (d k)) (hb (b i) (b k))
  have third : eval D t (fun u v w => f u v ⁅x, w⁆) =
      ∑ i, ∑ j, ∑ k, -T (d i) (d j) ⁅x,d k⁆ • f (b i) (b j) (b k) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      move_ad D x (T (d i) (d j)) (hc (b i) (b j))
  rw [first, second, third]
  simp only [← Finset.sum_add_distrib, ← add_smul, ← neg_add, t.inv, neg_zero,
    zero_smul, Finset.sum_const_zero]

omit [DecidableEq ι] [Module ℂ M] in
private theorem rotate (f : ι → ι → ι → M) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem contract_one (x y z : 𝔤) :
    ∑ i, ∑ j, T (d i) (d j) z * κ ⁅⁅x,b i⁆,b j⁆ y = D.h * T x y z := by
  rw [Finset.sum_comm, ← double_bracket D t x y z]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (fun u => T u (d j) z) (dual_ad D x ⁅b j,y⁆)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.invariant.invariant ⁅x,b i⁆, mul_comm]

/-- Two successive brackets on distinct legs give h times the metric contraction. -/
theorem eval_double (x : 𝔤) (f : 𝔤 → 𝔤 → M)
    (hf : ∀ w, IsLinearMap ℂ fun v => f v w) :
    eval D t (fun u v w => f ⁅⁅x, u⁆,v⁆ w) =
      D.h • eval D t (fun u v w => κ x u • f v w) := by
  have e (u w : 𝔤) : f u w = ∑ j, κ u (d j) • f (b j) w := by
    have h := congrArg ((hf w).mk' _) (D.reconstruct u)
    simpa only [map_sum, map_smul, D.form_dual_coordinates] using! h.symm
  have key (y z : 𝔤) :
      ∑ i, ∑ j, T (d i) (d j) z * κ ⁅⁅x,b i⁆,b j⁆ y =
        D.h * ∑ i, T (d i) y z * κ x (b i) := by
    have h := congrArg (fun u => T u y z) (dual_sum D x)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
    rw [contract_one, ← h]
    simp only [mul_comm]
  have point (k : ι) :
      ∑ i, ∑ j, T (d i) (d j) (d k) • f ⁅⁅x,b i⁆,b j⁆ (b k) =
        D.h • ∑ i, ∑ j, T (d i) (d j) (d k) • κ x (b i) • f (b j) (b k) := by
    simp_rw [fun i j => e ⁅⁅x,b i⁆,b j⁆ (b k), Finset.smul_sum, smul_smul]
    rw [rotate]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [← Finset.sum_smul, ← Finset.mul_sum, key]
  unfold eval
  rw [rotate]
  conv_rhs => rw [rotate, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => point k

end InvariantCubic
end
end VOA.AffineGeneral
