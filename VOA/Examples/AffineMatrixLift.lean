/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.SpecialLinearTrace

/-!
# Vacuum-channel recursion for a defining representation and its dual

All indices in the recursion are finite. The mode-zero and mode-one
identities follow from the current algebra, without a choice of
intertwining operators.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear
open scoped TensorProduct
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "tr" => Matrix.trace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V} {k : ℂ}
  (J : VacuumCurrents (form ι) k v)
local notation "A" => M →ₗ[ℂ] V

def orbit (x : S) (X : M) : M := x.val * X - X * x.val

theorem orbit_trace (x : S) (X : M) : tr (orbit x X) = 0 := by
  rw [orbit, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem orbit_mul (x : S) (X Y : M) :
    orbit x (X*Y) = orbit x X * Y + X * orbit x Y := by
  simp only [orbit, mul_sub, sub_mul, mul_assoc]
  abel

theorem orbit_shift (x : S) (z : ℂ) (X : M) :
    orbit x (shift z X) = shift z (orbit x X) := by
  rw [shift_apply, shift_apply, orbit_trace, zero_smul, add_zero]
  simp only [orbit, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
  abel

/-- Infinitesimal invariance of the matrix trace pairing. -/
theorem orbit_slide (x : S) (f : M → M → V) (hf : ∀ y, IsLinearMap ℂ fun a => f a y)
    (hg : ∀ a, IsLinearMap ℂ (f a)) :
    ∑ p : ι × ι, f (orbit x (unit p)) (unit p.swap) =
      -∑ p : ι × ι, f (unit p) (orbit x (unit p.swap)) := by
  rw [slide f hf hg (orbit x) (fun Y => -orbit x Y)]
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => map_neg ((hg (unit p)).mk' _) _
  intro a b
  simp only [orbit, neg_mul, mul_sub, sub_mul, Matrix.trace_neg, Matrix.trace_sub, mul_assoc]
  rw [Matrix.trace_mul_comm x.val (b*a), mul_assoc]
  abel

variable [Nonempty ι]

/-- One negative mode, with the scalar part projected out. -/
def step (r : ℕ) (f : A) : A where
  toFun X := ∑ p : ι × ι, J.op (-(r : ℤ)) (proj (unit p)) (f (X * unit p.swap))
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

theorem step_apply (r : ℕ) (f : A) (X : M) :
    step J r f X = ∑ p : ι × ι, J.op (-(r : ℤ)) (proj (unit p)) (f (X * unit p.swap)) := rfl

theorem step_exchange (r : ℕ) (x : S) (f : A) (X : M) :
    ∑ p : ι × ι, J.op (-(r : ℤ)) ⁅x,proj (unit p)⁆ (f (X * unit p.swap)) =
    -∑ p : ι × ι, J.op (-(r : ℤ)) (proj (unit p)) (f (X * orbit x (unit p.swap))) := by
  simp_rw [lie_proj]
  exact orbit_slide x (fun a b => J.op (-(r : ℤ)) (proj a) (f (X*b)))
    (by intro; constructor <;> intros <;> simp)
    (by intro; constructor <;> intros <;> simp [mul_add])

def Equivariant (f : A) : Prop := ∀ x X, J.op 0 x (f X) = f (orbit x X)

theorem step_zero (r : ℕ) (f : A) (hf : Equivariant J f) :
    Equivariant J (step J r f) := by
  intro x X
  simp only [step_apply, map_sum, J.comm 0, zero_add, Int.cast_zero, zero_mul, ite_self,
    zero_smul, add_zero, hf x, orbit_mul, map_add, Finset.sum_add_distrib]
  rw [step_exchange]
  abel

/-- Initial trace contraction. -/
def seed (v : V) : A where
  toFun X := tr X • v
  map_add' := by intros; simp [add_smul]
  map_smul' := by intros; simp [mul_smul]

/-- The coefficient of degree d is constructed entirely in the vacuum module. -/
def lift : ℕ → A
  | 0 => seed v
  | d+1 =>
    (-(∑ r ∈ Finset.range (d+1), step J (r+1) (lift (d-r)))).comp
      (unshift (((d+1 : ℕ) : ℂ) * (k+N)))
termination_by d => d
decreasing_by omega

theorem lift_zero (X : M) : lift J 0 X = tr X • v := by rw [lift]; rfl

variable (hk : Regular ι k)

include hk in
theorem equation (d : ℕ) (X : M) :
    lift J d (shift (d * (k+N)) X) =
      -∑ r ∈ Finset.range d, step J (r+1) (lift J (d-1-r)) X := by
  cases d with
  | zero => rw [lift_zero, trace_shift]; simp
  | succ d =>
    obtain ⟨h,g⟩ := hk (d+1) (by omega)
    rw [lift, LinearMap.comp_apply, unshift_shift h g, LinearMap.neg_apply, LinearMap.sum_apply]
    simp

include hk in
theorem lift_equivariant (d : ℕ) : Equivariant J (lift J d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x X
    by_cases hd : d = 0
    · subst d
      rw [lift_zero, map_smul, J.vacuum _ le_rfl, lift_zero, orbit_trace, zero_smul, smul_zero]
    obtain ⟨a,b⟩ := hk d (by omega)
    obtain ⟨Y, rfl⟩ : ∃ Y, shift (d * (k+N)) Y = X := ⟨_, shift_unshift a b X⟩
    rw [equation J hk, orbit_shift, equation J hk, map_neg, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ =>
      step_zero J _ _ (ih (d-1-r) (by omega)) x Y

/-- Commutator of mode one with the current in a single step. -/
def residue (r : ℕ) (x : S) (f : A) (X : M) : V :=
  ∑ p : ι × ι, (J.op (-(r : ℤ)) ⁅x,proj (unit p)⁆ (f (X * unit p.swap)) +
    (if r = 0 then k * form ι x (proj (unit p)) else 0) • f (X * unit p.swap))

theorem step_one (r : ℕ) (x : S) (f : A) (X : M) :
    J.op 1 x (step J (r+1) f X) =
    (∑ p : ι × ι, J.op (-((r+1 : ℕ) : ℤ)) (proj (unit p))
      (J.op 1 x (f (X * unit p.swap)))) + residue J r x f X := by
  have ht : (1 : ℤ) + -((r+1 : ℕ) : ℤ) = -(r : ℤ) := by omega
  simp only [step_apply, map_sum, J.comm 1, ht, neg_eq_zero, Int.natCast_eq_zero,
    Int.cast_one, one_mul, Finset.sum_add_distrib, residue, add_assoc]

theorem step_collect (r : ℕ) (x : S) (f : A) (X : M) :
    (∑ p : ι × ι, J.op (-((r+1 : ℕ) : ℤ)) (proj (unit p))
      (-f (X * unit p.swap * x.val))) + residue J (r+1) x f X =
    -step J (r+1) f (X*x.val) := by
  simp only [residue, Nat.succ_ne_zero, ite_false, zero_smul, add_zero, map_neg,
    Finset.sum_neg_distrib]
  rw [step_exchange, ← neg_add, ← Finset.sum_add_distrib, step_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← map_add, ← map_add, orbit, mul_sub, mul_assoc, mul_assoc]
  simp

def correction (k : ℂ) (x : S) (X : M) : M :=
  tr X • x.val - tr (X*x.val) • (1 : M) + N • (X*x.val) + k • (X*x.val)

theorem residue_zero (x : S) (f : A) (hf : Equivariant J f) (X : M) :
    residue J 0 x f X = f (correction k x X) := by
  have h := congrArg f (channel x.val X x.property)
  have h' : ∑ p : ι × ι, (k * form ι x (proj (unit p))) • f (X * unit p.swap) =
      f (k • (X*x.val)) := by
    conv_rhs => rw [← expand_dual x.val]
    simp only [map_smul, Finset.mul_sum, map_sum, Finset.smul_sum, pair_proj,
      mul_smul, mul_smul_comm]
  simp only [residue, Nat.cast_zero, neg_zero, hf _ _, orbit, proj_lie, ite_true,
    Finset.sum_add_distrib]
  rw [h', correction, map_add]
  simp only [map_sum] at h
  exact congrArg (· + _) h

omit [Nonempty ι] in
theorem shifted_correction (d : ℕ) (x : S) (X : M) :
    shift (d * (k+N)) (X*x.val) + correction k x X =
      shift (((d+1 : ℕ) : ℂ) * (k+N)) X * x.val := by
  simp only [shift_apply, correction, add_mul, smul_mul_assoc, one_mul, Nat.cast_add,
    Nat.cast_one]
  module

include hk in
theorem lift_one (d : ℕ) (x : S) (X : M) :
    J.op 1 x (lift J (d+1) X) = -lift J d (X * x.val) := by
  induction d using Nat.strong_induction_on generalizing X with
  | h d ih =>
    obtain ⟨a,b⟩ := hk (d+1) (by omega)
    obtain ⟨Y, rfl⟩ : ∃ Y, shift (((d+1 : ℕ) : ℂ) * (k+N)) Y = X :=
      ⟨_, shift_unshift a b X⟩
    rw [equation J hk, map_neg, map_sum, ← shifted_correction, map_add, equation J hk]
    simp only [Nat.add_sub_cancel, step_one, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun r =>
      residue J r x (lift J (d-r)) Y), Nat.sub_self, Nat.sub_zero,
      residue_zero J x _ (lift_equivariant J hk d)]
    simp only [lift_zero, map_smul, J.vacuum 1 (by decide), smul_zero, map_zero,
      Finset.sum_const_zero, add_zero]
    rw [← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun r hr => ?_
    have lt := Finset.mem_range.mp hr
    have eq1 : d-(r+1) = d-1-r := by omega
    rw [eq1]
    convert step_collect J r x (lift J (d-1-r)) Y using 2
    refine Finset.sum_congr rfl fun p _ => ?_
    have eq2 : d-r = d-1-r+1 := by omega
    rw [eq2, ih (d-1-r) (by omega)]

include hk in
/-- Positive-mode Ward identity, including vanishing above the degree. -/
theorem lift_positive (m : ℕ) (hm : 0 < m) (d : ℕ) (x : S) (X : M) :
    J.op m x (lift J d X) = if m ≤ d then -lift J (d-m) (X*x.val) else 0 := by
  have first (n : ℕ) (a : S) (Y : M) :
      J.op 1 a (lift J n Y) = if 1 ≤ n then -lift J (n-1) (Y*a.val) else 0 := by
    cases n with
    | zero => rw [lift_zero, map_smul, J.vacuum _ (by decide), smul_zero, ite_eq_right (by decide)]
    | succ n => rw [lift_one J hk, ite_eq_left (by omega), Nat.add_sub_cancel]
  induction m, hm using Nat.le_induction generalizing d x X with
  | base => simpa using first d x X
  | succ m hm ih =>
    have bracket (a b : S) :
        J.op (↑(m+1 : ℕ)) ⁅a,b⁆ (lift J d X) =
          if m+1 ≤ d then -lift J (d-(m+1)) (X*⁅a,b⁆.val) else 0 := by
      have e := J.comm m 1 a b (lift J d X)
      rw [ite_eq_right (by omega), zero_smul, add_zero, first, ih] at e
      rw [Nat.cast_succ]
      by_cases h : m+1 ≤ d
      · rw [ite_eq_left h, sl_bracket, mul_sub, map_sub]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), map_neg, ih, ite_eq_left (by omega),
          map_neg, first, ite_eq_left (by omega), show d-1-m = d-(m+1) by omega,
          show d-m-1 = d-(m+1) by omega, mul_assoc, mul_assoc] at e
        exact (eq_sub_of_add_eq' e.symm).trans (by abel)
      · rw [ite_eq_right h]
        have hl : J.op m a (if 1 ≤ d then -lift J (d-1) (X*b.val) else 0) = 0 := by
          split
          · rw [map_neg, ih, ite_eq_right (by omega), neg_zero]
          · exact map_zero _
        have hr : J.op 1 b (if m ≤ d then -lift J (d-m) (X*a.val) else 0) = 0 := by
          split
          · rw [map_neg, first, ite_eq_right (by omega), neg_zero]
          · exact map_zero _
        rw [hl, hr, zero_add] at e
        exact e.symm
    let rhs : S →ₗ[ℂ] V :=
      { toFun := fun a => if m+1 ≤ d then -lift J (d-(m+1)) (X*a.val) else 0
        map_add' := by intros; split <;> simp [mul_add, add_comm]
        map_smul' := by intros; split <;> simp }
    let delta := (J.op (↑(m+1 : ℕ))).flip (lift J d X) - rhs
    have kill (a b : S) : delta ⁅a,b⁆ = 0 := sub_eq_zero.mpr (bracket a b)
    have e := congrArg delta (adjoint x)
    rw [map_sum, map_smul] at e
    simp only [kill, Finset.sum_const_zero] at e
    exact sub_eq_zero.mp ((smul_eq_zero.mp e.symm).resolve_left (mul_ne_zero two_ne_zero card_ne) :
      delta x = 0)

end
end VOA.AffineGeneral.MatrixCurrent
