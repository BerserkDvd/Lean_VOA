/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring

/-!
# Rational specialization and independence

Only scalar matrix elements are needed for the determinant argument.
The vector spaces of the original family may vary with the parameter.
-/

namespace VOA
noncomputable section
variable {L K : Type*} [Field K]

/-- A family of scalars evaluated at parameters t has a rational expression
regular at zero, with prescribed value there and no poles on the family. -/
def Specializes (t : L → K) (f : L → K) (c : K) : Prop :=
  ∃ p q : Polynomial K, q.eval 0 ≠ 0 ∧ p.eval 0 = c * q.eval 0 ∧
    ∀ x, q.eval (t x) ≠ 0 ∧ p.eval (t x) = f x * q.eval (t x)

namespace Specializes
open Polynomial

variable {t f g : L → K} {a b : K}

theorem const (t : L → K) (c : K) : Specializes t (fun _ => c) c :=
  ⟨C c, 1, by simp⟩

theorem parameter (t : L → K) : Specializes t t 0 :=
  ⟨X, 1, by simp⟩

theorem mul (h : Specializes t f a) (k : Specializes t g b) :
    Specializes t (fun x => f x * g x) (a*b) := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  obtain ⟨r,s,hs,hr,k⟩ := k
  refine ⟨p*r, q*s, by simpa using mul_ne_zero hq hs, ?_, fun x => ?_⟩
  · rw [eval_mul, eval_mul, hp, hr]; ring
  rw [eval_mul, eval_mul, (h x).2, (k x).2]
  exact ⟨mul_ne_zero (h x).1 (k x).1, by ring⟩

theorem add (h : Specializes t f a) (k : Specializes t g b) :
    Specializes t (fun x => f x + g x) (a+b) := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  obtain ⟨r,s,hs,hr,k⟩ := k
  refine ⟨p*s+r*q, q*s, by simpa using mul_ne_zero hq hs, ?_, fun x => ?_⟩
  · simp only [eval_add, eval_mul, hp, hr]; ring
  simp only [eval_add, eval_mul, (h x).2, (k x).2]
  exact ⟨mul_ne_zero (h x).1 (k x).1, by ring⟩

theorem neg (h : Specializes t f a) : Specializes t (fun x => -f x) (-a) := by
  simpa only [neg_one_mul] using (const t (-1)).mul h

theorem sub (h : Specializes t f a) (k : Specializes t g b) :
    Specializes t (fun x => f x - g x) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem inv (h : Specializes t f a) (ha : a ≠ 0) (hf : ∀ x, f x ≠ 0) :
    Specializes t (fun x => (f x)⁻¹) a⁻¹ := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  refine ⟨q,p, hp.symm ▸ mul_ne_zero ha hq, by rw [hp, inv_mul_cancel_left₀ ha], fun x => ?_⟩
  rw [(h x).2]
  exact ⟨mul_ne_zero (hf x) (h x).1, (inv_mul_cancel_left₀ (hf x) _).symm⟩

theorem sum {ι : Type*} (s : Finset ι) {u : L → ι → K} {v : ι → K}
    (h : ∀ i ∈ s, Specializes t (fun x => u x i) (v i)) :
    Specializes t (fun x => ∑ i ∈ s, u x i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const t 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_exists {ι : Type*} (s : Finset ι) {u : L → ι → K}
    (h : ∀ i ∈ s, ∃ c, Specializes t (fun x => u x i) c) :
    ∃ c, Specializes t (fun x => ∑ i ∈ s, u x i) c := by
  classical
  have hh (i : ι) : ∃ c, i ∈ s → Specializes t (fun x => u x i) c := by
    by_cases hi : i ∈ s
    · exact (h i hi).imp fun _ e _ => e
    · exact ⟨0, fun e => (hi e).elim⟩
  choose v hv using hh
  exact ⟨_, sum s (v := v) hv⟩

theorem prod {ι : Type*} (s : Finset ι) {u : L → ι → K} {v : ι → K}
    (h : ∀ i ∈ s, Specializes t (fun x => u x i) (v i)) :
    Specializes t (fun x => ∏ i ∈ s, u x i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const t 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem finite_zero (h : Specializes t f a) (ht : Function.Injective t) (ha : a ≠ 0) :
    {x | f x = 0}.Finite := by
  obtain ⟨p,q,hq,hp,h⟩ := h
  have hn : p ≠ 0 := fun e => (mul_ne_zero ha hq) (hp.symm.trans (by simp [e]))
  apply ((finite_setOfPred_isRoot hn).preimage ht.injOn).subset
  intro x hx
  change f x = 0 at hx
  exact (h x).2.trans (by rw [hx, zero_mul])

theorem affine_inverse (k : L → K) (hk : ∀ x, k x ≠ 0) (a b : K) (ha : a ≠ 0)
    (h : ∀ x, a * k x + b ≠ 0) :
    Specializes (fun x => (k x)⁻¹) (fun x => (a * k x + b)⁻¹) 0 := by
  refine ⟨X, C a + C b * X, by simpa, by simp, fun x => ?_⟩
  have e : a + b * (k x)⁻¹ = (a * k x + b) * (k x)⁻¹ := by
    rw [add_mul, mul_inv_cancel_right₀ (hk x)]
  simp only [eval_X, eval_add, eval_C, eval_mul, e]
  exact ⟨mul_ne_zero (h x) (inv_ne_zero (hk x)), (inv_mul_cancel_left₀ (h x) _).symm⟩

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : L → Matrix ι ι K} {B : Matrix ι ι K}
    (h : ∀ i j, Specializes t (fun x => A x i j) (B i j)) :
    Specializes t (fun x => (A x).det) B.det := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ _
  exact (const t _).mul (prod Finset.univ fun i _ => h _ _)

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Independence at a regular specialization persists off a finite set.
Only the scalar tests on the target space need rational expressions. -/
theorem independent {ι : Type*} [Finite ι] {v : ι → V} {u : L → ι → V}
    (ht : Function.Injective t) (hv : LinearIndependent K v)
    (h : ∀ i, ∀ b : V →ₗ[K] K, Specializes t (fun x => b (u x i)) (b (v i))) :
    {x | ¬ LinearIndependent K (u x)}.Finite := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨f,hf⟩ := hv.repr.exists_extend
  let U : V →ₗ[K] (ι → K) := LinearMap.pi (fun i => (Finsupp.lapply i).comp f)
  let A (x : L) := Matrix.of fun i j => U (u x i) j
  have H : Specializes t (fun x => (A x).det) (1 : Matrix ι ι K).det := by
    apply det
    intro i j
    have e : U (v i) j = (1 : Matrix ι ι K) i j := by
      have hf' : f (v i) = Finsupp.single i 1 := by
        have h0 := DFunLike.congr_fun hf
          (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ : Submodule.span K (Set.range v))
        exact h0.trans (hv.repr_eq_single i _ rfl)
      change f (v i) j = _
      rw [hf', Finsupp.single_apply, Matrix.one_apply]
    rw [← e]
    exact h i ((LinearMap.proj j).comp U)
  apply (H.finite_zero ht (by simp)).subset
  intro x hx
  by_contra ne
  exact hx (LinearIndependent.of_comp U (Matrix.linearIndependent_rows_of_det_ne_zero ne))

end Specializes
end
end VOA
