/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.DeterminingSet
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Determining sets for rational functions

A set determining polynomial restrictions also determines rational functions
whose denominators have no zero on the domain. The domain can itself satisfy
polynomial equations. The grid and one-variable criteria supply examples.
-/

namespace VOA.RationalFamily

open MvPolynomial

noncomputable section

variable {σ K : Type*} [Field K] {D : Set (σ → K)}

/-- A scalar function on a parameter domain with a pole-free rational presentation. -/
def RationalOn (f : D → K) : Prop :=
  ∃ p q : MvPolynomial σ K, ∀ x : D, eval x.val q ≠ 0 ∧ f x = eval x.val p / eval x.val q

namespace RationalOn

variable {f g : D → K}

theorem polynomial (p : MvPolynomial σ K) : RationalOn (fun x : D => eval x.val p) :=
  ⟨p, 1, fun _ => by simp⟩

theorem const (c : K) : RationalOn (fun _ : D => c) :=
  ⟨MvPolynomial.C c, 1, fun _ => by simp⟩

theorem add (hf : RationalOn f) (hg : RationalOn g) : RationalOn (fun x => f x + g x) := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨p, q, hpq⟩ := hg
  refine ⟨a * q + b * p, b * q, fun x => ?_⟩
  simp only [map_mul, (hab x).2, (hpq x).2, map_add]
  exact ⟨mul_ne_zero (hab x).1 (hpq x).1, div_add_div _ _ (hab x).1 (hpq x).1⟩

theorem mul (hf : RationalOn f) (hg : RationalOn g) : RationalOn (fun x => f x * g x) := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨p, q, hpq⟩ := hg
  refine ⟨a * p, b * q, fun x => ?_⟩
  simp only [map_mul, (hab x).2, (hpq x).2]
  exact ⟨mul_ne_zero (hab x).1 (hpq x).1, div_mul_div_comm ..⟩

theorem inv (hf : RationalOn f) (hne : ∀ x, f x ≠ 0) : RationalOn (fun x => (f x)⁻¹) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨b, a, fun x => ?_⟩
  simp only [(hab x).2, inv_div]
  exact ⟨fun h => hne x (by rw [(hab x).2, h, zero_div]), trivial⟩

end RationalOn

/-- Rational functions with a denominator nonzero everywhere on `D`. -/
def rationalFunctions (D : Set (σ → K)) : Subalgebra K (D → K) where
  carrier := {f | RationalOn f}
  add_mem' := RationalOn.add
  mul_mem' := RationalOn.mul
  algebraMap_mem' := RationalOn.const
  zero_mem' := RationalOn.const 0
  one_mem' := RationalOn.const 1

@[simp] theorem mem_rationalFunctions {f : D → K} :
    f ∈ rationalFunctions D ↔ RationalOn f := Iff.rfl

/-- It suffices to determine the restrictions of polynomials to the domain.
This condition makes no assumption about the dimension of the domain. -/
theorem determines_of_polynomials {s : Set D}
    (h : ∀ p q : MvPolynomial σ K, (∀ x ∈ s, eval x.val p = eval x.val q) →
      ∀ x : D, eval x.val p = eval x.val q) :
    Determines (K := K) (rationalFunctions D) s := by
  rintro f ⟨a, b, hab⟩ g ⟨p, q, hpq⟩ he
  have e : ∀ x ∈ s, eval x.val (a * q) = eval x.val (p * b) := by
    intro x hx
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (hab x).1 (hpq x).1).mp
      ((hab x).2.symm.trans ((he hx).trans (hpq x).2))
  funext x
  rw [(hab x).2, (hpq x).2, div_eq_div_iff (hab x).1 (hpq x).1]
  simpa only [map_mul] using h _ _ e x

/-- An infinite grid in each coordinate suffices even after excluding the
zeros of a nonzero polynomial. -/
theorem determines_of_grid {s : Set D} (t : σ → Set K)
    (ht : ∀ i, (t i).Infinite) (r : MvPolynomial σ K) (hr : r ≠ 0)
    (hs : ∀ x ∈ Set.pi Set.univ t, eval x r ≠ 0 → ∃ hx : x ∈ D, (⟨x, hx⟩ : D) ∈ s) :
    Determines (K := K) (rationalFunctions D) s := by
  apply determines_of_polynomials
  intro p q he y
  have h : r * p = r * q := by
    apply MvPolynomial.funext_set t ht
    intro x hx
    rw [map_mul, map_mul]
    by_cases hz : eval x r = 0
    · rw [hz, zero_mul, zero_mul]
    obtain ⟨hd, hm⟩ := hs x hx hz
    exact congrArg (eval x r * ·) (he ⟨x, hd⟩ hm)
  exact congrArg (eval y.val) (mul_left_cancel₀ hr h)

/-- In one variable any infinite subset of the domain is determining. -/
theorem determines_of_infinite [Unique σ] {s : Set D} (hs : s.Infinite) :
    Determines (K := K) (rationalFunctions D) s := by
  let a : D → K := fun x => x.val default
  have hi : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i default]
    exact h
  apply determines_of_grid (fun _ => a '' s) (fun _ => hs.image hi.injOn) 1 one_ne_zero
  intro x hx _
  obtain ⟨y, hy, he⟩ := hx default (Set.mem_univ _)
  have h : x = y.val := by
    funext i
    rw [Subsingleton.elim i default]
    exact he.symm
  subst x
  exact ⟨y.property, hy⟩

end
end VOA.RationalFamily
