/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.LeadingSymbol
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Ordered creation words with independent leading coefficients

Allow the filtration cost of a letter to depend on the generating
field. Any fixed choice of ordering gives the same independence result.
-/

namespace VOA.CreationWord

open MvPolynomial
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {R : Type*} [CommRing R] [Algebra ℂ R]
  {I : Type*} [DecidableEq I]
  (U : SuperVertexAlgebra V) (u : I → V)

/-- A letter (i,n) applies the mode with index -n-1 of the i-th field. -/
def state : List (I × ℕ) → V
  | [] => U.vacuum
  | a :: w => mode (U.Y (u a.1)) (-(a.2 : ℤ) - 1) (state w)

def cost (d : I → ℕ) (w : List (I × ℕ)) : ℕ := (w.map fun a => d a.1).sum

def poly (w : List (I × ℕ)) : MvPolynomial (I × ℕ) ℂ :=
  monomial (Multiset.toFinsupp (w : Multiset (I × ℕ))) 1

theorem poly_cons (a : I × ℕ) (w : List (I × ℕ)) :
    poly (a :: w) = X a * poly w := by
  rw [poly, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton, add_comm, monomial_add_single, pow_one, mul_comm]
  rfl

theorem poly_independent {τ : Type*} (w : τ → List (I × ℕ))
    (hi : Function.Injective fun t => (w t : Multiset (I × ℕ))) :
    LinearIndependent ℂ (fun t => poly (w t)) := by
  apply (basisMonomials (I × ℕ) ℂ).linearIndependent.comp
    (fun t => Multiset.toFinsupp (w t : Multiset (I × ℕ)))
  exact Multiset.toFinsupp.injective.comp hi

variable (S : LeadingSymbol V R) (d : I → ℕ) (f : I → PowerSeries R)
  (hv : S.has 0 U.vacuum 1) (hs : ∀ i, S.Represents U (d i) (u i) (f i))

def coefficients (a : I × ℕ) : R := PowerSeries.coeff a.2 (f a.1)

include hv hs in
theorem symbol (w : List (I × ℕ)) :
    S.has (cost d w) (state U u w) (aeval (coefficients f) (poly w)) := by
  induction w with
  | nil =>
    rw [show poly ([] : List (I × ℕ)) = 1 from rfl, map_one]
    exact hv
  | cons a w ih =>
    rw [poly_cons, map_mul, aeval_X]
    exact S.represents_creation U (hs a.1) ih a.2

omit [DecidableEq I] in
include hv hs in
/-- Independence for any indexing of distinct multisets of letters. -/
theorem independent {τ : Type*} (w : τ → List (I × ℕ))
    (hi : Function.Injective fun t => (w t : Multiset (I × ℕ)))
    (hf : AlgebraicIndependent ℂ (coefficients f)) :
    LinearIndependent ℂ (fun t => state U u (w t)) := by
  classical
  apply S.independent (fun t => symbol U u S d f hv hs (w t))
  exact (poly_independent w hi).map' (aeval (coefficients f)).toLinearMap
    (LinearMap.ker_eq_bot.mpr hf)

/-- Complex conformal weight of the creation word. -/
def weight (h : I → ℂ) (w : List (I × ℕ)) : ℂ :=
  (w.map fun a => h a.1 + (a.2 : ℂ)).sum

omit [DecidableEq I] in
theorem state_mem_grading (h : I → ℂ) (hu : ∀ i, u i ∈ U.grading (h i))
    (w : List (I × ℕ)) : state U u w ∈ U.grading (weight h w) := by
  induction w with
  | nil => exact U.vacuum_mem
  | cons a w ih =>
    rw [state]
    have e := U.grading_mode _ (hu a.1) _ ih (-(a.2 : ℤ) - 1)
    rw [show h a.1 + weight h w - ((-(a.2 : ℤ) - 1 : ℤ) : ℂ) - 1 =
      weight h (a :: w) by simp [weight]; ring] at e
    exact e

end
end VOA.CreationWord
