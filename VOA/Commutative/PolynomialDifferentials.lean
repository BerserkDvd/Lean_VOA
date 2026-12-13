/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# A Jacobian criterion for arbitrary families of polynomials

The chain rule is formulated on sufficiently large finite sets. This
allows both the variables and the generators to be infinite families.
-/

namespace VOA.PolynomialDifferentials
noncomputable section
open MvPolynomial
variable {I J K : Type*} [Field K] [CharZero K]

/-- A polynomial killed by every partial derivative is constant. -/
theorem constant_of_partials {p : MvPolynomial I K} (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (m : I → ℕ) ≠ 0 from fun e => hm (DFunLike.ext' e))
  have le : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have e := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  rw [tsub_add_cancel_of_le le, h, AddMonoidAlgebra.coeff_zero, eq_comm] at e
  have hn (n : ℕ) : (n : K) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  rw [(mul_eq_zero.mp e).resolve_right (hn _), coeff_C_of_ne_zero hm]

omit [CharZero K] in
theorem degree_partial {p : MvPolynomial I K} {i : I} (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  rw [totalDegree_eq, totalDegree_eq]
  obtain ⟨m, hm, eq⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
    (fun s : I →₀ ℕ => s.toMultiset.card)
  rw [eq]
  have h : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have e := Finset.le_sup (f := fun s : I →₀ ℕ => s.toMultiset.card) h
  simpa [Finsupp.toMultiset_add, Finsupp.toMultiset_single] using e

omit [CharZero K] in
/-- A chain rule with a common finite summation set for all partials. -/
theorem chain (f : I → MvPolynomial J K) (p : MvPolynomial I K) :
    ∃ s : Finset I, ∀ t : Finset I, s ⊆ t → ∀ j,
      pderiv j (aeval f p) =
      ∑ i ∈ t, aeval f (pderiv i p) * pderiv j (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨∅, fun t _ j => ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a ∪ b, fun t ht j => ?_⟩
    rw [Finset.union_subset_iff] at ht
    simp only [map_add, ha t ht.1, hb t ht.2, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨insert k a, fun t ht j => ?_⟩
    rw [Finset.insert_subset_iff] at ht
    simp only [map_mul, aeval_X, pderiv_mul, map_add, ha t ht.2, pderiv_X,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp [Pi.single_apply, apply_ite, ite_mul, ht.1, mul_right_comm]

/-- No nontrivial finite polynomial combination of the gradients vanishes. -/
def IndependentGradients (f : I → MvPolynomial J K) : Prop :=
  ∀ (s : Finset I) (a : I → MvPolynomial J K),
    (∀ j, ∑ i ∈ s, a i * pderiv j (f i) = 0) → ∀ i ∈ s, a i = 0

theorem IndependentGradients.independent {f : I → MvPolynomial J K}
    (hf : IndependentGradients f) : AlgebraicIndependent K f := by
  classical
  rw [algebraicIndependent_iff]
  intro p
  induction p using WellFounded.induction (measure MvPolynomial.totalDegree).wf with
  | h p ih =>
    intro hp
    have hd (i : I) : pderiv i p = 0 := by
      by_contra ne
      obtain ⟨s,hs⟩ := chain f p
      have he (j : J) :
          ∑ k ∈ insert i s, aeval f (pderiv k p) * pderiv j (f k) = 0 := by
        rw [← hs _ (Finset.subset_insert i s), hp, map_zero]
      exact ne (ih _ (degree_partial ne) (hf _ _ he i (Finset.mem_insert_self ..)))
    have eq := constant_of_partials hd
    rw [eq, aeval_C] at hp
    rw [eq, (FaithfulSMul.algebraMap_injective K (MvPolynomial J K))
      (hp.trans (map_zero _).symm), map_zero]

omit [CharZero K] in
/-- Gradients indexed by jet order. It suffices to test the diagonal
blocks, each of which may be rectangular. -/
theorem triangular [Fintype I] (f : I × ℕ → MvPolynomial (J × ℕ) K)
    (lower : ∀ i j (m n : ℕ), m < n → pderiv (j, n) (f (i, m)) = 0)
    (block : ∀ (n : ℕ) (c : I → MvPolynomial (J × ℕ) K),
      (∀ j, ∑ i, c i * pderiv (j, n) (f (i, n)) = 0) → ∀ i, c i = 0) :
    IndependentGradients f := by
  classical
  intro s a ha p hp
  by_contra ne
  let t := s.filter fun x => a x ≠ 0
  obtain ⟨⟨k,n⟩, hk, hmax⟩ := Finset.exists_max_image t Prod.snd
    ⟨p, Finset.mem_filter.mpr ⟨hp,ne⟩⟩
  let c (i : I) := if (i, n) ∈ s then a (i, n) else 0
  have diag (j : J) : ∑ i, c i * pderiv (j, n) (f (i, n)) = 0 := by
    rw [← ha (j, n)]
    let g (q : I × ℕ) := a q * pderiv (j, n) (f q)
    calc
      _ = ∑ q ∈ s.filter (fun x => x.2 = n), g q := by
        simp only [c, ite_mul, zero_mul, ← Finset.sum_filter]
        exact Finset.sum_bij' (fun i _ => (i, n)) (fun q _ => q.1)
          (by simp) (by
            rintro ⟨i, m⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
            rintro h rfl
            exact h)
          (by simp) (by rintro ⟨i,m⟩; simp; tauto) (by intros; rfl)
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ s)
        rintro ⟨i,m⟩ hi hn
        have hmn : m ≠ n := fun e => hn (Finset.mem_filter.mpr ⟨hi,e⟩)
        by_cases h : a (i, m) = 0
        · simp [g, h]
        have le : m ≤ n := hmax (i, m) (Finset.mem_filter.mpr ⟨hi,h⟩)
        simp [g, lower i j m n (lt_of_le_of_ne le hmn)]
  obtain ⟨mem,hne⟩ := Finset.mem_filter.mp hk
  exact hne ((ite_eq_left mem).symm.trans (block n c diag k))

end
end VOA.PolynomialDifferentials
