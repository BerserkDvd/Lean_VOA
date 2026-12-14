/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2CasimirKernel
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Traces of coroot squares in finite dimension

Only the finite string of weights for one sl₂ action is needed. The
zero-trace implication also handles operators with nilpotent parts.
See Notes/SimpleBRST.md for its use in computing trace ratios.

The string argument uses VOA.Examples.Sl2CasimirKernel by Astra 6.3,
Fable 5.2 and Davide Gaiotto.
-/

namespace VOA.RootTrace
open Module
noncomputable section
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

theorem sum_nat (s : Multiset ℂ) (h : ∀ z ∈ s, ∃ n : ℕ, z = n) :
    (∃ n : ℕ, s.sum = n) ∧ (s.sum = 0 → ∀ z ∈ s, z = 0) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨⟨0, by simp⟩, by simp⟩
  | @cons a s ih =>
    obtain ⟨n,rfl⟩ := h a (Multiset.mem_cons_self _ _)
    obtain ⟨⟨m,hm⟩,hz⟩ := ih (fun z h' => h z (Multiset.mem_cons_of_mem h'))
    rw [Multiset.sum_cons, hm, ← Nat.cast_add]
    refine ⟨⟨_,rfl⟩,fun e => ?_⟩
    have hnm : n + m = 0 := Nat.cast_eq_zero.mp e
    have hn : n = 0 := by omega
    have hm' : m = 0 := by omega
    exact fun z h' => (Multiset.mem_cons.mp h').elim
      (fun eq => by rw [eq, hn, Nat.cast_zero]) (hz (by rw [hm, hm', Nat.cast_zero]) z)

theorem trace_nat (H : End ℂ M) (h : ∀ z, H.HasEigenvalue z → ∃ n : ℕ, z = n) :
    (∃ n : ℕ, LinearMap.trace ℂ M H = n) ∧
    (LinearMap.trace ℂ M H = 0 → ∀ z, H.HasEigenvalue z → z = 0) := by
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have mem (z : ℂ) : z ∈ H.charpoly.roots ↔ H.HasEigenvalue z := by
    rw [Polynomial.mem_roots (LinearMap.charpoly_monic H).ne_zero,
      End.hasEigenvalue_iff_isRoot_charpoly]
  have t := sum_nat _ (fun z hz => h z ((mem z).mp hz))
  exact ⟨t.1,fun e z hz => t.2 e z ((mem z).mpr hz)⟩

variable (E F H : End ℂ M)
    (ef : ∀ x, E (F x) - F (E x) = H x)
    (hf : ∀ x, H (F x) - F (H x) = (-2 : ℂ) • F x)
    (he : ∀ x, H (E x) - E (H x) = (2 : ℂ) • E x)

include ef hf in
private theorem bottom {x : M} (hx : x ≠ 0) (hfe : F (E x) = 0) :
    ∃ s : ℕ, (F ^ s) x ≠ 0 ∧ H ((F ^ s) x) = -(s : ℂ) • (F ^ s) x ∧
      (F ^ (s+1)) x = 0 := by
  obtain ⟨r,hr⟩ := ZeroEigenspace.nilpotent_of_commutator H F (neg_ne_zero.mpr
    (two_ne_zero : (2 : ℂ) ≠ 0)) (LinearMap.ext hf)
  obtain ⟨s,hy,hs⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun i => (F ^ i) x = 0) (by simpa using hx) ⟨r, by rw [hr]; rfl⟩
  have t := Sl2Casimir.raising_lowering E F H ef hf x s
  rw [hs, map_zero, pow_succ, End.mul_apply, hfe, map_zero, zero_add] at t
  have hn : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  refine ⟨s,hy,?_,hs⟩
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp t.symm).resolve_left hn)

include ef hf he in
theorem weight (z : ℂ) (hz : H.HasEigenvalue z) : ∃ n : ℤ, z = n := by
  obtain ⟨x,hx,hne⟩ := hz.exists_hasEigenvector
  have hh := End.mem_eigenspace_iff.mp hx
  obtain ⟨r,hr⟩ := ZeroEigenspace.nilpotent_of_commutator H E
    (two_ne_zero : (2 : ℂ) ≠ 0) (LinearMap.ext he)
  obtain ⟨u,hu,hu'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun i => (E ^ i) x = 0) (by simpa using hne) ⟨r, by rw [hr]; rfl⟩
  rw [pow_succ', End.mul_apply] at hu'
  obtain ⟨s,hy,hs,_⟩ := bottom E F H ef hf hu (by rw [hu', map_zero])
  have up (i : ℕ) : H ((E ^ i) x) = (z + 2*i) • (E ^ i) x := by
    induction i with
    | zero => simpa using hh
    | succ i ih =>
      rw [pow_succ', End.mul_apply, sub_eq_iff_eq_add.mp (he _), ih, map_smul,
        ← add_smul, Nat.cast_succ]
      ring_nf
  have down (i : ℕ) : H ((F ^ i) ((E ^ u) x)) =
      (z + 2*u - 2*i) • (F ^ i) ((E ^ u) x) := by
    induction i with
    | zero => simpa using up u
    | succ i ih =>
      rw [pow_succ', End.mul_apply, sub_eq_iff_eq_add.mp (hf _), ih, map_smul,
        ← add_smul, Nat.cast_succ]
      ring_nf
  have e := smul_left_injective ℂ hy ((down s).symm.trans hs)
  refine ⟨(s : ℤ) - 2*u, ?_⟩
  push_cast
  linear_combination e

include ef hf he in
theorem square :
    (∃ n : ℕ, LinearMap.trace ℂ M (H ^ 2) = n) ∧
    (LinearMap.trace ℂ M (H ^ 2) = 0 → E = 0 ∧ F = 0 ∧ H = 0) := by
  have spec (z : ℂ) (hz : (H ^ 2).HasEigenvalue z) : ∃ n : ℕ, z = n := by
    obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    obtain ⟨x,hx,hn⟩ := hz.exists_hasEigenvector
    have h : H.HasEigenvalue a ∨ H.HasEigenvalue (-a) := by
      by_cases e : H x = a • x
      · exact .inl (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr e, hn⟩)
      refine .inr (End.hasEigenvalue_of_hasEigenvector
        (x := H x - a • x) ⟨End.mem_eigenspace_iff.mpr ?_, sub_ne_zero.mpr e⟩)
      have he' := End.mem_eigenspace_iff.mp hx
      rw [sq, End.mul_apply] at he'
      rw [map_sub, map_smul, he', sq, mul_smul, neg_smul, smul_sub, neg_sub]
    obtain ⟨b,hb⟩ : ∃ b : ℤ, a = b := by
      rcases h with h | h
      · exact weight E F H ef hf he _ h
      obtain ⟨b,hb⟩ := weight E F H ef hf he _ h
      exact ⟨-b, by rw [Int.cast_neg, ← hb, neg_neg]⟩
    refine ⟨(b ^ 2).toNat, ?_⟩
    rw [hb, ← Int.cast_natCast, Int.toNat_of_nonneg (sq_nonneg b), Int.cast_pow]
  obtain ⟨t,h⟩ := trace_nat (H ^ 2) spec
  refine ⟨t,fun hz => ?_⟩
  obtain ⟨r,hr⟩ := ZeroEigenspace.nilpotent_of_commutator H E
    (two_ne_zero : (2 : ℂ) ≠ 0) (LinearMap.ext he)
  have kill (x : M) : E x = 0 ∧ F x = 0 ∧ H x = 0 := by
    have hx : (E ^ r) x = 0 := by rw [hr]; rfl
    clear hr
    induction r generalizing x with
    | zero => simp at hx; simp [hx]
    | succ r ih =>
      rw [pow_succ, End.mul_apply] at hx
      obtain ⟨_,hf',he'⟩ := ih (E x) hx
      by_cases hne : x = 0
      · simp [hne]
      obtain ⟨s,hn,hs,hs'⟩ := bottom E F H ef hf hne hf'
      have ev : H.HasEigenvalue (-(s : ℂ)) :=
        End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hs, hn⟩
      have zero : s = 0 := by simpa using h hz _ (ev.pow 2)
      subst s
      have hfx : F x = 0 := by simpa using hs'
      have hhx : H x = 0 := by simpa using hs
      have hex := he x
      rw [he', hhx, map_zero, sub_zero] at hex
      exact ⟨(smul_eq_zero.mp hex.symm).resolve_left two_ne_zero, hfx, hhx⟩
  exact ⟨LinearMap.ext fun x => (kill x).1, LinearMap.ext fun x => (kill x).2.1,
    LinearMap.ext fun x => (kill x).2.2⟩

end
end VOA.RootTrace
