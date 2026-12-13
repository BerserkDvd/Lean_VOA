/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3RootWeights

/-!
# Detecting the invariant part by the sl₃ Casimir

On a weight aα₁+bα₂ use the normal-ordered Casimir with the scalar
a²+b²-ab+a+b. Its kernel vanishes on nonzero weights in the positive
cone. At zero weight the kernel consists of invariant vectors.
-/

namespace VOA.AffineSl3.Weyl

open LieModule
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule Sl3 M] [LieModule ℂ Sl3 M]

/-- Half the trace-normalized Casimir on the indicated weight. -/
def cas (a b : ℕ) (v : M) : M :=
  ⁅f1, ⁅e1, v⁆⁆ + ⁅f2, ⁅e2, v⁆⁆ + ⁅f12, ⁅e12, v⁆⁆ +
    ((a : ℂ) ^ 2 + (b : ℂ) ^ 2 - a * b + a + b) • v

theorem raise1 {a b : ℕ} {v : M} (h : v ∈ wt M a b) :
    cas (a + 1) b ⁅e1, v⁆ = ⁅e1, cas a b v⁆ := by
  simp only [cas, lie_add, lie_smul, Nat.cast_add, Nat.cast_one]
  rw [leibniz_lie e1 f1, leibniz_lie e1 f2, leibniz_lie e1 f12,
    e1_f1, e1_f2, e1_f12, (e1_wt h).1, leibniz_lie e1 e2, e1_e2,
    leibniz_lie e1 e12, e1_e12]
  simp only [neg_lie, lie_add, zero_lie, zero_add, Nat.cast_succ]
  module

theorem raise2 {a b : ℕ} {v : M} (h : v ∈ wt M a b) :
    cas a (b + 1) ⁅e2, v⁆ = ⁅e2, cas a b v⁆ := by
  simp only [cas, lie_add, lie_smul, Nat.cast_add, Nat.cast_one]
  rw [leibniz_lie e2 f1, leibniz_lie e2 f2, leibniz_lie e2 f12,
    e2_f1, e2_f2, e2_f12, (e2_wt h).2, leibniz_lie e2 e1,
    show ⁅e2, e1⁆ = -e12 by rw [← lie_skew, e1_e2],
    leibniz_lie e2 e12, e2_e12]
  simp only [neg_lie, lie_add, lie_neg, zero_lie, zero_add, Nat.cast_succ]
  module

private theorem scalar_ne {a b : ℕ} (h : 0 < a + b) :
    (a : ℂ) ^ 2 + (b : ℂ) ^ 2 - a * b + a + b ≠ 0 := by
  have ht : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast h
  have he : (0 : ℤ) < (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - a * b + a + b := by
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast he.ne'

variable [FiniteDimensional ℂ M]

theorem cas_kernel_pos {a b : ℕ} {v : M} (h : v ∈ wt M a b)
    (hp : 0 < a + b) (hz : cas a b v = 0) : v = 0 := by
  let T := toEnd ℂ Sl3 M (h1 + h2)
  obtain ⟨L, hL⟩ := (T.finite_hasEigenvalue.preimage
    (f := fun k : ℕ => (k : ℂ)) Nat.cast_injective.injOn).bddAbove
  suffices ∀ t : ℕ, L < a + b + t → v = 0 from this (L + 1) (by omega)
  intro t
  induction t generalizing a b v with
  | zero =>
    intro ht
    by_contra hn
    have he : T.HasEigenvalue ((a + b : ℕ) : ℂ) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
      change ⁅h1 + h2, v⁆ = _
      rw [add_lie, h.1, h.2, Nat.cast_add]
      module
    exact (show L < a + b by omega).not_ge (hL (show T.HasEigenvalue _ from he))
  | succ t ih =>
    intro ht
    have he : ⁅e1, v⁆ = 0 := ih (e1_wt h) (by omega)
      (by rw [raise1 h, hz, lie_zero]) (by omega)
    have hf : ⁅e2, v⁆ = 0 := ih (e2_wt h) (by omega)
      (by rw [raise2 h, hz, lie_zero]) (by omega)
    have hg : ⁅e12, v⁆ = 0 := by rw [← e1_e2, lie_lie, he, hf, lie_zero, lie_zero, sub_self]
    simp only [cas, he, hf, hg, lie_zero, zero_add] at hz
    exact (smul_eq_zero.mp hz).resolve_left (scalar_ne hp)

private theorem lower_kills {h e f : Sl3} (t : IsSl2Triple h e f) {v : M}
    (hv : ⁅h, v⁆ = 0) (he : ⁅e, v⁆ = 0) : ⁅f, v⁆ = 0 := by
  by_contra hn
  have h' : t.HasPrimitiveVectorWith ⁅f, v⁆ (-2 : ℂ) := by
    refine ⟨hn, ?_, ?_⟩
    · rw [leibniz_lie, t.lie_lie_smul_f ℂ, neg_lie, smul_lie, hv, lie_zero, add_zero, neg_smul]
    · rw [leibniz_lie, t.lie_e_f, hv, he, lie_zero, add_zero]
  obtain ⟨n, e⟩ := h'.exists_nat
  have : (-2 : ℤ) = n := by exact_mod_cast e
  omega

private theorem triple1 : IsSl2Triple h1 e1 f1 := by
  refine ⟨?_, e1_f1, ?_, ?_⟩
  · intro h
    have e := cartan_pairings.1
    rw [h, map_zero] at e
    exact two_ne_zero e.symm
  · simpa [generator, weight1, two_smul] using h1_generator 0
  · simpa [generator, weight1, two_smul] using h1_generator 3

private theorem triple2 : IsSl2Triple h2 e2 f2 := by
  refine ⟨?_, e2_f2, ?_, ?_⟩
  · intro h
    have e := cartan_pairings.2.2
    rw [h, map_zero] at e
    exact two_ne_zero e.symm
  · simpa [generator, weight2, two_smul] using h2_generator 1
  · simpa [generator, weight2, two_smul] using h2_generator 4

theorem cas_kernel_zero {v : M} (h : v ∈ wt M 0 0) (hz : cas 0 0 v = 0) :
    ∀ a : Sl3, ⁅a, v⁆ = 0 := by
  have h₁ : ⁅h1, v⁆ = 0 := by simpa using h.1
  have h₂ : ⁅h2, v⁆ = 0 := by simpa using h.2
  have he := cas_kernel_pos (e1_wt h) (by decide) (by rw [raise1 h, hz, lie_zero])
  have hf := cas_kernel_pos (e2_wt h) (by decide) (by rw [raise2 h, hz, lie_zero])
  have hx := lower_kills triple1 h₁ he
  have hy := lower_kills triple2 h₂ hf
  have hg : ⁅e12, v⁆ = 0 := by rw [← e1_e2, lie_lie, he, hf, lie_zero, lie_zero, sub_self]
  have hw : ⁅f12, v⁆ = 0 := by rw [← f2_f1, lie_lie, hx, hy, lie_zero, lie_zero, sub_self]
  intro a
  rw [← reconstruct a, sum_lie]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_lie]
  fin_cases i <;> simp [generator, h₁, h₂, he, hf, hx, hy, hg, hw]

end
end VOA.AffineSl3.Weyl
