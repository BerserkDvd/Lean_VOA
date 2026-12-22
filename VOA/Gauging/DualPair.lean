/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace

/-!
# Contraction with the inverse of a bilinear form

Let `ω` be a nondegenerate form on a finite-dimensional space, and let `bⁱ` be the basis with
`ω(bⁱ, bⱼ) = δᵢⱼ`, which is `LinearMap.BilinForm.dualBasis`. Then the sum `∑ᵢ P(bⁱ, bᵢ)` does not
depend on the basis `bᵢ`. These are the index contractions that enter normally ordered bilinears of
free fields. No symmetry of `ω` is assumed.

## Main results

* `DualPair.contract_eq`: independence of the basis.
* `DualPair.contract_flip`, `DualPair.contract_skew`: exchange of the arguments, and transport of
  an endomorphism that is skew for `ω`.
* `DualPair.trace_eq`, `DualPair.trace_eq_zero`: traces, which vanish for skew endomorphisms.
-/

namespace VOA.AffineGeneral.Gauging.DualPair

open Module (End)

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ω : LinearMap.BilinForm ℂ E}
  (hω : ω.Nondegenerate) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (b : Module.Basis ι ℂ E) (b' : Module.Basis κ ℂ E) {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem expand_left (v : E) : ∑ i, ω (ω.dualBasis hω b i) v • b i = v := by
  conv_rhs => rw [← b.sum_repr v]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem expand_right (v : E) : ∑ i, ω v (b i) • ω.dualBasis hω b i = v := by
  conv_rhs => rw [← (ω.dualBasis hω b).sum_repr v]
  simp only [LinearMap.BilinForm.dualBasis_repr_apply]

/-- The contraction of a bilinear map with the inverse form. -/
def contract (P : E →ₗ[ℂ] E →ₗ[ℂ] V) : V := ∑ i, P (ω.dualBasis hω b i) (b i)

/-- It does not depend on the basis. -/
theorem contract_eq (P : E →ₗ[ℂ] E →ₗ[ℂ] V) : contract hω b P = contract hω b' P := by
  have h (i : ι) : P (ω.dualBasis hω b i) (b i) =
      ∑ j, P (ω (ω.dualBasis hω b' j) (b i) • ω.dualBasis hω b i) (b' j) := by
    conv_lhs => rw [← expand_left hω b' (b i)]
    simp only [map_sum, map_smul, LinearMap.smul_apply]
  rw [contract, contract, Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← expand_right hω b (ω.dualBasis hω b' j)]
  simp only [map_sum, LinearMap.sum_apply]

/-- Exchanging the two arguments of the contraction. -/
theorem contract_flip {s : ℂ} (h : ∀ u v, ω u v = s * ω v u) (P : E →ₗ[ℂ] E →ₗ[ℂ] V) :
    contract hω b P.flip = s • contract hω b P := by
  have e (i : ι) : P (b i) (ω.dualBasis hω b i) =
      ∑ j, s • P (ω.dualBasis hω b j) (ω (b j) (b i) • ω.dualBasis hω b i) := by
    conv_lhs => rw [← expand_right hω b (b i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h (b i), mul_smul]
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [Finset.sum_comm, contract, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum, ← map_sum, expand_right]

/-- A skew endomorphism moves across the contraction with a sign. -/
theorem contract_skew {A : End ℂ E} (hA : ∀ u v, ω (A u) v = -ω u (A v))
    (P : E →ₗ[ℂ] E →ₗ[ℂ] V) :
    ∑ i, P (A (ω.dualBasis hω b i)) (b i) = -∑ i, P (ω.dualBasis hω b i) (A (b i)) := by
  have h (i : ι) : P (A (ω.dualBasis hω b i)) (b i) =
      -∑ j, P (ω.dualBasis hω b j) (ω (ω.dualBasis hω b i) (A (b j)) • b i) := by
    conv_lhs => rw [← expand_right hω b (A (ω.dualBasis hω b i))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    simp only [hA, neg_smul, Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sum, expand_left]

/-- The trace as a contraction with the form. -/
theorem trace_eq (A : End ℂ E) :
    LinearMap.trace ℂ E A = ∑ i, ω (ω.dualBasis hω b i) (A (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  conv_rhs => rw [← b.sum_repr (A (b i))]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include hω in
/-- A skew endomorphism has trace zero. -/
theorem trace_eq_zero [FiniteDimensional ℂ E] {A : End ℂ E}
    (hA : ∀ u v, ω (A u) v = -ω u (A v)) : LinearMap.trace ℂ E A = 0 := by
  let b := Module.finBasis ℂ E
  have h : LinearMap.trace ℂ E A = ∑ i, ω (A (ω.dualBasis hω b i)) (b i) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (ω.dualBasis hω b), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.BilinForm.dualBasis_repr_apply]
  simp only [hA, Finset.sum_neg_distrib, ← trace_eq hω b] at h
  exact self_eq_neg.mp h

end
end VOA.AffineGeneral.Gauging.DualPair
