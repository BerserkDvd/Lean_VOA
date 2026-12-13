/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.DiagonalProjection
import VOA.Core.VacuumMoments
import VOA.Examples.AffineTensorConformal

/-!
# Projecting a homogeneous tensor to a single bidegree

The first degree zero component is exactly the vacuum tensor the contraction
against the vacuum bra. We also record the shift rule for homogeneous maps.
-/

namespace VOA.DiagonalProjection

open Module Sl2CosetConcrete AffineGeneral.VacuumCurrents
open scoped TensorProduct
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)

theorem eq_zero_of_project {z : M ⊗[ℂ] N} (hz : ∀ f : M →ₗ[ℂ] ℂ, project f z = 0) :
    z = 0 := by
  let b := Free.chooseBasis ℂ M
  let c := Free.chooseBasis ℂ N
  apply (b.tensorProduct c).repr.injective
  rw [map_zero]
  ext ⟨i, j⟩
  have hc : (b.tensorProduct c).repr z (i, j) = c.coord j (project (b.coord i) z) := by
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul v u => simp [Basis.coord_apply, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [hc, hz, map_zero]
  rfl

theorem project_lTensor (f : M →ₗ[ℂ] ℂ) (g : End ℂ N) (z : M ⊗[ℂ] N) :
    project f (g.lTensor M z) = g (project f z) := by
  induction z with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem project_mem {P : Submodule ℂ M} {Q : Submodule ℂ N}
    (f : M →ₗ[ℂ] ℂ) {z : M ⊗[ℂ] N} (hz : z ∈ TensorVA.tenSub P Q) : project f z ∈ Q := by
  refine TensorVA.tenSub_induction (motive := fun t => project f t ∈ Q) ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Q.add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact Q.smul_mem c hx
  · intro x _ y hy
    rw [project_tmul]
    exact Q.smul_mem _ hy

local notation "G" => V.toPreVertexAlgebra.toSuper.grading
local notation "H" => W.toPreVertexAlgebra.toSuper.grading
local instance gradingDecomposition : DirectSum.Decomposition G :=
  V.toPreVertexAlgebra.toSuper.isInternal.chooseDecomposition G

/-- Projection onto first weight d. -/
def slice (d : ℂ) : End ℂ (M ⊗[ℂ] N) := (homogProj G d).rTensor N

theorem slice_mem {n : ℂ} (d : ℂ) {z : M ⊗[ℂ] N} (hz : z ∈ (ambient V W).grading n) :
    slice V d z ∈ TensorVA.tenSub (G d) (H (n - d)) := by
  let S := TensorVA.tenSub (G d) (H (n - d))
  refine TensorVA.tenGrading_induction _ _ (motive := fun t => slice V d t ∈ S)
    ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy
    rw [map_add]
    exact S.add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact S.smul_mem c hx
  · intro a x hx y hy
    rw [slice, LinearMap.rTensor_tmul]
    by_cases e : a = d
    · subst a
      rw [homogProj_of_mem G hx]
      exact TensorVA.tmul_mem_tenSub hx hy
    · rw [homogProj_of_mem_ne G e hx]
      simp

theorem slice_lTensor (d : ℂ) (g : End ℂ N) (z : M ⊗[ℂ] N) :
    slice V d (g.lTensor M z) = g.lTensor M (slice V d z) := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem slice_shift (f : End ℂ M) (r : ℂ) (hf : ∀ a x, x ∈ G a → f x ∈ G (a - r))
    (d : ℂ) (z : M ⊗[ℂ] N) :
    f.rTensor N (slice V d z) = slice V (d - r) (f.rTensor N z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [slice, LinearMap.rTensor_tmul]
    congr 1
    obtain ⟨s, hs, hs0⟩ := exists_sum_homogProj G x
    have e : f x = ∑ i ∈ s, f (homogProj G i x) := by rw [← map_sum, hs]
    rw [e, map_sum, Finset.sum_eq_single d]
    · exact (homogProj_of_mem G (hf _ _ (homogProj_mem G d x))).symm
    · exact fun i _ hi => homogProj_of_mem_ne G (sub_left_injective.ne hi)
        (hf i _ (homogProj_mem G i x))
    · intro hi
      rw [hs0 d hi, map_zero, map_zero]

theorem slice_vacuum (hv : V.vacuum ≠ 0) (z : M ⊗[ℂ] N) :
    slice V 0 z = V.vacuum ⊗ₜ[ℂ] project (VacuumMoments.bra V hv) z := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
  | tmul x y =>
    rw [slice, LinearMap.rTensor_tmul, project_tmul, TensorProduct.tmul_smul]
    congr 1
    obtain ⟨s, hs, _⟩ := exists_sum_homogProj G x
    rw [← hs, map_sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := homogProj_mem G i x
    by_cases e : ∃ j : ℕ, (j : ℂ) = i
    · obtain ⟨j, rfl⟩ := e
      have hj : homogProj G (j : ℂ) x ∈ V.grading j := by
        have e0 : G (j : ℂ) = V.grading j := by
          change V.toPreVertexAlgebra.gradingC (j : ℂ) = _
          rw [← Int.cast_natCast (R := ℂ), V.toPreVertexAlgebra.gradingC_intCast]
        exact e0 ▸ hi
      by_cases h : j = 0
      · subst j
        rw [Nat.cast_zero] at hi ⊢
        rw [homogProj_of_mem G hi]
        rw [Nat.cast_zero, Nat.cast_zero] at hj
        exact (RigidBridge.vacCoeff_eq_iff hv ⟨_, hj⟩
          (VacuumMoments.bra V hv (homogProj G 0 x))).mp (by
          change _ = RigidBridge.vacCoeff V hv ⟨_, piHom_mem V 0 (homogProj G 0 x)⟩
          congr 1
          exact Subtype.ext (piHom_of_mem V hj).symm)
      · rw [homogProj_of_mem_ne G (by exact_mod_cast h) hi,
          VacuumMoments.bra_vanish V hv (by exact_mod_cast h) hj, zero_smul]
    · rw [voaNatSupported V i e, Submodule.mem_bot] at hi
      rw [hi, map_zero, map_zero, zero_smul]

theorem slice_negative {a b : ℕ} (h : a < b) (z : M ⊗[ℂ] N) :
    slice V ((a : ℂ) - b) z = 0 := by
  have hn : ¬ ∃ i : ℕ, (i : ℂ) = a - (b : ℂ) := by
    rintro ⟨i, hi⟩
    have e : i + b = a := by exact_mod_cast (eq_sub_iff_add_eq.mp hi)
    omega
  induction z with
  | add x y hx hy => rw [map_add, hx, hy, zero_add]
  | tmul x y =>
    have hx := homogProj_mem G ((a : ℂ) - b) x
    rw [voaNatSupported V _ hn, Submodule.mem_bot] at hx
    rw [slice, LinearMap.rTensor_tmul, hx, TensorProduct.zero_tmul]

theorem sum_slice (n : ℕ) {z : M ⊗[ℂ] N} (hz : z ∈ (ambient V W).grading n) :
    ∑ i ∈ Finset.range (n + 1), slice V (i : ℂ) z = z := by
  refine TensorVA.tenGrading_induction _ _
    (motive := fun t => ∑ i ∈ Finset.range (n + 1), slice V (i : ℂ) t = t)
    ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy
    simp only [map_add, Finset.sum_add_distrib, hx, hy]
  · intro c x hx
    simp only [map_smul, ← Finset.smul_sum, hx]
  · intro d x hx y hy
    by_cases h : ∃ i : ℕ, (i : ℂ) = d
    · obtain ⟨i, rfl⟩ := h
      by_cases h' : ∃ j : ℕ, (j : ℂ) = n - (i : ℂ)
      · obtain ⟨j, hj⟩ := h'
        have e : j + i = n := by exact_mod_cast (eq_sub_iff_add_eq.mp hj)
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
        · rw [slice, LinearMap.rTensor_tmul, homogProj_of_mem G hx]
        · intro a _ ha
          rw [slice, LinearMap.rTensor_tmul, homogProj_of_mem_ne G
            (by exact_mod_cast Ne.symm ha) hx, TensorProduct.zero_tmul]
      · rw [voaNatSupported W _ h', Submodule.mem_bot] at hy
        simp [hy]
    · rw [voaNatSupported V _ h, Submodule.mem_bot] at hx
      simp [hx]

end
end VOA.DiagonalProjection
