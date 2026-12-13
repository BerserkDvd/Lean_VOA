/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.CurrentProjection

/-!
# Vacuum projection preserves stable tensor subspaces

On any one tensor, projection to the vacuum of the first factor is a
polynomial in the first grading operator. No finiteness or grading
hypothesis on the other factor is necessary.
-/

namespace VOA.DiagonalProjection

open VacuumMoments
open scoped TensorProduct

noncomputable section
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M)

private def truncateWeights : ℕ → Module.End ℂ M
  | 0 => LinearMap.id
  | n + 1 => (truncateWeights n).comp
    (LinearMap.id + (-((n : ℂ) + 1)⁻¹) • V.L 0)

private theorem truncate_vacuum (n : ℕ) : truncateWeights V n V.vacuum = V.vacuum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [truncateWeights, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      V.L_zero_grading _ V.vacuum_mem, Int.cast_zero, zero_smul, smul_zero,
      add_zero, LinearMap.id_apply, ih]

private theorem truncate_positive {x : M} {i : ℤ} (hx : x ∈ V.grading i) (hi : 0 < i)
    (n : ℕ) (hn : i ≤ n) : truncateWeights V n x = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [truncateWeights, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, V.L_zero_grading _ hx, smul_smul]
    by_cases h : i ≤ n
    · rw [map_add, map_smul, ih h, smul_zero, add_zero]
    · have e : (i : ℂ) = (n : ℂ) + 1 := by exact_mod_cast (by omega : i = (n : ℤ) + 1)
      have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [e, neg_mul, inv_mul_cancel₀ hn', neg_one_smul, add_neg_cancel, map_zero]

private theorem truncate_eventually (hv : V.vacuum ≠ 0) (x : M) :
    ∃ b : ℕ, ∀ n ≥ b, truncateWeights V n x = bra V hv x • V.vacuum := by
  refine Submodule.iSup_induction V.grading (motive := fun y => ∃ b : ℕ, ∀ n ≥ b,
    truncateWeights V n y = bra V hv y • V.vacuum)
    (show x ∈ ⨆ i, V.grading i by rw [V.isInternal.submodule_iSup_eq_top]; trivial) ?_ ?_ ?_
  · intro i y hy
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [V.positivity _ hi, Submodule.mem_bot] at hy
      exact ⟨0, fun _ _ => by simp [hy]⟩
    · rw [V.vacuum_grade, Submodule.mem_span_singleton] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨0, fun n _ => by simp [truncate_vacuum]⟩
    · exact ⟨i.toNat, fun n hn => by
        rw [truncate_positive V hy hi n (by omega), bra_vanish V hv hi.ne' hy, zero_smul]⟩
  · exact ⟨0, fun _ _ => by simp⟩
  · rintro y z ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, fun n hn => by
      rw [map_add, hi n (by omega), hj n (by omega), map_add, add_smul]⟩

/-- Project to the first vacuum and reinsert it, staying inside the subspace. -/
theorem vacuum_tmul_project_mem (hv : V.vacuum ≠ 0) (S : Submodule ℂ (M ⊗[ℂ] N))
    (h : ∀ x ∈ S, (V.L 0).rTensor N x ∈ S) {x : M ⊗[ℂ] N} (hx : x ∈ S) :
    V.vacuum ⊗ₜ[ℂ] project (bra V hv) x ∈ S := by
  have stable (n : ℕ) (u : M ⊗[ℂ] N) (hu : u ∈ S) : (truncateWeights V n).rTensor N u ∈ S := by
    induction n generalizing u with
    | zero => rwa [truncateWeights, LinearMap.rTensor_id_apply]
    | succ n ih =>
      rw [truncateWeights, LinearMap.rTensor_comp_apply, LinearMap.rTensor_add,
        LinearMap.rTensor_smul, LinearMap.add_apply, LinearMap.rTensor_id_apply,
        LinearMap.smul_apply]
      exact ih _ (S.add_mem hu (S.smul_mem _ (h u hu)))
  have he (v : M ⊗[ℂ] N) : ∃ b : ℕ, ∀ n ≥ b, (truncateWeights V n).rTensor N v =
      V.vacuum ⊗ₜ[ℂ] project (bra V hv) v := by
    induction v with
    | tmul y z =>
      obtain ⟨i, hi⟩ := truncate_eventually V hv y
      exact ⟨i, fun n hn => by
        rw [LinearMap.rTensor_tmul, hi n hn, project_tmul, TensorProduct.smul_tmul]⟩
    | add u v hu hv' =>
      obtain ⟨i, hi⟩ := hu
      obtain ⟨j, hj⟩ := hv'
      exact ⟨max i j, fun n hn => by
        rw [map_add, hi n (by omega), hj n (by omega), map_add, TensorProduct.tmul_add]⟩
  obtain ⟨i, hi⟩ := he x
  rw [← hi i le_rfl]
  exact stable _ _ hx

end
end VOA.DiagonalProjection
