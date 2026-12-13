/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.IndependentCreationWords
import VOA.Examples.DiagonalSugawara

/-!
# Graded creation words in current commutants
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2SemiInfinite Sl2CosetConcrete
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ}
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (U : SuperVertexAlgebra M) (A : VacuumCurrents κ k U.vacuum)

/-- Membership in the current commutant is preserved by every mode
of an even invariant. -/
theorem mode_mem (H : TranslationCovariant U) (hr : Realized U A)
    (he : ∀ a, a ∈ U.parity 0) {x y : M} (hx : x ∈ A.invariants)
    (hy : y ∈ A.invariants) (n : ℤ) : mode (U.Y x) n y ∈ A.invariants := by
  intro m hm a
  have h := H.mode_commutator_bound (he (A.op (-1) a U.vacuum)) (he x) 0
    (fun j _ => by rw [hr j a]; exact hx j (Int.natCast_nonneg j) a) m n
  simp only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty,
    sub_eq_zero, hr m a] at h
  have e := congrArg (fun f : End ℂ M => f y) h
  simpa only [Module.End.mul_apply, hy m hm a, map_zero] using e

theorem word_mem (H : TranslationCovariant U) (hr : Realized U A)
    (he : ∀ a, a ∈ U.parity 0) {I : Type*} (u : I → M)
    (hu : ∀ i, u i ∈ A.invariants) (w : List (I × ℕ)) :
    CreationWord.state U u w ∈ A.invariants := by
  induction w with
  | nil => exact fun m hm a => A.vacuum m hm a
  | cons i w ih => exact mode_mem U A H hr he (hu i.1) ih _

/-- Conversely to the grading axiom, every eigenvector of the grading
operator lies in the corresponding homogeneous component. -/
theorem grading_of_action (P : End ℂ M)
    (hp : ∀ i y, y ∈ U.grading i → P y = i • y)
    {x : M} {d : ℂ} (hx : P x = d • x) : x ∈ U.grading d := by
  classical
  let G := U.grading
  let : DirectSum.Decomposition G := U.isInternal.chooseDecomposition G
  obtain ⟨s, hs, hs'⟩ := exists_sum_homogProj G x
  have e (i : ℂ) : homogProj G i (P x) = P (homogProj G i x) := by
    have pe : P x = ∑ j ∈ s, P (homogProj G j x) := by rw [← map_sum, hs]
    have pm (j : ℂ) : P (homogProj G j x) ∈ G j := by
      rw [hp j _ (homogProj_mem G j x)]
      exact Submodule.smul_mem _ _ (homogProj_mem G j x)
    rw [pe, map_sum, Finset.sum_eq_single i]
    · exact homogProj_of_mem G (pm i)
    · exact fun j _ h => homogProj_of_mem_ne G h (pm j)
    · intro hi
      rw [hs' i hi, map_zero, map_zero]
  rw [← hs]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i = d
  · exact hi ▸ homogProj_mem G i x
  have h := e i
  rw [hx, map_smul, hp _ _ (homogProj_mem G i x)] at h
  have hz := (smul_eq_zero.mp (show (d - i) • homogProj G i x = 0 by
    rw [sub_smul, h, sub_self])).resolve_left (sub_ne_zero.mpr (Ne.symm hi))
  rw [hz]
  exact Submodule.zero_mem _

theorem ambient_grading (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
    {x : M ⊗[ℂ] N} {d : ℂ} (hx : ambientL V W 0 x = d • x) :
    x ∈ (ambient V W).grading d := by
  refine grading_of_action (ambient V W) (ambientL V W 0) ?_ hx
  intro i y hy
  have h := tensorConformal_L0 V W i y hy
  rw [tensorConformal_mode] at h
  exact h

/-- Graded piece in the ambient space. -/
def piece (d : ℂ) : Submodule ℂ M := U.grading d ⊓ A.invariants

instance piece_finite (d : ℂ) : FiniteDimensional ℂ (piece U A d) := by
  let := U.finrank d
  exact Submodule.finiteDimensional_of_le (show piece U A d ≤ U.grading d from inf_le_left)

end
end VOA.AffineGeneral.VacuumCurrents
