/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graded subspaces

Let a family of subspaces span a space, and let an operator be a different scalar on each of these
pieces.  A subspace that is stable under the operator contains the components of its vectors
(`GradedCount.mem_of_sum_mem`), so that it is spanned by its intersections with the pieces
(`GradedCount.le_iSup_inf`).

## Main declarations

* `GradedCount.exists_sum`, **`GradedCount.mem_of_sum_mem`**, `GradedCount.le_iSup_inf`.
* `GradedCount.finrank_comap_subtype`, `GradedCount.iSup_comap_subtype`.
-/

namespace VOA.GradedCount

open Module (End)

variable {X Y ι : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- A vector of the span of a family of subspaces is a finite sum of vectors of these subspaces. -/
theorem exists_sum {G : ι → Submodule ℂ X} {x : X} (hx : x ∈ ⨆ i, G i) :
    ∃ (s : Finset ι) (g : ι → X), (∀ i, g i ∈ G i) ∧ ∑ i ∈ s, g i = x := by
  classical
  obtain ⟨f, hf, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp G x).mp hx
  exact ⟨f.support, f, hf, e⟩

/-- The components of a vector of a subspace stable under an operator that is a different scalar on
each piece lie in the subspace. -/
theorem mem_of_sum_mem {E : End ℂ X} {c : ι → ℂ} (hc : Function.Injective c) {S : Submodule ℂ X}
    (hS : ∀ x ∈ S, E x ∈ S) : ∀ (s : Finset ι) (g : ι → X), (∀ i ∈ s, E (g i) = c i • g i) →
      ∑ i ∈ s, g i ∈ S → ∀ i ∈ s, g i ∈ S := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ i hi
    exact absurd hi (Finset.notMem_empty i)
  | insert j s hj ih =>
    intro g hg hsum
    -- apply `E − c_j`
    have h1 : ∑ i ∈ s, (c i - c j) • g i ∈ S := by
      have h2 : ∑ i ∈ s, (c i - c j) • g i =
          E (∑ i ∈ insert j s, g i) - c j • ∑ i ∈ insert j s, g i := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj,
          hg j (Finset.mem_insert_self j s), sub_self, zero_add]
        exact Finset.sum_congr rfl fun i hi => by
          rw [hg i (Finset.mem_insert_of_mem hi), sub_smul]
      rw [h2]
      exact Submodule.sub_mem _ (hS _ hsum) (Submodule.smul_mem _ _ hsum)
    have h3 : ∀ i ∈ s, g i ∈ S := fun i hi => by
      have h4 := ih (fun i => (c i - c j) • g i) (fun i hi => by
        rw [map_smul, hg i (Finset.mem_insert_of_mem hi), smul_comm]) h1 i hi
      have h5 : c i - c j ≠ 0 := sub_ne_zero.mpr fun h => hj (hc h ▸ hi)
      exact (S.smul_mem_iff h5).mp h4
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert hj] at hsum
      exact (S.add_mem_iff_left (Submodule.sum_mem _ h3)).mp hsum
    · exact h3 i hi

/-- **A subspace stable under an operator that is a different scalar on each piece** is spanned by
its intersections with the pieces. -/
theorem le_iSup_inf {G : ι → Submodule ℂ X} (hG : ⨆ i, G i = ⊤) {E : End ℂ X} {c : ι → ℂ}
    (hc : Function.Injective c) (hE : ∀ i, ∀ x ∈ G i, E x = c i • x) {S : Submodule ℂ X}
    (hS : ∀ x ∈ S, E x ∈ S) : S ≤ ⨆ i, S ⊓ G i := by
  intro x hx
  obtain ⟨s, g, hg, rfl⟩ := exists_sum (G := G) (x := x) (hG ▸ Submodule.mem_top)
  have h := mem_of_sum_mem hc hS s g (fun i _ => hE i _ (hg i)) hx
  exact Submodule.sum_mem _ fun i hi => Submodule.mem_iSup_of_mem i ⟨h i hi, hg i⟩

/-- The dimension of the intersection of two subspaces, as a subspace of the first. -/
theorem finrank_comap_subtype (S T : Submodule ℂ X) :
    Module.finrank ℂ (T.comap S.subtype) = Module.finrank ℂ (S ⊓ T : Submodule ℂ X) := by
  rw [← Submodule.map_comap_subtype]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ S.injective_subtype _)

theorem iSup_comap_subtype {S : Submodule ℂ X} {G : ι → Submodule ℂ X} (h : S ≤ ⨆ i, S ⊓ G i) :
    ⨆ i, (G i).comap S.subtype = ⊤ := by
  refine Submodule.map_injective_of_injective S.injective_subtype ?_
  rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
  simp only [Submodule.map_comap_subtype]
  exact le_antisymm (iSup_le fun i => inf_le_left) h

end VOA.GradedCount
