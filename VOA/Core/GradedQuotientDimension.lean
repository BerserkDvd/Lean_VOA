/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.MomentQuotient
import VOA.Modules.FiniteGenerationProof

/-!
# Dimensions of graded quotients

A surjective conformal homomorphism is surjective on each grade.
Its kernel gives the exact correction to every character coefficient.
-/

namespace VOA
open Module QuotVOA
noncomputable section

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {W : VertexOperatorAlgebra V} {T : VertexOperatorAlgebra U} {φ : V →ₗ[ℂ] U}

/-- The null space inside a specified grade. -/
def nullSpace (Z : VertexOperatorAlgebra V) (d : ℤ) : Submodule ℂ (Z.grading d) :=
  (maxGradedIdeal Z).comap (Z.grading d).subtype

theorem IsVOAHom.map_piHom (hφ : IsVOAHom W T φ)
    (hω : φ W.conformalVector = T.conformalVector) (d : ℤ) (x : V) :
    φ (piHom W d x) = piHom T d (φ x) := by
  classical
  have hsum : φ x = ∑ j ∈ (DirectSum.decompose W.grading x).support, φ (piHom W j x) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose W.grading x]
    exact map_sum φ _ _
  rw [hsum, map_sum, Finset.sum_eq_single d]
  · rw [piHom_of_mem T (hφ.map_grading_of_conformal hω (piHom_mem W d x))]
  · intro j _ hj
    rw [piHom_of_mem_ne T hj (hφ.map_grading_of_conformal hω (piHom_mem W j x))]
  · intro hn
    rw [DFinsupp.notMem_support_iff] at hn
    rw [show piHom W d x = 0 from by rw [piHom_apply, hn]; rfl, map_zero, map_zero]

theorem IsVOAHom.range_grade (hφ : IsVOAHom W T φ)
    (hω : φ W.conformalVector = T.conformalVector) (hs : Function.Surjective φ) (d : ℤ) :
    LinearMap.range (φ.comp (W.grading d).subtype) = T.grading d := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact hφ.map_grading_of_conformal hω x.property
  intro y hy
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨⟨piHom W d x,piHom_mem W d x⟩,(hφ.map_piHom hω d x).trans (piHom_of_mem T hy)⟩

theorem IsVOAHom.grade_dimension (hφ : IsVOAHom W T φ)
    (hω : φ W.conformalVector = T.conformalVector) (hs : Function.Surjective φ) (d : ℤ) :
    finrank ℂ (T.grading d) +
      finrank ℂ ((LinearMap.ker φ).comap (W.grading d).subtype) = finrank ℂ (W.grading d) := by
  let := W.finrank d
  have e := LinearMap.finrank_range_add_finrank_ker (φ.comp (W.grading d).subtype)
  rwa [hφ.range_grade hω hs d, LinearMap.ker_comp] at e

theorem IsVOAHom.simple_grade_dimension (hφ : IsVOAHom W T φ)
    (hω : φ W.conformalVector = T.conformalVector) (hs : Function.Surjective φ)
    (ht : T.IsSimple) (d : ℤ) :
    finrank ℂ (T.grading d) + finrank ℂ (nullSpace W d) = finrank ℂ (W.grading d) := by
  unfold nullSpace
  rw [← hφ.ker_eq_maxGradedIdeal hs ht]
  exact hφ.grade_dimension hω hs d

end
end VOA
