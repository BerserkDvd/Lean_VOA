/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DiagonalSugawara
import VOA.Examples.HorizontalProjection
import VOA.Core.GradedQuotientDimension

/-!
# Descent of vacuum currents along conformal surjections
-/

namespace VOA.AffineGeneral.VacuumCurrents
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {b : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  {k : ℂ}

/-- The images of the current states give the same current algebra in the
target. Surjectivity suffices to check the commutators on lifted vectors. -/
theorem descend (T : LieData b ι) (V : VertexOperatorAlgebra M) (Z : VertexOperatorAlgebra P)
    (A : VacuumCurrents b k V.vacuum) (hr : Realized V.toPreVertexAlgebra.toSuper A)
    (hw : WeightOne V A) (hs : V.conformalVector = sugawara T A)
    (f : M →ₗ[ℂ] P) (hf : IsVOAHom V Z f) (ho : f V.conformalVector = Z.conformalVector)
    (hon : Function.Surjective f) :
    ∃ B : VacuumCurrents b k Z.vacuum, Realized Z.toPreVertexAlgebra.toSuper B ∧
      WeightOne Z B ∧ Z.conformalVector = sugawara T B ∧
      ∀ m a x, B.op m a (f x) = f (A.op m a x) := by
  let g := f.comp ((A.op (-1)).flip V.vacuum)
  have he (m a x) : modes Z g m a (f x) = f (A.op m a x) := by
    rw [← hr m a]
    exact (hf.map_smul _ m x).symm
  let B : VacuumCurrents b k Z.vacuum :=
    { op := modes Z g
      vacuum := fun m hm a => (Z.creation (g a)).2 m hm
      comm := by
        intro m n a c y
        obtain ⟨x,rfl⟩ := hon y
        rw [he, he, he, he, he, A.comm, map_add, map_add, map_smul] }
  have hb (a) : B.op (-1) a Z.vacuum = f (A.op (-1) a V.vacuum) := (Z.creation (g a)).1
  refine ⟨B,?_,?_,?_,he⟩
  · intro m a
    erw [hb]
    rfl
  · intro a
    have h : A.op (-1) a V.vacuum ∈ V.grading 1 := by
      rw [← V.toPreVertexAlgebra.gradingC_intCast,Int.cast_one]
      exact hw a
    have e := hf.map_grading_of_conformal ho h
    rw [← Z.toPreVertexAlgebra.gradingC_intCast,Int.cast_one] at e
    erw [hb]
    exact e
  · have he' (m a x) : B.op m a (f x) = f (A.op m a x) := he m a x
    rw [← ho,hs]
    simp only [sugawara,hb,he',map_smul,map_sum]

end
end VOA.AffineGeneral.VacuumCurrents
