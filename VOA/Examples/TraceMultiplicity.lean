/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.GradedQuotientDimension
import VOA.Examples.MatrixNullLine
import VOA.Examples.TraceFirstNull

/-!
# Multiplicity of the first null in diagonal type A cosets

The one-dimensional bound at the initial bidegree and the strict
drop in the simple quotient determine the first character correction.
Every root construction spans the same null line.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection QuotVOA Module
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "N" => (Fintype.card I : ℂ)

namespace TraceFactor
variable {k : TraceLevel n} {κ : ℕ}

section
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (C : TraceFactor n k V) (E : TraceFactor n k U)

theorem null_bound (hg : NegativeGenerated C.A) (ht : C.NullTests) (hk : k.val = κ) :
    finrank ℂ (nullSpace C.algebra (↑((κ + 1) * (κ + 2) : ℕ))) ≤ 1 := by
  let d := (κ + 1) * (κ + 2)
  have he (x : C.algebra.grading d) (hx : x ∈ nullSpace C.algebra d) :
      project (VacuumMoments.bra C.Z C.nonzero) (C.toPiece d x).val = 0 :=
    show C.projection x.val = 0 from LinearMap.mem_ker.mp (ht.1.ge hx)
  have h := boundary_submodule C.Z W C.A B C.real C.one hg C.stress
    (integral_of_generated B (simple_generated 1 (levelOne_shift I))) simple_cartan_model
    C.nonzero hk (K := ↥(C.algebra.grading d)) (nullSpace C.algebra d)
    (C.toPiece d) (C.toPiece_injective d) he
  exact h

private theorem character_aux {M P : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] (X : VertexOperatorAlgebra M) (Y : VertexOperatorAlgebra P)
    (h : ∃ f : M →ₗ[ℂ] P, IsVOAHom X Y f ∧ Function.Surjective f ∧
      f X.conformalVector = Y.conformalVector)
    (ht : Y.IsSimple) (d : ℕ) :
    finrank ℂ (Y.grading d) + finrank ℂ (nullSpace X d) = finrank ℂ (X.grading d) := by
  obtain ⟨f,hf,hs,he⟩ := h
  exact hf.simple_grade_dimension he hs ht d

theorem character_of_descent (hf : C.Free) (ht : E.algebra.IsSimple) (h : C.FullDescent E)
    (d : ℕ) : finrank ℂ (E.algebra.grading d) + finrank ℂ (nullSpace C.algebra d) =
      Nat.card (TraceParts n d) :=
  (character_aux C.algebra E.algebra
    (h.exists.imp fun _ he => ⟨he.1,he.2.1,he.2.2.2.1⟩) ht d).trans (hf.count d)

end

theorem simple_character (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) (d : ℕ) :
    finrank ℂ ((simpleFactor k).algebra.grading d) +
      finrank ℂ (nullSpace (universalFactor k).algebra d) = Nat.card (TraceParts n d) :=
  character_of_descent _ _ (universal_basis k) (simple_coset k hp) (quotient k) d

private theorem exact_drop {a b c : ℕ} (he : a + b = c) (hlt : a < c) (hb : b ≤ 1) :
    b = 1 ∧ a + 1 = c := by omega

theorem first_multiplicity (hk : k.val = κ) :
    let d := (κ + 1) * (κ + 2)
    finrank ℂ (nullSpace (universalFactor k).algebra d) = 1 ∧
      finrank ℂ ((simpleFactor k).algebra.grading d) + 1 = Nat.card (TraceParts n d) := by
  have hp := natural_shift hk
  exact exact_drop (simple_character k hp ((κ + 1) * (κ + 2))) (first_drop hk)
    (null_bound (universalFactor k) (universal_generated k.val) (universal_null_tests k hp) hk)

/-- For every matrix size r + 2 and positive integral level κ the first
null space is a line and exactly one ordered word is lost in dimension. -/
theorem integral_multiplicity (r κ : ℕ) (hk : 0 < κ) :
    let k := positiveLevel r κ (by simpa using hk)
    let d := (κ + 1) * (κ + 2)
    finrank ℂ (nullSpace (universalFactor k).algebra d) = 1 ∧
      finrank ℂ ((simpleFactor k).algebra.grading d) + 1 = Nat.card (TraceParts r d) :=
  first_multiplicity (κ := κ) rfl

end TraceFactor

end
end VOA.AffineGeneral.MatrixCurrent
