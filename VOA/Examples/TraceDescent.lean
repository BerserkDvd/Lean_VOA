/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceQuotients
import VOA.Core.ProjectedDescent

/-!
# The projection kernel for the generated type A cosets

A simple first factor has an injective vacuum projection at all
noncritical levels. This gives the target of a quotient map even in
grades where projection to the full space of singlets is not surjective.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents OscillatorTowers DiagonalProjection VacuumMoments
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)

namespace TraceFactor

variable {k : TraceLevel n}

/-- No restriction on resonances or on the grade. -/
theorem simple_projection_injective (k : TraceLevel n) :
    Function.Injective (simpleFactor k).projection := by
  intro x y h
  refine Subtype.ext (DiagonalProjection.injOn
    (simple_separates D k.val (regular_shift k.property.1))
    (fun p : LieAlgebra.SpecialLinear.sl I ℂ × ℕ => (B).op p.2 p.1)
    (x₁ := x.val) ?_ (x₂ := y.val) ?_ h)
  · exact DiagonalProjection.mem_iff.mpr fun ⟨a, m⟩ => x.property m (Int.natCast_nonneg m) a
  · exact DiagonalProjection.mem_iff.mpr fun ⟨a, m⟩ => y.property m (Int.natCast_nonneg m) a

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (C : TraceFactor n k V)

local notation "N" => (Fintype.card I : ℂ)
local notation "E" => simpleFactor k

/-- The comparison is surjective on generated subalgebras and its kernel
is exactly the vanishing of the first vacuum coefficient. -/
theorem descent {α : Type*} (s : α → ℕ) (i : α) (hi : s i = 2) :
    GeneratedDescent C.algebra (E).algebra (C.field ∘ s) ((E).field ∘ s)
      C.projection (E).projection := by
  have hn : (k.val+1+N)/(N*k.val*1) ≠ 0 :=
    div_ne_zero k.property.2 (mul_ne_zero (mul_ne_zero card_ne (regular_level k.property.1))
      one_ne_zero)
  have h (X : Type) [AddCommGroup X] [Module ℂ X] (F : TraceFactor n k X) :
      (F.field ∘ s) i = ((k.val+1+N)/(N*k.val*1)) • F.algebra.conformalVector :=
    (congrArg F.field hi).trans F.generator_zero
  exact generated_descent C.algebra (E).algebra _ _ C.projection (E).projection
    (simple_projection_injective k) (C.projected_act_eq E s) i hn (h V C) (h _ E)

end

/-- In particular, descent from the universal first factor works at positive
integral levels, with no large-level or low-weight assumption. -/
theorem universal_descent (k : TraceLevel n) :
    GeneratedDescent (universalFactor k).algebra (simpleFactor k).algebra
      (universalFactor k).generator (simpleFactor k).generator
      (universalFactor k).projection (simpleFactor k).projection :=
  (universalFactor k).descent (spin (n := n + 1)) 0 rfl

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
