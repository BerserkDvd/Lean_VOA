/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixResonanceBound
import VOA.Examples.TraceSimplicity

/-!
# A uniform lower bound for null states in diagonal type A cosets

At integral level κ the projections are bijective in every grade
strictly below (κ+1)(κ+2). The universal and simple-first-factor
cosets have identical ordered bases and characters in this range.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection VacuumMoments QuotVOA
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)

namespace TraceFactor

variable {k : TraceLevel n} {κ d : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (C : TraceFactor n k V)

theorem injective_below (hg : NegativeGenerated C.A) (hk : k.val = κ)
    (hd : d < (κ + 1) * (κ + 2)) : Function.Injective (C.toSinglets d) :=
  (horizontalMap_below C.Z W C.A B C.real C.one hg C.stress
    (integral_of_generated B (simple_generated 1 (levelOne_shift I))) simple_cartan_model
    C.nonzero hk hd).comp (C.toPiece_injective d)

theorem basis_below (hg : NegativeGenerated C.A) (hk : k.val = κ)
    (hd : d < (κ + 1) * (κ + 2)) : C.Complete d :=
  transfer_of_injective (universalFactor k) C
    (injective_below _ (universal_generated k.val) hk hd) (C.injective_below hg hk hd)
    (universal_graded_independent k)

end

theorem both_below (hk : k.val = κ) (hd : d < (κ + 1) * (κ + 2)) : Both k d :=
  ⟨basis_below _ (universal_generated k.val) hk hd,
    basis_below _ (simple_generated k.val (regular_shift k.property.1)) hk hd⟩

/-- Both projection isomorphisms, ordered bases and dimensions, with
no rank restriction beyond N ≥ 2. -/
theorem integral_basis (r κ : ℕ) (hk : 0 < κ) (hd : d < (κ + 1) * (κ + 2)) :
    Both (positiveLevel r κ (by simpa using hk)) d :=
  both_below rfl hd

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (C : TraceFactor n k V)

theorem null_degree (hg : NegativeGenerated C.A) (ht : C.NullTests) (hk : k.val = κ)
    {x : C.algebra.grading d} (hm : x.val ∈ maxGradedIdeal C.algebra) (hne : x ≠ 0) :
    (κ + 1) * (κ + 2) ≤ d := by
  have he : C.projection x.val = 0 := LinearMap.mem_ker.mp
    (ht.1.ge hm)
  exact le_of_not_gt fun hd => hne (C.injective_below hg hk hd
    ((show C.toSinglets d x = 0 from Subtype.ext he).trans (map_zero _).symm))

theorem null_boundary (hg : NegativeGenerated C.A) (ht : C.NullTests) (hk : k.val = κ)
    {x : C.algebra.grading (↑((κ + 1) * (κ + 2) : ℕ))}
    (hm : x.val ∈ maxGradedIdeal C.algebra) (hne : x ≠ 0) :
    slice C.Z (↑(κ + 1 : ℕ) : ℂ) x.val.val ≠ 0 ∧
      (∀ j : ℕ, j ≤ κ → slice C.Z (j : ℂ) x.val.val = 0) := by
  have he : C.projection x.val = 0 := LinearMap.mem_ker.mp
    (ht.1.ge hm)
  exact boundary_slice C.Z W C.A B C.real C.one hg C.stress
    (integral_of_generated B (simple_generated 1 (levelOne_shift I))) simple_cartan_model
    C.nonzero hk (C.toPiece ((κ + 1) * (κ + 2)) x).property he
    (fun he => hne (Subtype.ext (Subtype.ext he)))

end
end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
