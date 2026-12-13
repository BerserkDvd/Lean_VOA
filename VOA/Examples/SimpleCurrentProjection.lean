/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.CurrentProjection
import VOA.Core.MomentQuotient
import VOA.Examples.HorizontalProjection

/-!
# Vacuum projection with a simple affine first factor

The currents generate the simple quotient. Their nonnegative modes
separate states by the vacuum functional, so the projection to horizontal
singlets is injective in every grade, including at Casimir resonances.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open VacuumMoments DiagonalProjection
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : LieData κ ι) (k : ℂ) (hk : k + D.h ≠ 0)

theorem universal_cyclic : Cyclic (affineVOA D k hk) (currentState D k) := by
  unfold Cyclic
  rw [eq_top_iff, ← wordStateA_span D k]
  apply Submodule.span_mono
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons ai l ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(D.basis ai.1, -(ai.2 : ℤ) - 1) :: w, ?_⟩
    dsimp only at hw ⊢
    rw [act_cons, hw, wordStateA_cons]
    change modes (affineVOA D k hk) (currentState D k) _ _ _ = _
    rw [universal_modes]
    rfl

local notation "V" => simpleVOA D k hk
local notation "A" => simple D k hk
local notation "g" => simpleCurrentState D k hk

theorem simple_separates :
    Separates (nonnegModes V g) (bra V (simpleVOA_isSimple D k hk).vacuum_ne_zero) := by
  have hw (i : 𝔤) : (g) i ∈ (V).grading 1 := by
    rw [simple_grading_one_eq_range]
    exact ⟨i, rfl⟩
  refine separates_bra (simpleVOA_isSimple D k hk) (universal_cyclic D k hk).quotient hw ?_
  intro i j
  have h : (V).smul ((g) i) 0 ((g) j) ∈ (V).grading 1 := by
    simpa using (V).smul_mem_grading (hw i) (hw j) 0
  rw [simple_grading_one_eq_range] at h
  exact Submodule.subset_span h

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {l : ℂ}
  (W : VertexOperatorAlgebra N) (B : VacuumCurrents κ l W.vacuum)

theorem simple_horizontal_injective (n : ℕ) :
    Function.Injective (horizontalMap V W A B (simple_realized D k hk)
      (simple_weightOne D k hk) (simpleVOA_isSimple D k hk).vacuum_ne_zero n) := by
  intro x y h
  refine Subtype.ext (DiagonalProjection.injOn (simple_separates D k hk)
    (fun p : 𝔤 × ℕ => B.op p.2 p.1) (x₁ := x.val) ?_ (x₂ := y.val) ?_
    (congrArg Subtype.val h))
  · exact DiagonalProjection.mem_iff.mpr fun ⟨a, m⟩ => x.property.2 m (Int.natCast_nonneg m) a
  · exact DiagonalProjection.mem_iff.mpr fun ⟨a, m⟩ => y.property.2 m (Int.natCast_nonneg m) a

theorem simple_horizontal_bound (n : ℕ) :
    Module.finrank ℂ (piece (ambient V W) ((A).tensor B) n) ≤
      Module.finrank ℂ (horizontal W B n) :=
  LinearMap.finrank_le_finrank_of_injective (simple_horizontal_injective D k hk W B n)

end
end VOA.AffineGeneral.VacuumCurrents
