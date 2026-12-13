/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixWeightBounds
import VOA.Examples.MatrixCurrentWeights

/-!
# Weights of a grade in a vacuum module

Each negative mode adds at most one root, with grade cost at least one.
The proof uses only negative generation and the grading of the currents.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I

variable {k : ℂ} (V : VertexOperatorAlgebra M)
  (A : VacuumCurrents (form (Fin n)) k V.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (hg : NegativeGenerated A)
local notation "G" => V.toPreVertexAlgebra.toSuper.grading

section
variable (S : ℕ → (Fin n → ℤ) → Submodule ℂ M)
  (hv : V.vacuum ∈ S 0 0)
  (stepS : ∀ m : ℤ, m < 0 → ∀ i j q w, WeightBound q w → ∀ y ∈ S q w,
    A.op m (matrixRoot i j) y ∈ S (q + m.natAbs) (w + root i j))

/-- Track a linear constraint on vectors of each degree and weight. -/
def refinedSpan (q : ℕ) : Submodule ℂ M :=
  ⨆ w, ⨆ _ : WeightBound q w, (matrixAction A).space (G q) w ⊓ S q w

include hr hw hg hv stepS in
theorem total_refinedSpan : (⨆ q, refinedSpan V A S q) = ⊤ := by
  let P := ⨆ q, refinedSpan V A S q
  apply hg P
  · apply Submodule.mem_iSup_of_mem 0
    apply Submodule.mem_iSup_of_mem (0 : Wt)
    apply Submodule.mem_iSup_of_mem WeightBound.zero
    refine ⟨⟨by simpa using V.toPreVertexAlgebra.toSuper.vacuum_mem, fun i => ?_⟩,hv⟩
    simpa using! A.vacuum 0 le_rfl (matrixRoot i i)
  intro m hm a
  have step (i j : I) : P ≤ P.comap (A.op m (matrixRoot i j)) := by
    refine iSup_le fun q => iSup_le fun w => iSup_le fun hb => ?_
    intro y hy
    apply Submodule.mem_iSup_of_mem (q + m.natAbs)
    apply Submodule.mem_iSup_of_mem (w + root i j)
    apply Submodule.mem_iSup_of_mem (hb.step i j (r := q + m.natAbs) (by omega))
    refine ⟨⟨?_, fun b => ?_⟩,stepS m hm i j q w hb y hy.2⟩
    · have hs := current_shift V A hr hw m (matrixRoot i j) q y hy.1.1
      rwa [Nat.cast_add, ← Int.cast_natCast m.natAbs,
        show (m.natAbs : ℤ) = -m by omega,
        Int.cast_neg, ← sub_eq_add_neg]
    · have he : A.op 0 (axis b) y = (w b : ℂ) • y := hy.1.2 b
      change A.op 0 (axis b) (A.op m (matrixRoot i j) y) = _
      simp only [A.comm 0 m, he, axis_root, map_smul, LinearMap.smul_apply, zero_add,
        Int.cast_zero, zero_mul, ite_self, zero_smul, add_zero,
        Pi.add_apply, Int.cast_add, add_smul]
  intro x hx
  rw [← proj_sl a, ← expand a.val, map_sum, map_sum, LinearMap.sum_apply]
  apply P.sum_mem
  intro p _
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact P.smul_mem _ (step p.1 p.2 hx)

include hr hw hg hv stepS in
theorem grade_refined (q : ℕ) : G q ≤ refinedSpan V A S q := by
  let : DirectSum.Decomposition G := V.toPreVertexAlgebra.toSuper.isInternal.chooseDecomposition G
  have ht : (⨆ r, refinedSpan V A S r) ≤ (refinedSpan V A S q).comap (homogProj G q) := by
    refine iSup_le fun r => iSup_le fun w => iSup_le fun hw' => ?_
    intro x hx
    rw [Submodule.mem_comap]
    by_cases eq : r = q
    · subst r
      rw [homogProj_of_mem G hx.1.1]
      exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw' hx)
    rw [homogProj_of_mem_ne G (by exact_mod_cast eq) hx.1.1]
    exact Submodule.zero_mem _
  rw [total_refinedSpan V A hr hw hg S hv stepS] at ht
  intro x hx
  have e := ht (Submodule.mem_top (x := x))
  rwa [Submodule.mem_comap, homogProj_of_mem G hx] at e
end

/-- The part spanned by weight vectors inside the grade bound. -/
def boundedSpan (q : ℕ) : Submodule ℂ M :=
  ⨆ w, ⨆ _ : WeightBound q w, (matrixAction A).space (G q) w

include hr hw hg in
theorem total_boundedSpan : (⨆ q, boundedSpan V A q) = ⊤ := by
  simpa only [refinedSpan, boundedSpan, inf_top_eq] using
    total_refinedSpan V A hr hw hg (fun _ _ => ⊤) (by trivial) (by intros; trivial)

include hr hw hg in
theorem grade_bounded (q : ℕ) : G q ≤ boundedSpan V A q := by
  simpa only [refinedSpan, boundedSpan, inf_top_eq] using
    grade_refined V A hr hw hg (fun _ _ => ⊤) (by trivial) (by intros; trivial) q

end
end VOA.AffineGeneral.MatrixCurrent
