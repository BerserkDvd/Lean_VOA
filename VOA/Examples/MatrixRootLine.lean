/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixWeightProjection
import VOA.Examples.MatrixGradeWeights
import VOA.Examples.MatrixRootGround

/-!
# Extreme weight spaces in vacuum modules

Reaching both coordinate bounds at once forces every creation operator
to have mode −1 and to belong to the same root space.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open Sl2CosetConcrete Sl2SemiInfinite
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

omit [NeZero n] in
private theorem forced_step {i j a b : I} {m : ℤ} (hm : m < 0)
    {r : ℕ} {w : Wt} (hb : WeightBound r w)
    (hi : (w + root a b) i = ((r + m.natAbs : ℕ) : ℤ))
    (hj : (w + root a b) j = -((r + m.natAbs : ℕ) : ℤ)) :
    m = -1 ∧ a = i ∧ b = j ∧ w i = r ∧ w j = -(r : ℤ) := by
  have := abs_le.mp (hb.coord i)
  have := abs_le.mp (hb.coord j)
  simp only [Pi.add_apply, root, Pi.sub_apply, Pi.single_apply, Nat.cast_add] at hi hj
  split_ifs at hi hj <;> omega

include hr hw in
theorem grade_stable (q : ℂ) : (matrixAction A).Stable (G q) := by
  intro i j x hx
  have h := current_shift V A hr hw 0 (matrixRoot i j) q x hx
  rw [Int.cast_zero, sub_zero] at h
  exact h

include hr hw hg in
theorem extreme_line {i j : I} (hij : i ≠ j) (q : ℕ) :
    (matrixAction A).space (G q) (rootCharge j i q) ≤
      ℂ ∙ rootPower A (matrixRoot i j) q := by
  let S (r : ℕ) (w : Wt) := ⨅ _ : w i = r, ⨅ _ : w j = -(r : ℤ),
    ℂ ∙ rootPower A (matrixRoot i j) r
  have step (m : ℤ) (hm : m < 0) (a b : I) (r : ℕ) (w : Wt) (hb : WeightBound r w)
      (y : M) (hy : y ∈ S r w) :
      A.op m (matrixRoot a b) y ∈ S (r + m.natAbs) (w + root a b) := by
    simp only [S, Submodule.mem_iInf] at hy ⊢
    intro hi hj
    obtain ⟨rfl,rfl,rfl,hi',hj'⟩ := forced_step hm hb hi hj
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hy hi' hj')
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul]; rfl⟩
  have hv : V.vacuum ∈ S 0 0 := by
    simp only [S,Submodule.mem_iInf]
    exact fun _ _ => Submodule.mem_span_singleton_self _
  let := V.toPreVertexAlgebra.toSuper.finrank q
  obtain ⟨p,hp,he⟩ := (grade_stable V A hr hw q).project_weight (rootCharge j i q)
  have ht : G q ≤ (ℂ ∙ rootPower A (matrixRoot i j) q).comap p := by
    refine (grade_refined V A hr hw hg S hv step q).trans ?_
    refine iSup_le fun w => iSup_le fun _ => ?_
    intro x hx
    rw [Submodule.mem_comap]
    by_cases eq : w = rootCharge j i q
    · subst w
      rw [hp x hx.1]
      have h : x ∈ S q (rootCharge j i q) := hx.2
      simp only [S, Submodule.mem_iInf] at h
      exact h (charge_pair hij.symm q).2 (charge_pair hij.symm q).1
    rw [he w eq x hx.1]
    exact Submodule.zero_mem _
  intro x hx
  rw [← hp x hx]
  exact ht hx.1

end
end VOA.AffineGeneral.MatrixCurrent
