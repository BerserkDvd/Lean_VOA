/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixMultiplicity
import VOA.Examples.FreeCreationWords

/-!
# Matrix weights of type A current modules

The traceless projections of all matrix units satisfy the ordinary
matrix-unit relations in degree zero. The diagonal matrices act by
the traceless weights and the central matrix acts by zero.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl
noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "I" => Fin n
local notation "S" => sl (Fin n) ℂ
local notation "Wt" => Fin n → ℤ

def matrixRoot (i j : I) : S := proj (unit (i,j))

theorem matrixRoot_lie (i j k l : I) :
    ⁅matrixRoot i j, matrixRoot k l⁆ =
      (if j = k then matrixRoot i l else 0) - (if l = i then matrixRoot k j else 0) := by
  have mul (a b c d : I) : (unit (a,b) * unit (c,d) : Matrix I I ℂ) =
      if b = c then unit (a,d) else 0 := by
    by_cases e : b = c
    · subst c
      simp [unit, Matrix.single_mul_single_same]
    simp [unit, e, Matrix.single_mul_single_of_ne _ _ _ _ e]
  rw [matrixRoot, matrixRoot, lie_proj, proj_val, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right, mul, mul, map_sub]
  simp [matrixRoot, apply_ite proj]

theorem axis_root (k i j : I) :
    ⁅axis k, matrixRoot i j⁆ = (root i j k : ℂ) • matrixRoot i j := by
  change ⁅matrixRoot k k, matrixRoot i j⁆ = _
  rw [matrixRoot_lie]
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp_all [root, eq_comm]

theorem root_pair {i j : I} (h : i ≠ j) :
    form I (matrixRoot i j) (matrixRoot j i) = 1 := by
  rw [matrixRoot, matrixRoot, pair_proj, Matrix.trace_mul_comm, unit, Matrix.trace_single_mul,
    proj_val]
  simp [unit, h]

section
variable {v : V} {k : ℂ} (A : VacuumCurrents (form (Fin n)) k v)

def matrixAction : TypeAWeyl.Action n V where
  E i j := A.op 0 (matrixRoot i j)
  comm i j p l x := by
    rw [A.comm, matrixRoot_lie]
    split_ifs <;> simp

theorem matrixAction_fixed (G : Submodule ℂ V) :
    (matrixAction A).fixed G = G ⊓ ⨅ x : S, LinearMap.ker (A.op 0 x) := by
  ext y
  simp only [Action.mem_fixed, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  refine and_congr_right fun _ => ⟨fun h x => ?_, fun h i j => h _⟩
  have e (p : I × I) : A.op 0 (proj (unit p)) y = 0 := h p.1 p.2
  rw [← proj_sl x, ← expand x.val]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, e,
    smul_zero, Finset.sum_const_zero]

end

variable (W : VertexOperatorAlgebra V) (B : VacuumCurrents (form (Fin n)) 1 W.vacuum)
local notation "U" => W.toPreVertexAlgebra.toSuper

def sector (w : Wt) (d : ℤ) : Submodule ℂ V :=
  (matrixAction B).space (W.grading d) w

instance sector_finite (w : Wt) (d : ℤ) : FiniteDimensional ℂ (sector W B w d) := by
  have : FiniteDimensional ℂ (W.grading d) := by
    rw [← W.toPreVertexAlgebra.gradingC_intCast]
    exact (U).finrank d
  unfold sector
  infer_instance

theorem sector_mem {w : Wt} {d : ℤ} {x : V} :
    x ∈ sector W B w d ↔ x ∈ W.grading d ∧ ∀ i, B.op 0 (axis i) x = (w i : ℂ) • x := Iff.rfl

omit [NeZero n] in
theorem grade_shift (hr : Realized U B) (h1 : WeightOne W B) (x : S) (m : ℤ)
    {d : ℤ} {v : V} (h : v ∈ W.grading d) :
    B.op m x v ∈ W.grading (d - m) := by
  rw [← W.toPreVertexAlgebra.gradingC_intCast, Int.cast_sub]
  rw [← W.toPreVertexAlgebra.gradingC_intCast] at h
  exact current_shift W B hr h1 m x d v h

theorem singlet_weyl (hr : Realized U B) (h1 : WeightOne W B) (d : ℕ) :
    (Module.finrank ℂ ↥(singlets B ⊓ (U).grading d) : ℤ) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
        (Module.finrank ℂ (sector W B (weight σ) d) : ℤ) := by
  have hs : (matrixAction B).Stable (W.grading d) := by
    intro i j v hv
    simpa only [sub_zero] using! grade_shift W B hr h1 (matrixRoot i j) 0 hv
  have : FiniteDimensional ℂ (W.grading d) := by
    rw [← W.toPreVertexAlgebra.gradingC_intCast]
    exact (U).finrank _
  have he : singlets B ⊓ (U).grading d = (matrixAction B).fixed (W.grading d) := by
    rw [matrixAction_fixed, inf_comm, ← W.toPreVertexAlgebra.gradingC_intCast, Int.cast_natCast]
    rfl
  rw [he]
  exact hs.multiplicity

end
end VOA.AffineGeneral.MatrixCurrent
