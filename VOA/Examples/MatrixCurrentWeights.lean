/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixSpectrum
import VOA.Examples.MatrixRootCurrents

/-!
# Integral matrix weights on vacuum current modules

Negative modes of projected matrix units shift a weight by an integral
root. This spanning property passes to quotients and tensor products.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {V U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] {v : V} {u : U} {k l : ℂ}
local notation "I" => Fin n
local notation "L" => sl (Fin n) ℂ
local notation "Wt" => Fin n → ℤ
local notation "D" => data I

variable (A : VacuumCurrents (form (Fin n)) k v)

omit [NeZero n] in
def NegativeGenerated : Prop :=
  ∀ P : Submodule ℂ V, v ∈ P →
    (∀ (m : ℤ), m < 0 → ∀ a x, x ∈ P → A.op m a x ∈ P) → P = ⊤

theorem integral_of_generated (hg : NegativeGenerated A) : (matrixAction A).Integral := by
  let P := ⨆ w, (matrixAction A).space ⊤ w
  apply hg P
  · apply Submodule.mem_iSup_of_mem (0 : Wt)
    refine ⟨Submodule.mem_top, fun i => ?_⟩
    simpa using! A.vacuum 0 le_rfl (matrixRoot i i)
  intro m _ a x hx
  refine Submodule.iSup_induction (fun w => (matrixAction A).space ⊤ w)
    (motive := fun x => A.op m a x ∈ P) hx ?_ (by rw [map_zero]; exact P.zero_mem)
    (fun _ _ h g => by rw [map_add]; exact P.add_mem h g)
  intro w y hy
  have step (i j : I) : A.op m (matrixRoot i j) y ∈ P := by
    apply Submodule.mem_iSup_of_mem (w + root i j)
    refine ⟨Submodule.mem_top, fun b => ?_⟩
    have he : A.op 0 (axis b) y = (w b : ℂ) • y := hy.2 b
    change A.op 0 (axis b) _ = _
    simp only [A.comm 0 m, he, axis_root, map_smul, LinearMap.smul_apply, zero_add,
      Int.cast_zero, zero_mul, ite_self, zero_smul, add_zero, Pi.add_apply, Int.cast_add, add_smul]
  rw [← proj_sl a, ← expand a.val, map_sum, map_sum, LinearMap.sum_apply]
  apply P.sum_mem
  intro p _
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact P.smul_mem _ (step p.1 p.2)

variable (B : VacuumCurrents (form (Fin n)) l u)

omit [NeZero n] in
theorem NegativeGenerated.map (h : NegativeGenerated A) (f : V →ₗ[ℂ] U)
    (hf : Function.Surjective f) (hv : f v = u)
    (he : ∀ m a x, B.op m a (f x) = f (A.op m a x)) : NegativeGenerated B := by
  intro P hp hs
  have e := h (P.comap f) (by rw [Submodule.mem_comap,hv]; exact hp)
    (fun m hm a x hx => by rw [Submodule.mem_comap, ← he]; exact hs m hm a _ hx)
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x,rfl⟩ := hf y
  exact show x ∈ P.comap f from e.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V))

theorem integral_tensor (ha : (matrixAction A).Integral)
    (hb : (matrixAction B).Integral) : (matrixAction (A.tensor B)).Integral := by
  let P := ⨆ w, (matrixAction (A.tensor B)).space ⊤ w
  apply eq_top_iff.mpr
  intro z hz
  clear hz
  induction z with
  | add a b ha hb => exact P.add_mem ha hb
  | tmul a b =>
    have topA : (matrixAction A).Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
    have topB : (matrixAction B).Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
    obtain ⟨f,hf,rfl⟩ := ha.decompose topA (Submodule.mem_top : a ∈ (⊤ : Submodule ℂ V))
    obtain ⟨g,hg,rfl⟩ := hb.decompose topB (Submodule.mem_top : b ∈ (⊤ : Submodule ℂ U))
    rw [TensorProduct.sum_tmul]
    apply P.sum_mem
    intro i _
    rw [TensorProduct.tmul_sum]
    apply P.sum_mem
    intro j _
    apply Submodule.mem_iSup_of_mem (i+j)
    refine ⟨Submodule.mem_top, fun s => ?_⟩
    change (A.tensor B).op 0 (matrixRoot s s) _ = _
    rw [tensor_tmul, show A.op 0 (matrixRoot s s) (f i) = _ from (hf i).2 s,
      show B.op 0 (matrixRoot s s) (g j) = _ from (hg j).2 s, Pi.add_apply, Int.cast_add, add_smul]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul]

section
omit [NeZero n]

theorem universal_generated [Nontrivial (Fin n)] (z : ℂ) :
    NegativeGenerated (universal D z) := by
  intro P hp hs
  apply eq_top_iff.mpr
  rw [← wordStateA_span D z]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  induction w with
  | nil => exact hp
  | cons a w ih => exact hs (-(a.2:ℤ)-1) (by omega) ((D).basis a.1) _ ih

theorem simple_generated [Nontrivial (Fin n)] (z : ℂ) (hz : z + (D).h ≠ 0) :
    NegativeGenerated (simple D z hz) :=
  NegativeGenerated.map _ _ (universal_generated z) (simpleProjection D z hz)
    (maxIdeal D z hz).mkQ_surjective rfl (simple_modes D z hz)

end

theorem horizontal_eq_matrix [Nontrivial (Fin n)] (x : V) :
    horizontalCasimir D A x = (matrixAction A).cas x := by
  simp only [horizontalCasimir, LinearMap.sum_apply, Module.End.mul_apply]
  rw [change_basis D (fun a b => A.op 0 a (A.op 0 b x)), Fintype.sum_prod_type]
  · exact ((matrixAction A).cas_apply x).symm
  · intro; constructor <;> intros <;> simp
  · intro; constructor <;> intros <;> simp

theorem grade_spectrum [Nontrivial (Fin n)] (Z : VertexOperatorAlgebra V)
    (X : VacuumCurrents (form (Fin n)) k Z.vacuum) (hg : NegativeGenerated X)
    (hr : Realized Z.toPreVertexAlgebra.toSuper X) (hone : WeightOne Z X)
    {a c : ℂ} {x : V} (hx : x ∈ Z.toPreVertexAlgebra.toSuper.grading a)
    (hne : x ≠ 0) (he : horizontalCasimir D X x = c • x) : ∃ m : ℕ, c = m := by
  let := Z.toPreVertexAlgebra.toSuper.finrank a
  have hs : (matrixAction X).Stable (Z.toPreVertexAlgebra.toSuper.grading a) := by
    intro i j y hy
    have h := current_shift Z X hr hone 0 (matrixRoot i j) a y hy
    rw [Int.cast_zero, sub_zero] at h
    exact h
  exact (integral_of_generated X hg).spectrum hs hx hne ((horizontal_eq_matrix X x).symm.trans he)

end
end VOA.AffineGeneral.MatrixCurrent
