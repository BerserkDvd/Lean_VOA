/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CurrentIdealClasses
import VOA.Examples.MatrixNullImage
import VOA.Core.PrincipalIdeal

/-!
# From affine relations to principal ideals in the commutant

A primary generating a vertex ideal generates it under nonpositive
current modes alone. If it occurs as a coefficient of an invariant
tensor, the field image of that tensor contains the entire tensor
kernel. This allows the affine and diagonal tests to be made separately.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open Sl2CosetConcrete Sl2SemiInfinite
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n]
  {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  {k : ℂ}
local notation "I" => Fin n
local notation "L" => sl (Fin n) ℂ
variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
  (X : VacuumCurrents (form (Fin n)) k V.vacuum)
  (Y : VacuumCurrents (form (Fin n)) 1 W.vacuum)
local notation "T" => ambient V W
variable {E : Module.End ℂ (M ⊗[ℂ] P)}
  (h : CurrentEnergy (ambient V W) (X.tensor Y) E)
local notation "R" => LinearMap.range E
local notation "Q" => Submodule.mkQ R
local notation "G" => TensorVA.tenGrading V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
local notation "H" => W.toPreVertexAlgebra.toSuper.grading
local notation "F" => V.toPreVertexAlgebra.toSuper.grading

open QuotVOA VacuumMoments

section
variable {s : M}

omit [NeZero n] in
theorem generator_of_primary {J : Submodule ℂ M}
    (cyc : ∀ S : Submodule ℂ M, (∀ m a x, x ∈ S → X.op m a x ∈ S) → V.IsIdeal S)
    (hs : ∀ m : ℤ, 0 < m → ∀ a, X.op m a s = 0)
    (hj : J = FieldImage.span (V.Y s)) :
    CurrentGenerator V X J s := by
  subst J
  refine ⟨FieldImage.self_mem V s,?_⟩
  intro S hS hstable
  let T₀ := sInf {A : Submodule ℂ M | s ∈ A ∧
    ∀ m : ℤ, m ≤ 0 → ∀ a x, x ∈ A → X.op m a x ∈ A}
  have ht : s ∈ T₀ := Submodule.mem_sInf.mpr fun _ ha => ha.1
  have step (m : ℤ) (hm : m ≤ 0) (a : L) (x : M) (hx : x ∈ T₀) : X.op m a x ∈ T₀ :=
    Submodule.mem_sInf.mpr fun A ha => ha.2 m hm a _ (Submodule.mem_sInf.mp hx A ha)
  let Z := T₀ ⊓ ⨅ m : ℤ, ⨅ _ : 0 < m, ⨅ a, T₀.comap (X.op m a)
  have mem (y : M) : y ∈ Z ↔ y ∈ T₀ ∧ ∀ m : ℤ, 0 < m → ∀ a, X.op m a y ∈ T₀ := by
    simp only [Z, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
  have le : T₀ ≤ Z := by
    apply sInf_le
    refine ⟨(mem _).mpr ⟨ht,fun m hm a => by rw [hs m hm]; exact T₀.zero_mem⟩,?_⟩
    intro r hr a x hx
    obtain ⟨ht',hp⟩ := (mem _).mp hx
    refine (mem _).mpr ⟨step r hr _ _ ht', ?_⟩
    intro m hm b
    rw [X.comm]
    refine T₀.add_mem (T₀.add_mem (step r hr _ _ (hp m hm b)) ?_) (T₀.smul_mem _ ht')
    rcases le_or_gt (m+r) 0 with h | h
    · exact step _ h _ _ ht'
    · exact hp _ h _
  have hi : V.IsIdeal T₀ := by
    apply cyc
    intro m a x hx
    rcases le_or_gt m 0 with h | h
    · exact step m h _ _ hx
    · exact ((mem x).mp (le hx)).2 m h a
  exact ((FieldImage.le_iff V hi).mpr ht).trans (sInf_le ⟨hS,hstable⟩)

omit [NeZero n] in
theorem coefficient_image (hr : Realized V.toPreVertexAlgebra.toSuper X)
    (ht : W.IsSimple) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (p : M →ₗ[ℂ] U) (hp : Function.Surjective p)
    (hg : CurrentGenerator V X (LinearMap.ker p) s)
    {z : M ⊗[ℂ] P} (f : P →ₗ[ℂ] ℂ) (hf : contractRight f z = s) :
    LinearMap.ker (p.rTensor P) ≤ FieldImage.span ((T).Y z) := by
  let S := FieldImage.span ((T).Y z)
  obtain ⟨hl,hd⟩ := ambient_stable V W z
  have hj := vacuumFiber_ideal W S V hl
  have hz : z ∈ S := by
    have e := FieldImage.mem ((T).Y z) 0 (T).vacuum
    rwa [show (T).Y z 0 (T).vacuum = z from ((T).creation z).1] at e
  refine tensor_ker_le W S hd p hp (hg.2 _ ?_ ?_)
  · rw [← hf]
    exact vacuumFiber_project W S hd ht hz f
  intro m _ a x hx
  rw [← hr m a]
  exact hj _ _ _ hx

end

end
end VOA.AffineGeneral.MatrixCurrent
