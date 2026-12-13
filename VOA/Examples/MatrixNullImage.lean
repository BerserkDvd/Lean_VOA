/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.TensorIdeal
import VOA.Core.FieldImage
import VOA.Examples.MatrixAffineIdeal
import VOA.Examples.MatrixNullLine

/-!
# Ambient image of a boundary null

The earliest slice of a nonzero null recovers every long-root power in
the vacuum fiber. Hence its field image contains the kernel of the map
that replaces the left factor by its simple quotient.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I
local notation "L" => sl (Fin n) ℂ

open QuotVOA Sl2CosetConcrete Sl2SemiInfinite
variable {P : Type*} [AddCommGroup P] [Module ℂ P]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
local notation "G" => V.toPreVertexAlgebra.toSuper.grading
local notation "R" => ambient V W

private theorem slice_coefficient {J : Submodule ℂ M} (hj : V.IsIdeal J)
    (f : P →ₗ[ℂ] ℂ) {z : M ⊗[ℂ] P} (hz : contractRight f z ∈ J) (d : ℂ) :
    contractRight f (slice V d z) ∈ J := by
  let : DirectSum.Decomposition G :=
    V.toPreVertexAlgebra.toSuper.isInternal.chooseDecomposition G
  have eq (t : M ⊗[ℂ] P) :
      contractRight f (slice V d t) = homogProj G d (contractRight f t) := by
    induction t with
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul _ _ => simp [slice,contractRight_tmul]
  rw [eq]
  refine Submodule.iSup_induction (fun i => J ⊓ V.grading i)
    (motive := fun x => homogProj G d x ∈ J) ((isGradedIdeal_of_isIdeal hj).le hz) ?_ ?_ ?_
  · intro i x hx
    have h : x ∈ G (↑i) := by
      change x ∈ V.toPreVertexAlgebra.gradingC (↑i)
      rw [V.toPreVertexAlgebra.gradingC_intCast]
      exact hx.2
    by_cases e : (i : ℂ) = d
    · rw [← e,homogProj_of_mem G h]
      exact hx.1
    rw [homogProj_of_mem_ne G e h]
    exact J.zero_mem
  · simp
  · intro x y hx hy
    rw [map_add]
    exact J.add_mem hx hy

theorem ambient_stable (z : M ⊗[ℂ] P) :
    let S := FieldImage.span ((R).Y z)
    (∀ a m t, t ∈ S → (V.Y a m).rTensor P t ∈ S) ∧
    (∀ b m t, t ∈ S → (W.Y b m).lTensor M t ∈ S) := by
  let S := FieldImage.span ((R).Y z)
  have h (a : M ⊗[ℂ] P) (m : ℤ) (t : M ⊗[ℂ] P) (ht : t ∈ S) :
      (R).Y a m t ∈ S :=
    FieldImage.stable ((R).locality a (ambient_even V W a) z (ambient_even V W z))
      (TensorVA.isField_superY R z) m ht
  constructor
  · intro a m t ht
    have e : (V.Y a m).rTensor P = (R).Y (a ⊗ₜ[ℂ] W.vacuum) m := by
      apply TensorProduct.ext'
      intro x y
      rw [LinearMap.rTensor_tmul]
      exact (tenY_left_unit V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
        a x y m).symm
    rw [e]
    exact h _ _ _ ht
  intro b m t ht
  have e : (W.Y b m).lTensor M = (R).Y (V.vacuum ⊗ₜ[ℂ] b) m := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.lTensor_tmul]
    exact (tenY_right_unit_even V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      (DSMor.mem_parity_zero_toSuper W.toPreVertexAlgebra b) x y m).symm
  rw [e]
  exact h _ _ _ ht

variable [Nontrivial (Fin n)] {k : ℂ}
  (A : VacuumCurrents (form (Fin n)) k V.vacuum)
  (B : VacuumCurrents (form (Fin n)) 1 W.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (hg : NegativeGenerated A) (hs : V.conformalVector = sugawara (data (Fin n)) A)
  (hi : (matrixAction B).Integral) (C : CartanModel W B)

include hr hw hg hs hi C in
theorem boundary_image (hv : V.vacuum ≠ 0) (ht : W.IsSimple) {κ : ℕ} (hk : k = κ)
    {z : M ⊗[ℂ] P} (hz : z ∈ piece R (A.tensor B) (((κ + 1) * (κ + 2) : ℕ) : ℂ))
    (he : project (VacuumMoments.bra V hv) z = 0) (hne : z ≠ 0)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (p : M →ₗ[ℂ] U) (hp : Function.Surjective p) (hp' : LinearMap.ker p ≤ maxGradedIdeal V) :
    LinearMap.ker (p.rTensor P) ≤ FieldImage.span ((R).Y z) := by
  let S := FieldImage.span ((R).Y z)
  obtain ⟨hl,hd⟩ := ambient_stable V W z
  have hj := vacuumFiber_ideal W S V hl
  have hzs : z ∈ S := by
    have e := FieldImage.mem ((R).Y z) 0 (R).vacuum
    rwa [show (R).Y z 0 (R).vacuum = z from ((R).creation z).1] at e
  refine tensor_ker_le W S hd p hp (hp'.trans (root_ideal V A hr hw hg hs hk _ hj ?_))
  intro i j hij
  obtain ⟨f,hf⟩ := boundary_coefficient V W A B hr hw hg hs hi C hv hk hij
  obtain ⟨hline,h0⟩ := hf z hz he hne
  have h := slice_coefficient V hj f (z := z) (vacuumFiber_project W S hd ht hzs f)
    ((κ + 1 : ℕ) : ℂ)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hline
  rw [← hc] at h h0
  have hc' : c ≠ 0 := fun e => h0 (by rw [e,zero_smul])
  simpa [smul_smul,hc'] using (vacuumFiber W S).smul_mem c⁻¹ h

end
end VOA.AffineGeneral.MatrixCurrent
