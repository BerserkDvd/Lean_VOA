/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixEnergyRange
import VOA.Examples.DiagonalMatrixEnergy
import VOA.Examples.Sl2DiagonalQuotient
import VOA.Core.CurrentProjection

/-!
# Lifting diagonal invariants and their vacuum coefficients

A surjective map of first factors descends to a surjection on the
full current kernels when the source satisfies the energy criterion.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl Sl2SemiInfinite Sl2CosetConcrete
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [Nontrivial (Fin n)] [NeZero n]
  {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  {k l : ℂ}
local notation "I" => Fin n
local notation "L" => sl (Fin n) ℂ
local notation "N" => (Fintype.card (Fin n) : ℂ)
local notation "D" => data I

section
variable (U : SuperVertexAlgebra M) (V : SuperVertexAlgebra P)
  (A : VacuumCurrents (form (Fin n)) k U.vacuum)
  (B : VacuumCurrents (form (Fin n)) k V.vacuum)
  (Q : M →ₗ[ℂ] P) (h0 : Q U.vacuum = V.vacuum)
  (hm : ∀ x m y, Q (mode (U.Y x) m y) = mode (V.Y (Q x)) m (Q y))
  (hc : ∀ m a x, Q (A.op m a x) = B.op m a (Q x))

omit [NeZero n] in
include hm hc h0 in
theorem energy_map (x : M) :
    Q (sugawaraEnergy U A x) = sugawaraEnergy V B (Q x) := by
  unfold sugawaraEnergy
  rw [hm]
  simp only [sugawara, map_smul, map_sum, hc, h0]

include hm hc h0 in
theorem lift_invariant (h : CurrentEnergy U A (sugawaraEnergy U A))
    (hb : CurrentEnergy V B (sugawaraEnergy V B)) (hs : Function.Surjective Q)
    {y : P} (hy : y ∈ B.invariants) : ∃ x ∈ A.invariants, Q x = y := by
  obtain ⟨x,rfl⟩ := hs y
  refine h.lift Q (fun a ha => ?_) ?_
  · rw [energy_map U V A B Q h0 hm hc, ha, map_zero]
  rw [energy_map U V A B Q h0 hm hc, hb.vanishes _ hy]

end

open DiagonalProjection VacuumMoments

section
variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
  (X : VacuumCurrents (form (Fin n)) k V.vacuum)
  (Y : VacuumCurrents (form (Fin n)) l W.vacuum)
local notation "T" => ambient V W
local notation "J" => X.tensor Y

variable {L' : Type*} [AddCommGroup L'] [Module ℂ L'] (Z : VertexOperatorAlgebra L')
  (X' : VacuumCurrents (form (Fin n)) k Z.vacuum) (q : M →ₗ[ℂ] L')
  (h0 : q V.vacuum = Z.vacuum)
  (hc : ∀ m a x, q (X.op m a x) = X'.op m a (q x))

omit [Nontrivial (Fin n)] [NeZero n] in
include hc in
theorem tensor_current_map (m : ℤ) (a : L) (x : M ⊗[ℂ] P) :
    q.rTensor P ((J).op m a x) = (X'.tensor Y).op m a (q.rTensor P x) := by
  induction x with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul x y => rw [tensor_tmul, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, tensor_tmul, hc]

omit [Nontrivial (Fin n)] [NeZero n] in
include h0 in
theorem bra_tensor (hv : V.vacuum ≠ 0) (hz : Z.vacuum ≠ 0)
    (hgr : ∀ i x, x ∈ V.grading i → q x ∈ Z.grading i) (x : M ⊗[ℂ] P) :
    project (bra Z hz) (q.rTensor P x) = project (bra V hv) x := by
  induction x with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul a b => rw [LinearMap.rTensor_tmul, project_tmul, project_tmul, bra_map V hv hz h0 hgr]

include h0 hc in
theorem lift_projection (hv : V.vacuum ≠ 0) (hz : Z.vacuum ≠ 0)
    (hgr : ∀ i x, x ∈ V.grading i → q x ∈ Z.grading i)
    (hs : Function.Surjective q)
    (hm : ∀ x m y, q.rTensor P (mode ((T).Y x) m y) =
      mode ((ambient Z W).Y (q.rTensor P x)) m (q.rTensor P y))
    (h : CurrentEnergy T J (sugawaraEnergy T J))
    (h' : CurrentEnergy (ambient Z W) (X'.tensor Y)
      (sugawaraEnergy (ambient Z W) (X'.tensor Y)))
    (y : (X'.tensor Y).invariants) :
    ∃ x : (J).invariants, project (bra V hv) x.val = project (bra Z hz) y.val := by
  have ht : q.rTensor P (V.vacuum ⊗ₜ[ℂ] W.vacuum) = Z.vacuum ⊗ₜ[ℂ] W.vacuum := by
    rw [LinearMap.rTensor_tmul, h0]
  obtain ⟨x,hx,e⟩ := lift_invariant T (ambient Z W) J (X'.tensor Y) (q.rTensor P) ht hm
    (tensor_current_map V W X Y Z X' q hc) h h' (LinearMap.rTensor_surjective P hs) y.property
  refine ⟨⟨x,hx⟩,?_⟩
  exact (bra_tensor V Z q h0 hv hz hgr x).symm.trans (congrArg (project (bra Z hz)) e)

end
end
end VOA.AffineGeneral.MatrixCurrent
