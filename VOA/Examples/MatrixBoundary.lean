/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixRootLine
import VOA.Examples.MatrixResonanceBound
import VOA.Representation.MatrixExtreme

/-!
# Root weights at the first possible obstruction

A nonzero initial tensor at the bound has every multiple qα of a root
among its right coefficients. Each of those spaces in the right factor
is a ground line. Its dual coordinate can be chosen independently of the tensor.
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
variable [Nontrivial (Fin n)] {P : Type*} [AddCommGroup P] [Module ℂ P]
  {k : ℂ} (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
  (A : VacuumCurrents (form (Fin n)) k V.vacuum)
  (B : VacuumCurrents (form (Fin n)) 1 W.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (hg : NegativeGenerated A) (hs : V.conformalVector = sugawara (data (Fin n)) A)
  (hi : (matrixAction B).Integral) (C : CartanModel W B)
local notation "G" => V.toPreVertexAlgebra.toSuper.grading
local notation "H" => W.toPreVertexAlgebra.toSuper.grading

omit [Nontrivial (Fin n)] in
theorem weight_sum {S : Submodule ℂ M} {w : Wt} (h : (matrixAction A).Occurs S w) :
    ∑ i, w i = 0 := by
  obtain ⟨y,hy,hne⟩ := h
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_zero,Int.cast_sum]
  apply smul_left_injective ℂ hne
  dsimp only
  rw [Finset.sum_smul, zero_smul]
  calc
    _ = ∑ i : I, A.op 0 (axis i) y := Finset.sum_congr rfl fun i _ => (hy.2 i).symm
    _ = 0 := by rw [← LinearMap.sum_apply, ← map_sum, axis_sum, map_zero, LinearMap.zero_apply]

include hr hw hg hs hi in
theorem primary_root {κ d : ℕ} (hk : k = κ)
    {z : M ⊗[ℂ] P}
    (hz : z ∈ TensorVA.tenSub (G (κ + 1 : ℕ)) (H ((d : ℂ) - (κ + 1 : ℕ))))
    (hne : z ≠ 0)
    (hp : ∀ m : ℤ, 0 < m → ∀ a, (A.left W.vacuum).op m a z = 0)
    (h0 : ∀ a, (A.left W.vacuum).op 0 a z = -(B.right V.vacuum).op 0 a z)
    {i j : I} (hij : i ≠ j) :
    (matrixAction B).Occurs (LinearMap.range (rightCoefficients z)) (rootCharge i j (κ + 1)) := by
  obtain ⟨le,hn,hb,hc,hbound⟩ := primary_coefficients V W A B hr hw hg hs hk hz hne hp h0
  let := W.toPreVertexAlgebra.toSuper.finrank ((d : ℂ) - (κ + 1 : ℕ))
  let := Submodule.finiteDimensional_of_le le
  refine hi.root_of_casimir hb hn ?_ (fun _ h => weight_sum W B h) (by omega) ?_ hij.symm
  · rintro w ⟨x,hx,hx'⟩
    exact hbound w x hx hx'
  intro x hx
  rw [hc x hx, Nat.cast_succ, add_sub_cancel_right]

omit [Nontrivial (Fin n)] in
include hi C in
theorem ground_coordinate {i j : I} (hij : i ≠ j) (q : ℕ) :
    let w := rootCharge i j q
    let S := H ((↑(q * (q + 1) : ℕ) : ℂ) - q)
    ∃ f : P →ₗ[ℂ] ℂ, (∀ x ∈ (matrixAction B).space S w, x ≠ 0 → f x ≠ 0) ∧
      ∀ b y, y ∈ S → f ((matrixAction B).E b b y) = (w b : ℂ) • f y := by
  let r : ℂ := (↑(q * (q + 1) : ℕ) : ℂ) - q
  let := W.toPreVertexAlgebra.toSuper.finrank r
  apply hi.dual_weight (grade_stable W B C.real C.one r)
  have er : r = (groundEnergy (rootCharge i j q) : ℂ) := by
    rw [charge_energy hij]
    unfold r
    push_cast
    ring
  rw [er, show H (groundEnergy (rootCharge i j q)) =
    W.grading (groundEnergy (rootCharge i j q)) from W.toPreVertexAlgebra.gradingC_intCast _]
  apply C.ground
  simp [rootCharge, root, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

end
end VOA.AffineGeneral.MatrixCurrent
