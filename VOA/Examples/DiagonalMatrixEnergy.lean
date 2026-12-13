/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixEnergyRange
import VOA.Examples.CosetStressModes

/-!
# The diagonal Sugawara operator

Comparing with the ambient grading operator proves the current
commutator for every mode. On primary states the same operator
is the matrix Casimir divided by twice the shifted level.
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
variable (U : SuperVertexAlgebra M) (A : VacuumCurrents (form (Fin n)) k U.vacuum)
  (H : TranslationCovariant U) (he : ∀ x, x ∈ U.parity 0) (hr : Realized U A)
  (h1 : ∀ a, A.op (-1) a U.vacuum ∈ U.grading 1)

def sugawaraEnergy : End ℂ M := mode (U.Y (sugawara D A)) 1

omit [Nontrivial (Fin n)] [NeZero n] in
include hr h1 in
theorem weight_shift (m : ℤ) (a : L) (d : ℂ) (x : M) (hx : x ∈ U.grading d) :
    A.op m a x ∈ U.grading (d - m) := by
  have e := U.grading_mode _ (h1 a) _ hx m
  rw [hr, show 1 + d - m - 1 = d - m by ring] at e
  exact e

include H he hr h1 in
theorem energy_of_difference (hk : 0 < (k + N).re) (hi : (matrixAction A).Integral)
    (hg : DSMor.NatSupported U.grading) (ω : M)
    (hω : ∀ d x, x ∈ U.grading d → mode (U.Y ω) 1 x = d • x)
    (hc : ω - sugawara D A ∈ A.invariants) : CurrentEnergy U A (sugawaraEnergy U A) where
  positive := hk
  integral := hi
  supported := hg
  shift := weight_shift U A hr h1
  grade d x hx := by
    have h2 : sugawara D A ∈ U.grading 2 := by
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro i _
      have g := weight_shift U A hr h1 (-1) ((D).basis i) _ _ (h1 ((D).dual i))
      rwa [show (1:ℂ) - ((-1:ℤ):ℂ) = 2 by norm_num] at g
    have e := U.grading_mode _ h2 _ hx 1
    rw [show 2 + d - ((1:ℤ):ℂ) - 1 = d by push_cast; ring] at e
    exact e
  comm m a x := by
    have c := H.mode_commutator_bound (he (A.op (-1) a U.vacuum)) (he (ω - sugawara D A))
      0 (fun j _ => by rw [hr j a]; exact hc j (Int.natCast_nonneg j) a) m 1
    simp only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty,
      sub_eq_zero, hr m a, map_sub, mode_sub] at c
    have hx : x ∈ ⨆ d, U.grading d := by rw [U.isInternal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction U.grading (motive := fun x =>
      sugawaraEnergy U A (A.op m a x) = A.op m a (sugawaraEnergy U A x) - (m:ℂ) • A.op m a x) hx
      ?_ (by simp) ?_
    swap
    · intro u v hu hv
      rw [map_add, map_add, map_add, map_add, hu, hv, smul_add]
      abel
    intro d y hy
    have e := congrArg (fun f : End ℂ M => f y) c
    simp only [Module.End.mul_apply, LinearMap.sub_apply, hω d y hy,
      hω _ _ (weight_shift U A hr h1 m a d y hy), map_sub, map_smul, sub_smul] at e
    unfold sugawaraEnergy
    linear_combination (norm := module) e
  primary x hp := by
    unfold sugawaraEnergy
    erw [sugawara_primary D U H he A hr hp, smul_inv_smul₀
      (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (show k + (D).h ≠ 0 by
        intro e
        exact hk.ne' (congrArg Complex.re e)))]
    rw [change_basis D (fun a b => A.op 0 b (A.op 0 a x))]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact (matrixAction A).cas_apply x
    · intro; constructor <;> intros <;> simp
    · intro; constructor <;> intros <;> simp
  vanishes _ hx := sugawara_zero D U H he A hr hx 1 (by decide)

end

variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
  (X : VacuumCurrents (form (Fin n)) k V.vacuum)
  (Y : VacuumCurrents (form (Fin n)) l W.vacuum)
local notation "T" => ambient V W
local notation "J" => X.tensor Y

theorem diagonal_energy (ha : Realized V.toPreVertexAlgebra.toSuper X)
    (hb : Realized W.toPreVertexAlgebra.toSuper Y)
    (hx : WeightOne V X) (hy : WeightOne W Y)
    (hi : (matrixAction X).Integral) (hj : (matrixAction Y).Integral)
    (hk : 0 < (k + l + N).re) (hc : cosetOmega D V W X Y ∈ (J).invariants) :
    CurrentEnergy T J (sugawaraEnergy T J) := by
  refine energy_of_difference T J (ambient_translation V W) (ambient_even V W)
    (tensor_realized V W X Y ha hb) ?_ hk (integral_tensor X Y hi hj)
    (natSupported_tensorSVA _ _ _ _ _ (voaNatSupported V) (voaNatSupported W))
    (tensorConformal V W) (tensorConformal_L0 V W) hc
  intro a
  erw [tensor_tmul X Y (-1) a V.vacuum W.vacuum]
  apply Submodule.add_mem
  · have h := tmul_mem_tenGrading_add V.toPreVertexAlgebra.toSuper
      W.toPreVertexAlgebra.toSuper (hx a) W.toPreVertexAlgebra.toSuper.vacuum_mem
    rw [add_zero] at h
    exact h
  have h := tmul_mem_tenGrading_add V.toPreVertexAlgebra.toSuper
    W.toPreVertexAlgebra.toSuper V.toPreVertexAlgebra.toSuper.vacuum_mem (hy a)
  rw [zero_add] at h
  exact h

end
end VOA.AffineGeneral.MatrixCurrent
