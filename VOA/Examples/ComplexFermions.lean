/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2SemiInfiniteGhostCAR

/-!
# Finite systems of charged fermions

The two generating states have integral weights (1,0). This choice of grading
keeps the usual integral weights on neutral bilinears. The products and their
Koszul signs come from the vertex superalgebra of tensor powers of one bc pair.
-/

namespace VOA.ComplexFermion
open Sl2SemiInfinite
open scoped TensorProduct
noncomputable section

variable {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Singular products of charged fermions, in vertex-algebra mode numbering. -/
structure Family (ι : Type*) [DecidableEq ι] (W : SuperVertexAlgebra V) where
  translation : TranslationCovariant W
  gen : ι → Fin 2 → V
  odd : ∀ i a, gen i a ∈ W.parity 1
  weight : ∀ i a, gen i a ∈ W.grading (if a = 0 then 1 else 0)
  product : ∀ i j a b (n : ℤ), 0 ≤ n →
    mode (W.Y (gen i a)) n (gen j b) =
      if i = j ∧ a + 1 = b ∧ n = 0 then W.vacuum else 0

/-- One pair from the exterior Fock construction. -/
def single : Family (Fin 1) Ghost.bcGhostSVA where
  translation := translationCovariant_bcGhostSVA
  gen _ a := SympFerm.stWordSF [((0, a) : ℕ × Fin 2)]
  odd _ a := SympFerm.stWordSF_mem_evenOdd [((0, a) : ℕ × Fin 2)]
  weight _ a := by
    fin_cases a
    · rw [Ghost.stWordSF_singleton]
      exact Ghost.b_mem_gradingGh_one
    · rw [Ghost.stWordSF_singleton]
      exact Ghost.c_mem_gradingGh_zero
  product i j a b n hn := by
    have hij := Subsingleton.elim i j
    change Ghost.YGh _ (-n - 1) _ = _
    rw [Ghost.YGh_word, ghostWord_single_field]
    by_cases hn0 : n = 0
    · subst n
      simp only [neg_zero, zero_sub]
      rw [Ghost.ghField, ite_eq_right (by omega)]
      change SympFerm.annBase (0, a + 1)
        (SympFerm.stWordSF [((0, b) : ℕ × Fin 2)]) = _
      rw [SympFerm.annBase_stWordSF_cons, SympFerm.annBase_stWordSF_nil]
      by_cases hab : a + 1 = b
      · simp [hij, hab, SympFerm.stWordSF_nil]
        rfl
      · simp [hij, hab]
    · have hz := ghField_lt_neg_one_zero a (j := -n - 1) (by omega) [b]
      simp only [List.map_cons, List.map_nil] at hz
      rw [hz, ite_eq_right (by tauto)]

/-- A realization with the tensor-product hypotheses needed to add further pairs. -/
structure Model (n : ℕ) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  W : SuperVertexAlgebra V
  compatible : TensorVA.ParityCompatible W
  supported : DSMor.NatSupported W.grading
  nonzero : W.vacuum ≠ 0
  fields : Family (Fin n) W

attribute [instance] Model.add Model.mod

def onePair : Model 1 where
  V := SympFerm.FockSF
  W := Ghost.bcGhostSVA
  compatible := DSMor.parityCompatible_bcGhostSVA
  supported := DSMor.natSupported_bcGhostSVA
  nonzero := (one_ne_zero : (1 : SympFerm.FockSF) ≠ 0)
  fields := single

/-- Adjoin one independent pair on the left, including both orders of the
mixed product. The right field on a left fermion carries a Koszul sign. -/
def Model.cons {n : ℕ} (A : Model 1) (B : Model n) : Model (n+1) :=
  let hg := DSMor.tensorGradingHyp_of_natSupported A.W B.W A.supported B.supported
  { V := A.V ⊗[ℂ] B.V
    W := TensorVA.tensorSVA A.W B.W A.compatible B.compatible hg
    compatible := parityCompatible_tensorSVA _ _ _ _ _
    supported := natSupported_tensorSVA _ _ _ _ _ A.supported B.supported
    nonzero := tensorSVA_vacuum_ne_zero _ _ _ _ _ A.nonzero B.nonzero
    fields := {
      translation := translationCovariant_tensorSVA A.fields.translation B.fields.translation
        A.compatible B.compatible hg
      gen := Fin.cons (fun a => A.fields.gen 0 a ⊗ₜ[ℂ] B.W.vacuum)
        (fun i a => A.W.vacuum ⊗ₜ[ℂ] B.fields.gen i a)
      odd := by
        intro i a
        cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
        · apply TensorVA.tmul_mem_tenParity A.W B.W (A.fields.odd 0 a)
          rw [sub_self]
          exact B.W.vacuum_parity
        · rename_i i
          apply TensorVA.tmul_mem_tenParity A.W B.W A.W.vacuum_parity
          rw [sub_zero]
          exact B.fields.odd i a
      weight := by
        intro i a
        cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
        · have h := tmul_mem_tenGrading_add A.W B.W (A.fields.weight 0 a) B.W.vacuum_mem
          rw [add_zero] at h
          exact h
        · rename_i i
          have h := tmul_mem_tenGrading_add A.W B.W A.W.vacuum_mem (B.fields.weight i a)
          rw [zero_add] at h
          exact h
      product := by
        intro i j a b m hm
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_inj, Fin.succ_ne_zero,
            Ne.symm (Fin.succ_ne_zero _), false_and, ite_false, mode_apply] <;>
          change TensorVA.tenY A.W B.W _ (-m-1) _ = _
        · have h := A.fields.product 0 0 a b m hm
          rw [mode_apply] at h
          rw [tenY_left_unit, h]
          simp only [true_and]
          split <;> first | rfl | exact TensorProduct.zero_tmul _ _
        · rw [tenY_left_unit, TensorVA.Ycoeff_vacuum_neg A.W _ (by omega),
            TensorProduct.zero_tmul]
        · rename_i i
          rw [tenY_right_unit_parity A.W B.W (B.fields.odd i a) (A.fields.odd 0 b),
            TensorVA.Ycoeff_vacuum_neg B.W _ (by omega), TensorProduct.tmul_zero, smul_zero]
        · rename_i i j
          have h := B.fields.product i j a b m hm
          rw [mode_apply] at h
          rw [tenY_right_unit, h]
          split <;> first | rfl | exact TensorProduct.tmul_zero _ _ } }

/-- The tensor power of exactly `n+1` charged pairs. -/
def fock : (n : ℕ) → Model (n+1)
  | 0 => onePair
  | n+1 => onePair.cons (fock n)

namespace Family
variable {W : SuperVertexAlgebra V} (F : Family ι W)

abbrev ψ (i : ι) := F.gen i 0
abbrev χ (i : ι) := F.gen i 1

/-- Canonical anticommutation relations in all modes. -/
theorem car (i j : ι) (a b : Fin 2) (m n : ℤ) :
    mode (W.Y (F.gen i a)) m * mode (W.Y (F.gen j b)) n +
      mode (W.Y (F.gen j b)) n * mode (W.Y (F.gen i a)) m =
      if i = j ∧ a + 1 = b ∧ m + n + 1 = 0 then LinearMap.id else 0 := by
  have h := F.translation.mode_commutator_bound (F.odd i a) (F.odd j b) 1
    (fun r hr => by rw [F.product i j a b r (by omega), ite_eq_right (by omega)]) m n
  simp only [koszul_one_one, neg_smul, one_smul, sub_neg_eq_add,
    Finset.sum_range_one, gBinom_zero, Nat.cast_zero, sub_zero] at h
  rw [h, F.product i j a b 0 le_rfl]
  by_cases hp : i = j ∧ a + 1 = b
  · rw [ite_eq_left (by tauto), W.vacuum_Y, mode_apply, FormalDist.one_apply]
    by_cases hmn : m + n + 1 = 0
    · rw [ite_eq_left (by omega), ite_eq_left (by tauto)]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by tauto)]
  · rw [ite_eq_right (by tauto), map_zero, mode_zero, ite_eq_right (by tauto)]

end Family

end
end VOA.ComplexFermion
