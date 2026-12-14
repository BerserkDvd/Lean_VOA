/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2GhostEnergy
import VOA.Examples.Sl2CosetRelativeAuxiliary

/-!
# Transgression of a normalized dual current

The three singular-product formulas below are for an arbitrary family
of even states in the matter algebra. The normalization is fixed by
the double pole. The residue also sees the regular (-1)-product.

The stress identity has a counterpart in Hwang and Rhedin, equation (2.14).
Here the primitive also satisfies every relative zero-mode constraint.
See Notes/RelativeComparison.md for the distinction between the complexes.
-/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite AffineVOA
open Module (End)
open scoped TensorProduct
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {V : SuperVertexAlgebra M} {k : ℂ} (A : AffineSl2Action V k)

structure DualCurrent where
  P : Fin 3 → M
  wt : ∀ b, P b ∈ V.grading 1
  even : ∀ b, P b ∈ V.parity 0
  simple : ∀ a b, mode (V.Y (A.current a)) 0 (P b) =
    -∑ j : Fin 3, fabc a j b • P j
  double : ∀ a b, mode (V.Y (A.current a)) 1 (P b) =
    if a = b then V.vacuum else 0
  high : ∀ a b n, 2 ≤ n → mode (V.Y (A.current a)) n (P b) = 0

namespace DualCurrent
variable {A} (P : DualCurrent A)

def primitive : M ⊗[ℂ] Sl2GhostSpace := ∑ b, P.P b ⊗ₜ[ℂ] bGhost b
def quad : M := ∑ b, mode (V.Y (A.current b)) (-1) (P.P b)

theorem weight : P.primitive ∈ TensorVA.tenGrading V sl2GhostSVA 2 := by
  have he : (1 : ℂ) + 1 = 2 := by norm_num
  apply Submodule.sum_mem
  intro b _
  rw [← he]
  exact tmul_mem_tenGrading_add _ _ (P.wt b) (bGhost_weight b)

theorem odd : P.primitive ∈ TensorVA.tenParity V sl2GhostSVA 1 := by
  apply Submodule.sum_mem
  intro b _
  apply TensorVA.tmul_mem_tenParity _ _ (P.even b)
  rw [sub_zero]; exact bGhost_odd b

theorem degree : P.primitive ∈ matterGhostGrading M (-1) :=
  Submodule.sum_mem _ fun b _ => tmul_mem_matterGhostGrading M _ (bGhost_ghost b)

private theorem residue_term (a b : Fin 3) :
    TensorVA.rawCoeff V sl2GhostSVA (A.current a) (cGhost a) (-1)
      (P.P b ⊗ₜ[ℂ] bGhost b) =
      (if a = b then mode (V.Y (A.current a)) (-1) (P.P b) ⊗ₜ[ℂ] sl2GhostSVA.vacuum
        else 0) +
      (∑ j : Fin 3, fabc a j b • P.P j) ⊗ₜ[ℂ] ghostBilinear b a +
      (if a = b then V.vacuum ⊗ₜ[ℂ] mode (sl2GhostSVA.Y (cGhost a)) (-2) (bGhost b)
        else 0) := by
  rw [rawCurrentCharge_tmul]
  rw [finsum_eq_sum_of_support_subset _ (s := ({-1, 0, 1} : Finset ℤ))]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [sub_self, neg_zero, zero_sub,
      show (-1 - 1 : ℤ) = -2 by omega, cGhost_bGhost_product _ _ 0 (by omega),
      P.simple, P.double, cGhost_negOne_bGhost, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      neg_neg, and_true, add_assoc]
    by_cases h : a = b <;> simp [h]
  · intro n hn
    by_contra hmem
    change n ∉ ({-1, 0, 1} : Finset ℤ) at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    change _ ≠ 0 at hn
    apply hn
    dsimp only
    by_cases hd : n < -1
    · rw [cGhost_bGhost_product _ _ _ (by omega), ite_eq_right (by omega), TensorProduct.tmul_zero]
    · rw [P.high _ _ n (by omega), TensorProduct.zero_tmul]

/-- The coadjoint simple pole cancels the cubic ghost contribution. -/
private theorem cancel :
    (∑ b : Fin 3, ∑ a : Fin 3, (∑ j : Fin 3, fabc a j b • P.P j) ⊗ₜ[ℂ]
      ghostBilinear b a) + (∑ j : Fin 3, P.P j ⊗ₜ[ℂ] ghostCurrent j) = 0 := by
  apply eq_neg_iff_add_eq_zero.mp
  simp only [ghostCurrent, ghostCurrentCoefficient, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fabc_antisymm a j, neg_smul, TensorProduct.neg_tmul]

/-- State identity, valid before imposing relative conditions. -/
theorem charge : semiInfiniteQ A P.primitive =
    P.quad ⊗ₜ[ℂ] sl2GhostSVA.vacuum + V.vacuum ⊗ₜ[ℂ] stress := by
  have e (b : Fin 3) : semiInfiniteQ A (P.P b ⊗ₜ[ℂ] bGhost b) =
      mode (V.Y (A.current b)) (-1) (P.P b) ⊗ₜ[ℂ] sl2GhostSVA.vacuum +
      (∑ a : Fin 3, (∑ j : Fin 3, fabc a j b • P.P j) ⊗ₜ[ℂ] ghostBilinear b a) +
      V.vacuum ⊗ₜ[ℂ] mode (sl2GhostSVA.Y (cGhost b)) (-2) (bGhost b) +
      P.P b ⊗ₜ[ℂ] ghostCurrent b := by
    rw [semiInfiniteQ_eq_modeCharges, Module.End.mul_apply, TensorVA.kappaTen_tmul,
      (TensorVA.parGr V).koszulOp_homog 1 (P.even b), koszul_zero_right,
      one_smul, LinearMap.add_apply]
    simp only [matterModeCharge, LinearMap.sum_apply, P.residue_term, cubicModeCharge,
      TensorProduct.map_tmul, LinearMap.id_apply, ghostBRSTState_zero_bGhost,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [primitive, map_sum, e, Finset.sum_add_distrib]
  rw [eq_neg_of_add_eq_zero_left P.cancel, quad, stress]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  abel

theorem b_closed (a : Fin 3) : antighostZero V a P.primitive = 0 := by
  rw [primitive, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hb : mode (sl2GhostSVA.Y (bGhost a)) 0 (bGhost b) = 0 := by
    simpa using! ghostGenerator_nonneg_product a b 0 0 0 (by omega)
  rw [antighostZero_tmul a (P.even b), hb, TensorProduct.tmul_zero, smul_zero]

theorem relative (B : TranslatedAffineSl2Action V k)
    (hV : TensorVA.ParityCompatible V) (hg : TensorVA.TensorGradingHyp V sl2GhostSVA)
    (p : DualCurrent B.toAffineSl2Action) :
    p.primitive ∈ relativeCarrier B.toAffineSl2Action := by
  rw [mem_relativeCarrier]
  refine ⟨fun a => ?_, p.b_closed⟩
  rw [← semiInfiniteQ_antighostZero_of_translation B hV hg, LinearMap.add_apply,
    Module.End.mul_apply, Module.End.mul_apply, p.b_closed, map_zero, zero_add, p.charge,
    map_add, antighostZero_tmul _ V.vacuum_parity, b_stress _ _ le_rfl,
    ite_eq_right zero_ne_one, TensorProduct.tmul_zero, smul_zero, add_zero]
  have hq : p.quad ∈ V.parity 0 := Submodule.sum_mem _ fun a _ =>
    V.parity_mode _ (B.current_even a) _ (p.even a) (-1)
  rw [antighostZero_tmul a hq, (sl2GhostSVA.creation _).2 0 le_rfl,
    TensorProduct.tmul_zero, smul_zero]

end DualCurrent
end
end VOA.RelativeEnergy
