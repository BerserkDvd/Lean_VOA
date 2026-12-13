/-
Copyright (c) 2026 Fedor K. Popov and Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2CosetConcreteVOA
import VOA.Examples.Sl2DiagonalQuotient

/-!
# The diagonal coset VOA at arbitrary noncritical levels

Generalizes the construction in Sl2CosetConcreteVOA to any pair of
ordinary VOAs whose conformal vectors agree with the Sugawara states of
their sl₂ actions. No generation or simplicity hypothesis is needed.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VOA.Sl2DiagonalQuotient

open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete
open Module (End)
open scoped TensorProduct

noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N) {k l : ℂ}
  (A : AffineSl2Action V.toPreVertexAlgebra.toSuper k)
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)

local notation "V₀" => V.toPreVertexAlgebra.toSuper
local notation "W₀" => W.toPreVertexAlgebra.toSuper
local notation "S" => TensorVA.tensorSVA V₀ W₀ (voaParityCompatible V)
  (voaParityCompatible W) (voaTensorGradingHyp V W)
local notation "D" => TranslatedAffineSl2Action.toAffineSl2Action (diagonal V W A B)
local notation "T" => TranslatedAffineSl2Action.translation (diagonal V W A B)

theorem tensorEven : (S).parity 0 = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x with
  | tmul x y =>
    exact TensorVA.tmul_mem_tenParity V₀ W₀
      (show x ∈ (V₀).parity 0 from Submodule.mem_top)
      (show y ∈ (W₀).parity 0 from Submodule.mem_top)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

private theorem grade_zero : (V₀).grading 0 = ℂ ∙ (V₀).vacuum := by
  change V.toPreVertexAlgebra.gradingC 0 = _
  rw [← show ((0 : ℤ) : ℂ) = 0 by simp, PreVertexAlgebra.gradingC_intCast]
  exact V.vacuum_grade

theorem tensorGradeZero : (S).grading 0 = ℂ ∙ (S).vacuum := by
  change TensorVA.tenGrading V₀ W₀ 0 = ℂ ∙ ((V₀).vacuum ⊗ₜ[ℂ] (W₀).vacuum)
  rw [tenGrading_zero_eq V₀ W₀ (voaNatSupported V) (voaNatSupported W)]
  apply le_antisymm
  · intro x hx
    refine TensorVA.tenSub_induction (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c) ?_ hx
    intro x hx y hy
    rw [grade_zero V, Submodule.mem_span_singleton] at hx
    rw [grade_zero W, Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    rw [Submodule.mem_span_singleton]
    exact ⟨c * d, by simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, mul_comm]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact TensorVA.tmul_mem_tenSub (V₀).vacuum_mem (W₀).vacuum_mem

theorem tensorNat : DSMor.NatSupported (S).grading :=
  natSupported_tensorSVA _ _ _ _ _ (voaNatSupported V) (voaNatSupported W)

variable (hk : k + 2 ≠ 0) (hl : l + 2 ≠ 0) (hd : k + l + 2 ≠ 0)
  (ha : sugawaraState A = V.conformalVector) (hb : sugawaraState B = W.conformalVector)

local notation "ω" => tensorCosetConformalState A B hk hl hd (voaParityCompatible V)
  (voaParityCompatible W) (voaTensorGradingHyp V W)
local notation "cc" => V.centralCharge + W.centralCharge - 3 * (k + l) / (k + l + 2)

include ha hb in
theorem difference : (ω).val = tensorConformal V W - sugawaraState D := by
  change tensorSugawaraState A B - sugawaraState D = _
  rw [tensorSugawaraState, ha, hb]
  rfl

include ha hb in
theorem difference_virasoro (m n : ℤ) :
    ⁅mode ((S).Y (ω).val) (m + 1), mode ((S).Y (ω).val) (n + 1)⁆ =
      ((m : ℂ) - n) • mode ((S).Y (ω).val) (m + n + 1) +
      if m + n = 0 then (((m : ℂ) ^ 3 - m) / 12 * (cc)) •
        (1 : End ℂ (M ⊗[ℂ] N)) else 0 := by
  let L : ℤ → End ℂ (M ⊗[ℂ] N) := fun n => mode ((S).Y (tensorConformal V W)) (n + 1)
  let R : ℤ → End ℂ (M ⊗[ℂ] N) := fun n => mode ((S).Y (sugawaraState D)) (n + 1)
  have he := difference V W A B hk hl hd ha hb
  have hc : ∀ m n, R m * (L n - R n) = (L n - R n) * R m := by
    intro m n
    have h := sugawara_mode_coset_mode_commute D T (ω).property (m + 1) (n + 1)
    rw [he, map_sub, mode_sub] at h
    exact h
  rw [he, map_sub, mode_sub, mode_sub, mode_sub]
  exact virasoro_difference_of_commute L R (V.centralCharge + W.centralCharge)
    (3 * (k + l) / (k + l + 2)) (tensorConformal_virasoro V W)
    (sugawara_virasoro D T hd) hc m n

include ha hb in
theorem difference_mode {i : ℤ} (hi : 0 ≤ i) (x : cosetSubspace D) :
    mode ((S).Y (ω).val) i x.val = mode ((S).Y (tensorConformal V W)) i x.val := by
  rw [difference V W A B hk hl hd ha hb, map_sub, mode_sub, LinearMap.sub_apply,
    sugawara_mode_coset D T x.property i hi, sub_zero]

/-- The actual conformal vertex algebra on the diagonal commutant. -/
def diagonalCosetVOA (ha : sugawaraState A = V.conformalVector)
    (hb : sugawaraState B = W.conformalVector) : VertexOperatorAlgebra (cosetSubspace D) where
  toPreVertexAlgebra := cosetVertexAlgebraOf D T (tensorEven V W) (tensorNat V W)
  conformalVector := ω
  conformal_mem := by
    change (ω).val ∈ (S).grading ((2 : ℤ) : ℂ)
    rw [Int.cast_ofNat]
    exact tensorCosetConformalState_weight _ _ _ _ _ _ _ _
  centralCharge := cc
  virasoro := by
    intro m n
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have h := congrArg (fun f : End ℂ (M ⊗[ℂ] N) => f x.val)
      (difference_virasoro V W A B hk hl hd ha hb m n)
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul] at h ⊢
    by_cases hmn : m + n = 0
    · simpa only [ite_eq_left hmn, LinearMap.smul_apply, Module.End.one_apply,
        Submodule.coe_smul, cosetY_mode_coe] using! h
    · simpa only [ite_eq_right hmn, LinearMap.zero_apply, Submodule.coe_zero,
        cosetY_mode_coe] using! h
  L0_grading := by
    intro n x hx
    apply Subtype.ext
    exact (difference_mode V W A B hk hl hd ha hb (i := 1) (by decide) x).trans
      (tensorConformal_L0 V W (n : ℂ) x hx)
  translation := by
    intro x
    have h : mode ((S).Y (ω).val) 0 x.val = (T).T x.val :=
      (difference_mode V W A B hk hl hd ha hb le_rfl x).trans
        (congrArg (fun f : End ℂ (M ⊗[ℂ] N) => f x.val) (tensorConformal_zero_mode V W))
    have ht : (S).Y (mode ((S).Y (ω).val) 0 x.val) = deriv ((S).Y x.val) := by
      rw [h]
      exact translation_state T x.val
    funext j
    apply LinearMap.ext
    intro y
    exact Subtype.ext (congrArg (fun f : FormalDist (End ℂ (M ⊗[ℂ] N)) => f j y.val) ht)
  vacuum_grade := cosetVertexAlgebraOf_vacuum_grade D T _ _ (tensorGradeZero V W)
  positivity := cosetVertexAlgebraOf_positivity D T _ _

end
end VOA.Sl2DiagonalQuotient
