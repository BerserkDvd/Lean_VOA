/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.CoreFixCommutative
import VOA.Examples.Sl2SemiInfiniteGhostCAR
import VOA.Examples.Sl2SemiInfiniteTranslation
import VOA.Gauging.PositiveEnergy

/-!
# Vertex superalgebras with translation, and their tensor products

`Space` bundles a vertex superalgebra with its translation operator, the compatibility of parity
and weight, and the positivity of weights. These are the data that tensor products need.

## Main definitions and results

* `Space`, with `Space.tensor` and `unitSpace`, the vertex algebra `ℂ`.
* `tensor_mode_add`, `tensor_mode_add_parity`: the action of states of the two factors.
* `weight_zero_le`, `weight_zero_tensor`: weight zero of a tensor product. One of the factors must
  have real weights, since `i` and `-i` could otherwise add up to zero.
-/

namespace VOA.AffineGeneral.Gauging

open Sl2SemiInfinite
open scoped TensorProduct

noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- A vertex superalgebra with the data used to form tensor products. -/
structure Space (M : Type*) [AddCommGroup M] [Module ℂ M] where
  /-- The vertex superalgebra. -/
  va : SuperVertexAlgebra M
  /-- The translation operator, which is determined by the fields. -/
  cov : TranslationCovariant va
  par : TensorVA.ParityCompatible va
  pos : PositiveEnergy va.grading

/-- The tensor product. -/
def Space.tensor (U : Space M) (W : Space N) : Space (M ⊗[ℂ] N) where
  va := TensorVA.tensorSVA U.va W.va U.par W.par (U.pos.tensorGradingHyp W.pos)
  cov := translationCovariant_tensorSVA U.cov W.cov _ _ _
  par := parityCompatible_tensorSVA _ _ _ _ _
  pos := U.pos.tenGrading W.pos

variable {U : Space M} {W : Space N}

/-- The vertex algebra `ℂ`. -/
def unitSpace : Space ℂ where
  va := (PreVertexAlgebra.ofCommAlgebra ℂ).toSuper
  cov :=
    { T := 0
      vacuum_zero := rfl
      covariant := fun u m => by
        rw [zero_mul, mul_zero, sub_zero]
        change 0 = (m + 1) • PreVertexAlgebra.constMulField ℂ u (m + 1)
        by_cases h : m + 1 = 0
        · rw [h, zero_smul]
        · rw [PreVertexAlgebra.constMulField_apply, ite_eq_right h, smul_zero] }
  par := DSMor.parityCompatible_toSuper _
  pos := .of_natSupported (DSMor.natSupported_toSuper _ fun _ hn =>
    PreVertexAlgebra.gradingZero_of_ne ℂ hn.ne)

theorem unitSpace_vacuum : unitSpace.va.vacuum = (1 : ℂ) := rfl

theorem unitSpace_natSupported :
    DSMor.NatSupported unitSpace.va.grading :=
  DSMor.natSupported_toSuper _ fun _ hn => PreVertexAlgebra.gradingZero_of_ne ℂ hn.ne

theorem Space.tensor_vacuum_ne_zero (hU : U.va.vacuum ≠ 0) (hW : W.va.vacuum ≠ 0) :
    (U.tensor W).va.vacuum ≠ 0 :=
  tensorSVA_vacuum_ne_zero U.va W.va U.par W.par (U.pos.tensorGradingHyp W.pos) hU hW

/-- A state of weight one in the first factor does not cancel against a state of the second. -/
theorem eq_zero_of_tensor_add (hW : W.va.vacuum ≠ 0) {a : M} (ha : a ∈ U.va.grading 1) {b : N}
    (h : a ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] b = 0) : a = 0 := by
  obtain ⟨ε, hε⟩ := Module.Projective.exists_dual_eq_one ℂ hW
  have h1 := congrArg ((TensorProduct.rid ℂ M).toLinearMap ∘ₗ LinearMap.lTensor M ε) h
  simp only [map_add, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hε, one_smul, map_zero] at h1
  refine Submodule.disjoint_def.mp
    (U.va.isInternal.submodule_iSupIndep.pairwiseDisjoint one_ne_zero) a ha ?_
  rw [eq_neg_of_add_eq_zero_left h1]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ U.va.vacuum_mem)

/-- The field of a sum of states of the two factors, the second one even. -/
theorem tensor_mode_add (a : M) {b : N} (hb : b ∈ W.va.parity 0) (n : ℤ) (x : M) (y : N) :
    mode ((U.tensor W).va.Y (a ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] b)) n (x ⊗ₜ[ℂ] y) =
      mode (U.va.Y a) n x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] mode (W.va.Y b) n y := by
  rw [map_add, mode_add, LinearMap.add_apply]
  exact congrArg₂ (· + ·) (tenY_left_unit U.va W.va a x y (-n - 1))
    (tenY_right_unit_even U.va W.va hb x y (-n - 1))

/-- The same for a second summand of parity `p`, acting on a state of parity `q`. -/
theorem tensor_mode_add_parity (a : M) {p q : ZMod 2} {b : N} (hb : b ∈ W.va.parity p) (n : ℤ)
    {x : M} (hx : x ∈ U.va.parity q) (y : N) :
    mode ((U.tensor W).va.Y (a ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] b)) n (x ⊗ₜ[ℂ] y) =
      mode (U.va.Y a) n x ⊗ₜ[ℂ] y + koszul p q • (x ⊗ₜ[ℂ] mode (W.va.Y b) n y) := by
  rw [map_add, mode_add, LinearMap.add_apply]
  exact congrArg₂ (· + ·) (tenY_left_unit U.va W.va a x y (-n - 1))
    (tenY_right_unit_parity U.va W.va hb hx y (-n - 1))

/-- Weight zero of a tensor product when one of the factors has real weights. -/
theorem weight_zero_le
    (hr : (∀ h, U.va.grading h ≠ ⊥ → h.im = 0) ∨ ∀ h, W.va.grading h ≠ ⊥ → h.im = 0) :
    (U.tensor W).va.grading 0 ≤ TensorVA.tenSub (U.va.grading 0) (W.va.grading 0) := by
  refine iSup_le fun a => ?_
  by_cases ha : U.va.grading a = ⊥
  · rw [ha, DSMor.tenSub_bot_left]
    exact bot_le
  by_cases hb : W.va.grading (0 - a) = ⊥
  · rw [hb, DSMor.tenSub_bot_right]
    exact bot_le
  have h1 := U.pos.nonneg a ha
  have h2 := W.pos.nonneg _ hb
  have h3 : a.im = 0 := hr.elim (fun h => h a ha) fun h => by
    have := h _ hb
    rwa [zero_sub, Complex.neg_im, neg_eq_zero] at this
  rw [zero_sub, Complex.neg_re] at h2
  obtain rfl : a = 0 := Complex.ext (le_antisymm (neg_nonneg.mp h2) h1) h3
  rw [sub_zero]

/-- If the vacuum spans weight zero in both factors, and one of the factors has real weights, the
vacuum spans weight zero in the tensor product. -/
theorem weight_zero_tensor (hU : U.va.grading 0 ≤ Submodule.span ℂ {U.va.vacuum})
    (hW : W.va.grading 0 ≤ Submodule.span ℂ {W.va.vacuum})
    (hr : (∀ h, U.va.grading h ≠ ⊥ → h.im = 0) ∨ ∀ h, W.va.grading h ≠ ⊥ → h.im = 0) :
    (U.tensor W).va.grading 0 ≤ Submodule.span ℂ {(U.tensor W).va.vacuum} :=
  (weight_zero_le hr).trans fun x hx => by
    refine TensorVA.tenSub_induction (motive := fun x => x ∈ Submodule.span ℂ
      {U.va.vacuum ⊗ₜ[ℂ] W.va.vacuum}) (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) (fun _ _ => Submodule.smul_mem _ _) (fun a ha b hb => ?_) hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hU ha)
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp (hW hb)
    exact Submodule.mem_span_singleton.mpr ⟨d * c, by
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]⟩

/-- Natural weights are real. -/
theorem im_eq_zero_of_natSupported {G : ℂ → Submodule ℂ M} (hG : DSMor.NatSupported G) (h : ℂ)
    (hh : G h ≠ ⊥) : h.im = 0 := by
  by_contra hne
  exact hh (hG h (by rintro ⟨n, rfl⟩; exact hne (Complex.natCast_im n)))

end
end VOA.AffineGeneral.Gauging
