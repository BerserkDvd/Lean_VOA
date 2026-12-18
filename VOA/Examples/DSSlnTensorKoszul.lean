/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnTensorRight
import VOA.Examples.DSSlnScreeningKoszul
import VOA.Core.KoszulSlotsTensor

/-!
# The first elimination for the complex with a second factor

Let the complex of `𝔰𝔩_N` on `V` be freely generated, and let `L` carry currents of `𝔰𝔩_N`, as
in `Examples.DSSlnTensorRight`.  The differential `Q` of the zero character on `V ⊗ L` computes
the semi-infinite cohomology of the strictly upper triangular currents of the diagonal action.
As for the complex of `V` alone, the ghosts `b` and their images under `Q` can be eliminated: with
`hatTen` the span of the vectors `x ⊗ y`, `x` in the span of the monomials in the hatted
currents of the lower triangular matrices of `V` and the ghosts `c`,

* every closed vector is a closed vector of `hatTen` plus an exact vector (`closed_decomp_ten`);
* a vector of `hatTen` that is exact is the differential of a vector of `hatTen`
  (`exact_hatTen`).

## The proof

The image of the ghost `b_rs ⊗ 𝟙` under `Q` is `Q b_rs ⊗ 𝟙 + 𝟙 ⊗ b_rs`, the hatted current of
`V` plus the current of `L`.  Its creation modes and those of `b_rs ⊗ 𝟙`, applied to the
vectors `(hatted monomial) ⊗ y`, `y` in a basis of `L`, give a basis of `V ⊗ L`
(`Core.KoszulSlotsTensor`): the second factor is a spectator for the freeness of the first.
The differential pairs these letters exactly, and preserves `hatTen`, so the homotopy of
`Core.KoszulSlots` applies.

## Main declarations

* `DSSln.mode_right_tmul_even'` — the modes of `𝟙 ⊗ z`, `z` even, on any pure tensor.
* `DSSln.Data.slotUχ`, `slotUχ_comm`, `slotB_commχ` — the letters for any character.
* `DSSln.Data.tensorRight_Q_b`, `slotUχ_tensorRight`, `slotB_tensorRight` — the letters of the
  tensor product.
* `DSSln.Data.hatTen`, `Q_mem_hatTen`, `hypTen` — the hypotheses of the reduction.
* `DSSln.Data.closed_decomp_ten`, `exact_hatTen` — **the first elimination.**
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots
open TensorVA (mode_left_tmul mode_right_tmul)
open scoped TensorProduct
open Module (End)

noncomputable section

theorem finsum_mem_submodule {ι X : Type*} [AddCommGroup X] [Module ℂ X] (p : Submodule ℂ X)
    (F : ι → X) (hF : ∀ i, F i ∈ p) : (∑ᶠ i, F i) ∈ p := by
  classical
  by_cases hfin : (Function.support F).Finite
  · rw [finsum_eq_sum_of_support_subset F (s := hfin.toFinset)
      (fun i hi => Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hi))]
    exact Submodule.sum_mem _ fun i _ => hF i
  · rw [finsum_of_infinite_support hfin]
    exact p.zero_mem

/-! ## §1  The letters for any character -/

section Letters

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- The creation mode of the image of a ghost `b` under the differential of the character
`χ`. -/
def Data.slotUχ (χ : ℂ) (l : Slot N) : End ℂ M :=
  mode (W.Y (D.Q χ (D.b (ofLex l).1.i (ofLex l).1.j))) (-((ofLex l).2 : ℤ) - 1)

theorem Data.slotUχ_one (l : Slot N) : D.slotUχ 1 l = D.slotU l := rfl

theorem Data.slotUχ_comm (χ : ℂ) (l : Slot N) (y : M) :
    D.Q χ (D.slotUχ χ l y) = D.slotUχ χ l (D.Q χ y) := by
  have hp : D.Q χ (D.b (ofLex l).1.i (ofLex l).1.j) ∈ W.parity 0 := by
    have h := D.Q_parity χ (D.b_odd (ofLex l).1.i (ofLex l).1.j)
    rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h
  rw [Data.slotUχ, D.Q_mode_even χ hp, D.QQ_b, map_zero, mode_zero, LinearMap.zero_apply,
    zero_add]

theorem Data.slotB_commχ (χ : ℂ) (l : Slot N) (y : M) :
    D.Q χ (slotB W D.gen₁ l y) = D.slotUχ χ l y - slotB W D.gen₁ l (D.Q χ y) :=
  D.Q_mode_odd χ (D.b_odd (ofLex l).1.i (ofLex l).1.j) y _

/-- The image of a ghost `b` under the differential of the principal character is its image
under that of the zero character plus a multiple of the vacuum. -/
theorem Data.Q_one_b (p q : Fin N) :
    D.Q 1 (D.b p q) = D.Q 0 (D.b p q) + (if p < q then chi 1 p q else 0) • W.vacuum := by
  rw [D.Q_b', D.Q_b']
  by_cases h : p < q
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, chi, chi]
    split_ifs <;> simp
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_smul, add_zero]

end Letters

/-! ## §2  The span of the hatted monomials with coefficients -/

section HatTen

variable {A : Type*} (B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : SuperVertexAlgebra A} {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ)

/-- **The span of the vectors `x ⊗ y`**, `x` in the span of the hatted monomials of the first
factor. -/
def Data.hatTen : Submodule ℂ (A ⊗[ℂ] B) :=
  Submodule.span ℂ {v | ∃ x ∈ D.hatSpan, ∃ y : B, v = x ⊗ₜ[ℂ] y}

variable {B}

theorem Data.tmul_mem_hatTen {x : A} (hx : x ∈ D.hatSpan) (y : B) :
    x ⊗ₜ[ℂ] y ∈ D.hatTen B :=
  Submodule.subset_span ⟨x, hx, y, rfl⟩

/-- The span of the tensor products of the hatted monomials with a basis of the second
factor. -/
theorem Data.inert_eq_hatTen {β : Type*} (bL : Module.Basis β ℂ B) :
    inert (fun q : Idx₂ N × β => D.hatState q.1.1 q.1.2 ⊗ₜ[ℂ] bL q.2) = D.hatTen B := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨q, rfl⟩
    exact D.tmul_mem_hatTen (Submodule.subset_span ⟨q.1, rfl⟩) _
  · rintro _ ⟨x, hx, y, rfl⟩
    have hy : y ∈ Submodule.span ℂ (Set.range bL) := by
      rw [bL.span_eq]
      exact Submodule.mem_top
    have key : ∀ x ∈ D.hatSpan, ∀ y ∈ Submodule.span ℂ (Set.range bL), x ⊗ₜ[ℂ] y ∈
        inert (fun q : Idx₂ N × β => D.hatState q.1.1 q.1.2 ⊗ₜ[ℂ] bL q.2) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact Submodule.subset_span ⟨(j, i), rfl⟩
        | zero =>
          rw [TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        | add p q _ _ hp hq =>
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem _ hp hq
        | smul c p _ hp =>
          rw [TensorProduct.tmul_smul]
          exact Submodule.smul_mem _ _ hp
      | zero =>
        intro y _
        rw [TensorProduct.zero_tmul]
        exact Submodule.zero_mem _
      | add p q _ _ hp hq =>
        intro y hy
        rw [TensorProduct.add_tmul]
        exact Submodule.add_mem _ (hp y hy) (hq y hy)
      | smul c p _ hp =>
        intro y hy
        rw [← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (hp y hy)
    exact key x hx y hy

end HatTen

/-! ## §3  The letters of the tensor product -/

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hL : TensorVA.ParityCompatible L)
  (hg : TensorVA.TensorGradingHyp V L)

/-- The modes of an even state of the second factor on any pure tensor. -/
theorem mode_right_tmul_even' {z : B} (hz : z ∈ L.parity 0) (n : ℤ) (x : A) (y : B) :
    mode ((TensorVA.tensorSVA V L hV hL hg).Y (V.vacuum ⊗ₜ[ℂ] z)) n (x ⊗ₜ[ℂ] y) =
      x ⊗ₜ[ℂ] mode (L.Y z) n y := by
  rw [mode_tmul_of_even V L hV hL hg V.vacuum hz, finsum_eq_single _ (0 : ℤ)]
  · rw [NPCalc.vacuum_mode, ite_eq_left (by norm_num), add_zero]
  · intro m hm
    rw [NPCalc.vacuum_mode, ite_eq_right (by omega), TensorProduct.zero_tmul]

variable {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ) (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → B) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)

/-- **The image of a ghost `b ⊗ 𝟙` under the differential of the tensor product**: the image in
the first factor plus the current of the second. -/
theorem Data.tensorRight_Q_b (χ : ℂ) {p q : Fin N} (h : p < q) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q χ
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).b p q) =
      D.Q χ (D.b p q) ⊗ₜ[ℂ] L.vacuum + V.vacuum ⊗ₜ[ℂ] b p q := by
  have hC : ∀ r s t u : Fin N,
      (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).C r s
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).b t u) =
      D.C r s (D.b t u) ⊗ₜ[ℂ] L.vacuum := by
    intro r s t u
    change mode ((TensorVA.tensorSVA V L hV hL hg).Y
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).c r s)) (-1)
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).b t u) = _
    rw [Data.tensorRight_c, Data.tensorRight_b, mode_left_tmul]
  rw [Data.Q_b, ite_eq_left h, D.Q_b, ite_eq_left h, Data.tensorRight_Jchi]
  simp only [hC]
  rw [← TensorProduct.sum_tmul, ← TensorProduct.sum_tmul, TensorProduct.sub_tmul,
    TensorProduct.sub_tmul]
  abel

/-- The operators of the second factor in the letters of the tensor product: the creation modes
of the currents, shifted by the character. -/
def Data.slotL (l : Slot N) : End ℂ B :=
  mode (L.Y (b (ofLex l).1.i (ofLex l).1.j -
    chi 1 (ofLex l).1.i (ofLex l).1.j • L.vacuum)) (-((ofLex l).2 : ℤ) - 1)

/-- **The creation modes of the images of the ghosts `b`**, for the zero character, in the
tensor product. -/
theorem Data.slotUχ_tensorRight (l : Slot N) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).slotUχ 0 l =
      uTen D.slotU (Data.slotL L b) l := by
  have hz : b (ofLex l).1.i (ofLex l).1.j - chi 1 (ofLex l).1.i (ofLex l).1.j • L.vacuum ∈
      L.parity 0 :=
    Submodule.sub_mem _ (b_even _ _) (Submodule.smul_mem _ _ L.vacuum_parity)
  have hst : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).b (ofLex l).1.i (ofLex l).1.j) =
      D.Q 1 (D.b (ofLex l).1.i (ofLex l).1.j) ⊗ₜ[ℂ] L.vacuum + V.vacuum ⊗ₜ[ℂ]
        (b (ofLex l).1.i (ofLex l).1.j - chi 1 (ofLex l).1.i (ofLex l).1.j • L.vacuum) := by
    rw [Data.tensorRight_Q_b V L hV hL hg D HL ℓ' b b_even b_b 0 (ofLex l).1.lt, D.Q_one_b,
      ite_eq_left (ofLex l).1.lt, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    abel
  refine TensorProduct.ext' fun x y => ?_
  rw [Data.slotUχ, hst, map_add, mode_add, LinearMap.add_apply, mode_left_tmul,
    mode_right_tmul_even' V L hV hL hg hz, uTen_tmul]
  rfl

/-- The creation modes of the ghosts `b` in the tensor product. -/
theorem Data.slotB_tensorRight (l : Slot N) :
    slotB (TensorVA.tensorSVA V L hV hL hg)
        (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).gen₁ l =
      bTen B (slotB V D.gen₁) l := by
  refine TensorProduct.ext' fun x y => ?_
  change mode ((TensorVA.tensorSVA V L hV hL hg).Y
    ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).b (ofLex l).1.i (ofLex l).1.j))
      (-((ofLex l).2 : ℤ) - 1) (x ⊗ₜ[ℂ] y) = _
  rw [Data.tensorRight_b, mode_left_tmul, bTen, LinearMap.rTensor_tmul]
  rfl

/-! ## §4  The differential on the span -/

variable (hF : D.Free)

include hF in
/-- **The differential of the zero character preserves the span.** -/
theorem Data.Q_mem_hatTen {v : A ⊗[ℂ] B} (hv : v ∈ D.hatTen B) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 v ∈ D.hatTen B := by
  have key : ∀ v ∈ D.hatTen B,
      (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 v ∈ D.hatTen B := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, y, rfl⟩ := hv
      rw [Data.tensorRight_Q]
      refine Submodule.add_mem _ (D.tmul_mem_hatTen (D.Q_zero_mem_hatSpan hF hx) y)
        (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
          finsum_mem_submodule _ _ fun m => ?_)
      exact D.tmul_mem_hatTen (D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF r s) hx _) _
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add p q _ _ hp hq =>
      rw [map_add]
      exact Submodule.add_mem _ hp hq
    | smul c p _ hp =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ hp
  exact key v hv

/-! ## §5  The first elimination -/

include hF in
/-- The hypotheses of the reduction of `Core.KoszulSlots` for the complex of the tensor
product, at the zero character. -/
theorem Data.hypTen {β : Type*} (bL : Module.Basis β ℂ B) :
    Hyp Rule.oddToEven ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0)
      (pairOp (uTen D.slotU (Data.slotL L b)) (bTen B (slotB V D.gen₁)))
      (fun q : Idx₂ N × β => D.hatState q.1.1 q.1.2 ⊗ₜ[ℂ] bL q.2) where
  QQ := (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q_sq 0
  G0 := pairOp_zero _ _
  QG l t y _ := by
    refine pairOp_QG ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0) (fun l y => ?_)
      (fun l y => ?_) l t y
    · rw [← Data.slotUχ_tensorRight V L hV hL hg D HL ℓ' b b_even b_b]
      exact Data.slotUχ_comm _ 0 l y
    · rw [← Data.slotUχ_tensorRight V L hV hL hg D HL ℓ' b b_even b_b,
        ← Data.slotB_tensorRight V L hV hL hg D HL ℓ' b b_even b_b]
      exact Data.slotB_commχ _ 0 l y
  QS q := by
    rw [D.inert_eq_hatTen bL]
    exact Data.Q_mem_hatTen V L hV hL hg D HL ℓ' b b_even b_b hF
      (D.tmul_mem_hatTen (Submodule.subset_span ⟨q.1, rfl⟩) _)
  li := ten_linearIndependent D.slotU (slotB V D.gen₁) (Data.slotL L b)
    (fun j : Idx₂ N => D.hatState j.1 j.2) (D.koszulBasis hF)
    (fun p => D.koszulBasis_apply hF p) bL

include hF in
/-- **Every closed vector of the complex of the tensor product is a closed vector of the span
of the hatted monomials with coefficients, plus an exact vector.** -/
theorem Data.closed_decomp_ten {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0) :
    ∃ w ∈ D.hatTen B,
      (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 w = 0 ∧
      ∃ y, z - w = (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y := by
  let bL := Module.Basis.ofVectorSpace ℂ B
  have H := Data.hypTen V L hV hL hg D HL ℓ' b b_even b_b hF bL
  have htop : z ∈ total (pairOp (uTen D.slotU (Data.slotL L b)) (bTen B (slotB V D.gen₁)))
      (fun q : Idx₂ N × _ => D.hatState q.1.1 q.1.2 ⊗ₜ[ℂ] bL q.2) := by
    rw [total, ten_span_eq_top D.slotU (slotB V D.gen₁) (Data.slotL L b)
      (fun j : Idx₂ N => D.hatState j.1 j.2) (D.koszulBasis hF)
      (fun p => D.koszulBasis_apply hF p) bL]
    exact Submodule.mem_top
  obtain ⟨w, hw, hQw, y, -, hy⟩ := closed_decomp H htop hz
  rw [D.inert_eq_hatTen bL] at hw
  exact ⟨w, hw, hQw, y, hy⟩

include hF in
/-- **A vector of the span of the hatted monomials with coefficients that is exact is the
differential of a vector of the span.** -/
theorem Data.exact_hatTen {w : A ⊗[ℂ] B} (hw : w ∈ D.hatTen B) {y : A ⊗[ℂ] B}
    (h : w = (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y) :
    ∃ t ∈ D.hatTen B,
      w = (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 t := by
  let bL := Module.Basis.ofVectorSpace ℂ B
  have H := Data.hypTen V L hV hL hg D HL ℓ' b b_even b_b hF bL
  have htop : y ∈ total (pairOp (uTen D.slotU (Data.slotL L b)) (bTen B (slotB V D.gen₁)))
      (fun q : Idx₂ N × _ => D.hatState q.1.1 q.1.2 ⊗ₜ[ℂ] bL q.2) := by
    rw [total, ten_span_eq_top D.slotU (slotB V D.gen₁) (Data.slotL L b)
      (fun j : Idx₂ N => D.hatState j.1 j.2) (D.koszulBasis hF)
      (fun p => D.koszulBasis_apply hF p) bL]
    exact Submodule.mem_top
  rw [← D.inert_eq_hatTen bL] at hw
  obtain ⟨t, ht, e⟩ := exact_inert H hw htop h
  rw [D.inert_eq_hatTen bL] at ht
  exact ⟨t, ht, e⟩

end

end VOA.DSSln
