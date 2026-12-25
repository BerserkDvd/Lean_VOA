/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetWeylEnergy
import VOA.Examples.TypeACosetWeylPolynomial
import VOA.Examples.WNTwoLabelHighest

/-!
# The dimensions of the multiplicity spaces of `V^k(F) ⊗ M`

Let `F` be an irreducible finite-dimensional representation of `𝔰𝔩_N` with the highest weight `λ`,
`M_w` a spectral flow of a level-one algebra, and `μ` a dominant weight with
`∑_i μ_i = ∑_i λ_i + ∑_i w_i`.

**Theorem** (`finrank_weylMultiplicity`).  At every irrational level `k` the highest weight vectors
of weight `μ` of the diagonal currents of `V^k(F) ⊗ M_w`, graded by the degree, are counted by the
character with the two labels `−μ ∘ rev` and `−λ ∘ rev` (`Examples.WNTwoLabelCount`).

The proof: the Weyl module is induced, so `F ⊗ M_w` is a complement of the images of the creation
modes of the diagonal currents (`AffineGeneral.WeylTensor`).  At an irrational level the vectors
killed by the positive modes are another complement (`isCompl_flowWeylDiag`).  So the highest weight
vectors are as many as those of `F ⊗ M_w` for the zero modes, and these are counted in
`Examples.WNTwoLabelHighest`.

## Main declarations

* `flowRep`, `tensor_flowAction_eq`, `op_zero_bottom`, `degree_bottom`, `mem_highest_flow`.
* **`isCompl_flowWeylDiag`**, **`finrank_weylMultiplicity`**.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl TypeAWeyl.Action WeakModule
open scoped TensorProduct
open Module (End finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ) (hk : k + (slD n).h ≠ 0)
  {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-! ## §1  The zero modes on `F ⊗ M_w` -/

variable (σ) in
/-- The zero modes of the diagonal currents on `F ⊗ M_w`. -/
def flowRep (x : sl (Fin (n + 2)) ℂ) : End ℂ (F ⊗[ℂ] V) :=
  (σ x).rTensor V + ((flowCur C hi w).op 0 x).lTensor F

/-- The action of the matrix units on `M_w`, by the zero modes of the currents. -/
theorem flowAction_eq (i j : Fin (n + 2)) (y : V) : (flowAction B w).E i j y =
    (flowCur C hi w).op 0 (matrixRoot i j) y + (if i = j then mean w else 0) • y := by
  rw [flowAction_E]
  by_cases h : i = j
  · subst h
    have h1 : (flowCur C hi w).op 0 (matrixRoot i i) y = _ := flowCur_axis C hi w i 0 y
    rw [h1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, sub_self, mean]
    change B.op 0 (axis i) y + _ = _
    module
  · rw [flowCur_root C hi w h, zero_add, ite_eq_right h, ite_eq_right h]

omit [FiniteDimensional ℂ F] in
/-- The action of the matrix units on `F ⊗ M_w`, by the zero modes of the currents. -/
theorem tensor_flowAction_eq (a : ℂ) (i j : Fin (n + 2)) (t : F ⊗[ℂ] V) :
    (((repAction σ).shift a).tensor (flowAction B w)).E i j t =
      flowRep C hi w σ (matrixRoot i j) t + (if i = j then a + mean w else 0) • t := by
  induction t with
  | add t t' h h' => rw [map_add, map_add, h, h', smul_add]; abel
  | tmul e y =>
    rw [tensor_E_tmul, flowAction_eq C hi w, Action.shift_E, repAction_E, flowRep,
      LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    split_ifs
    · module
    · module

omit [FiniteDimensional ℂ F] in
/-- The bottom tensored with `M_w` intertwines the zero modes. -/
theorem op_zero_bottom (x : sl (Fin (n + 2)) ℂ) (t : F ⊗[ℂ] V) :
    (flowWeylDiag C hi w k σ).op 0 x ((weylBottom (slD n).invariant σ).rTensor V t) =
      (weylBottom (slD n).invariant σ).rTensor V (flowRep C hi w σ x t) := by
  induction t with
  | add t t' h h' => simp only [map_add, h, h']
  | tmul e y =>
    have h1 := (weylBottom_isBottomMap (slD n).invariant (k := k) σ).zero_mode x e
    have h2 := flowWeylDiag_tmul C hi w k 0 x (weylBottom (slD n).invariant σ e) y
    refine h2.trans ?_
    rw [h1]
    rfl

omit [FiniteDimensional ℂ F] in
/-- The degree of the bottom tensored with `M_w`. -/
theorem degree_bottom (t : F ⊗[ℂ] V) :
    weylFlowDegree W B w k σ ((weylBottom (slD n).invariant σ).rTensor V t) =
      (weylBottom (slD n).invariant σ).rTensor V ((flowDegree W B w).lTensor F t) := by
  induction t with
  | add t t' h h' => simp only [map_add, h, h']
  | tmul e y =>
    rw [LinearMap.rTensor_tmul, weylFlowDegree, sumOp_tmul, LinearMap.neg_apply,
      weylRep_ell0_bottom, neg_zero, TensorProduct.zero_tmul, zero_add, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul]

/-! ## §2  The dimensions -/

variable {lam μ : Fin (n + 2) → ℤ} {φ : F} (hE : (repAction σ).Irreducible)
  (hφ : IsHighestVector σ lam φ) (hirr : ∀ q : ℚ, k ≠ q)

omit [FiniteDimensional ℂ F] in
include hE hφ in
theorem rep_integral : ((repAction σ).shift (mean lam)).Integral :=
  (irreducible_shift hE (mean lam)).integral hφ.isHighest hφ.ne_zero

omit [FiniteDimensional ℂ F] in
include hirr in
theorem level_one_ne : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0 := fun h =>
  hirr (-(n + 2) - 1) (by push_cast at h ⊢; linear_combination h)

/-- The highest weight vectors of `F ⊗ M_w` in terms of the zero modes of the currents. -/
theorem mem_highest_flow (hm : mean μ = mean lam + mean w) (d : ℕ) (t : F ⊗[ℂ] V) :
    t ∈ (((repAction σ).shift (mean lam)).tensor (flowAction B w)).highest
      (tensorRange F ((flowGraded C hi w).piece d)) μ ↔
        (∀ r s, r < s → flowRep C hi w σ (matrixRoot r s) t = 0) ∧
          (∀ i, flowRep C hi w σ (axis i) t = ((μ i : ℂ) - mean μ) • t) ∧
            (flowDegree W B w).lTensor F t = (d : ℂ) • t := by
  have h1 : t ∈ tensorRange F ((flowGraded C hi w).piece d) ↔
      (flowDegree W B w).lTensor F t = (d : ℂ) • t := by
    have h := mem_tensorRange_eigenspace (M := F) (T := flowDegree W B w) (a := ((d : ℤ) : ℂ))
      (t := t)
    rwa [Int.cast_natCast] at h
  have h2 : ∀ i, (((repAction σ).shift (mean lam)).tensor (flowAction B w)).E i i t =
      (μ i : ℂ) • t ↔ flowRep C hi w σ (axis i) t = ((μ i : ℂ) - mean μ) • t := fun i => by
    rw [tensor_flowAction_eq C hi w, ite_eq_left rfl, ← hm, sub_smul, eq_sub_iff_add_eq]
    rfl
  constructor
  · rintro ⟨ht, hd, hu⟩
    refine ⟨fun r s hrs => ?_, fun i => (h2 i).mp (hd i), h1.mp ht⟩
    have h3 := hu r s hrs
    rwa [tensor_flowAction_eq C hi w, ite_eq_right hrs.ne, zero_smul, add_zero] at h3
  · rintro ⟨hu, hd, ht⟩
    refine ⟨h1.mpr ht, fun i => (h2 i).mpr (hd i), fun r s hrs => ?_⟩
    rw [tensor_flowAction_eq C hi w, ite_eq_right hrs.ne, zero_smul, add_zero]
    exact hu r s hrs

include hz hE hφ hirr in
/-- **At an irrational level the singular vectors of the diagonal currents** are a complement of the
images of the creation modes. -/
theorem isCompl_flowWeylDiag : IsCompl (singular (flowWeylDiag C hi w k σ))
    (creations (flowWeylDiag C hi w k σ)).image :=
  (flowWeylDiag_grading C hi w k (level_ne hirr) hz (rep_integral hE hφ)).isCompl_singular
    (flowWeylDiag_integral C hi w k (rep_integral hE hφ))
      fun q hq => hirr (q - 1) (by push_cast; linear_combination hq)

include hE hφ hirr in
/-- **The dimensions of the multiplicity spaces**, at an irrational level: the highest weight
vectors of weight `μ` and degree `d` in `V^k(F) ⊗ M_w` are counted by the character with the two
labels `−μ ∘ rev` and `−λ ∘ rev`. -/
theorem finrank_weylMultiplicity (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r)
    (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) (d : ℕ) :
    (finrank ℂ (weylMultiplicity C hi w k σ μ ⊓ weylFlowPiece C hi w k hk hz d :
      Submodule ℂ (WeylModule (slD n).invariant k σ ⊗[ℂ] V)) : ℤ) =
        twoLabelCount (labelWeight (dualWeight μ)) (labelWeight (dualWeight lam))
          (d - extremalDegree w (μ - lam)) := by
  have hp : weylFlowPiece C hi w k hk hz d = (weylFlowDegree W B w k σ).eigenspace (d : ℂ) := by
    ext u
    exact ⟨fun hu => End.mem_eigenspace_iff.mpr (weylFlowDegree_piece C hi w k hk hz hu),
      fun hu => mem_weylFlowPiece C hi w k hk hz (End.mem_eigenspace_iff.mp hu)⟩
  have hop := flowWeylDiag_grading C hi w k hk hz (rep_integral hE hφ)
  obtain ⟨θ, h1, h0⟩ := exists_weylTensor_projection (slD n).invariant (k := k) (ρ := σ)
    (creations (flowCur C hi w))
  have hc := weylTensor_isCompl (slD n).invariant (k := k) (ρ := σ) (creations (flowCur C hi w))
  have hQ : ∀ t : F ⊗[ℂ] V, t ∈ (((repAction σ).shift (mean lam)).tensor (flowAction B w)).highest
      (tensorRange F ((flowGraded C hi w).piece d)) μ ↔
        (∀ r s, r < s → flowRep C hi w σ (matrixRoot r s) t = 0) ∧
          (∀ i, flowRep C hi w σ (axis i) t = ((μ i : ℂ) - mean μ) • t) ∧
            (flowDegree W B w).lTensor F t = (d : ℂ) • t := fun t =>
    mem_highest_flow C hi w (mean_add hμ) d t
  have h2 := finrank_highest_eigenspace (isCompl_flowWeylDiag C hi w k hz hE hφ hirr) h1 h0
    hc.sup_eq_top (op_zero_bottom C hi w k)
    (hop.degree_comm fun d u hu => weylFlowDegree_piece C hi w k hk hz hu) (degree_bottom w k)
    (D := (d : ℂ)) hQ
  rw [hp, h2]
  exact finrank_highest_tensor_flow C hi w (irreducible_shift hE (mean lam)) hφ.isHighest
    hφ.ne_zero hdom hμ d

end

end VOA.DSSln
