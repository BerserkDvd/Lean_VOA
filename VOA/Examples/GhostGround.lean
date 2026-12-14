/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GhostSystem
import VOA.Core.TensorVOA
import VOA.Examples.RelativeEnergy

/-! # Removing the ghost ground-state degeneracy -/

namespace VOA.RelativeEnergy
open SympFerm Ghost
open VOA.RelativeCochain.Spectral
open Module (End)
open scoped TensorProduct
noncomputable section

/-- In one pair the only weight-zero letter is the undifferentiated c. -/
theorem zero_letter {l : SFWord} (hl : ghWeight l = 0) {p : ℕ × Fin 2}
    (hp : p ∈ l) : p = (0,1) := by
  have h := ghModeWt_le_of_mem hp
  rw [hl] at h
  obtain ⟨k,i⟩ := p
  fin_cases i
  · simp [ghModeWt, ghWt] at h
  · simpa [ghModeWt, ghWt] using h

/-- The projection 1 - c₀b₀ sends every weight-zero state to the vacuum line. -/
theorem one_pair {x : FockSF} (hx : x ∈ gradingGh 0) (hb : ghField 0 (-1) x = 0) :
    x ∈ Submodule.span ℂ {vacSF} := by
  let P : End ℂ FockSF := 1 - ghField 1 0 * ghField 0 (-1)
  have hp : gradingGh 0 ≤ (Submodule.span ℂ {vacSF}).comap P := by
    rw [gradingGh, Submodule.span_le]
    rintro _ ⟨l,hl,rfl⟩
    have hw : ghWeight l = 0 := by exact_mod_cast (show (ghWeight l : ℂ) = 0 from hl)
    change P (stWordSF l) ∈ Submodule.span ℂ {vacSF}
    match l with
    | [] =>
      change stWordSF [] - ghField 1 0 (annBase (0,1) (stWordSF [])) ∈ _
      rw [annBase_stWordSF_nil, map_zero, sub_zero]
      exact Submodule.subset_span (Set.mem_singleton vacSF)
    | [a] =>
      have h : a = (0,1) := zero_letter hw (by simp)
      subst a
      change stWordSF [(0,1)] - ghField 1 0 (annBase (0,1) (stWordSF [(0,1)])) ∈ _
      rw [annBase_stWordSF_cons, annBase_stWordSF_nil, ite_eq_left rfl, one_smul,
        mul_zero, sub_zero]
      change stWordSF [(0,1)] - ghField 1 0 vacSF ∈ _
      rw [ghField_zero_vac, stWordSF_singleton, sub_self]
      exact Submodule.zero_mem _
    | a :: b :: l =>
      have h : a = b := (zero_letter hw (by simp : a ∈ a :: b :: l)).trans
        (zero_letter hw (by simp : b ∈ a :: b :: l)).symm
      rw [stWordSF_cons, ι_mul_stWordSF_eq_zero _ _ (by simp [h]), map_zero]
      exact Submodule.zero_mem _
  have e : P x = x := by
    change x - ghField 1 0 (ghField 0 (-1) x) = x
    rw [hb, map_zero, sub_zero]
  exact e ▸ (show P x ∈ Submodule.span ℂ {vacSF} from hp hx)

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Removing a parity sign on the matter leg is justified by involutivity. -/
theorem unsigned (V : SuperVertexAlgebra M) (b : End ℂ N) {x : M ⊗[ℂ] N}
    (h : TensorProduct.map ((TensorVA.parGr V).koszulOp 1) b x = 0) :
    b.lTensor M x = 0 := by
  rw [TensorVA.koszulOp_one] at h
  have e : (BRST.sgn V).rTensor N (TensorProduct.map (BRST.sgn V) b x) =
      b.lTensor M x := by
    clear h
    induction x using TensorProduct.inductionOn with
    | tmul => simp [BRST.sgn_sgn]
    | add _ _ i j => simp only [map_add, i, j]
  rw [← e, show TensorProduct.map (BRST.sgn V) b x = 0 from h, map_zero]

/-- Strip the last ghost vacuum by evaluating arbitrary first-leg coefficients. -/
theorem strip {x : M ⊗[ℂ] FockSF}
    (hw : ∀ g : M →ₗ[ℂ] ℂ, left g x ∈ gradingGh 0)
    (hb : (ghField 0 (-1)).lTensor M x = 0) :
    ∃ v : M, x = v ⊗ₜ[ℂ] vacSF := by
  obtain ⟨ε,hn⟩ := Module.Projective.exists_dual_eq_one ℂ
    (show vacSF ≠ 0 from (one_ne_zero : (1 : FockSF) ≠ 0))
  refine ⟨right ε x, sub_eq_zero.mp (left_zero ?_)⟩
  intro g
  rw [map_sub, left_pure, ← pair, sub_eq_zero]
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (one_pair (hw g) (by rw [← left_action, hb, map_zero]))
  rw [← ha, map_smul, hn, smul_eq_mul, mul_one]

end
end VOA.RelativeEnergy
