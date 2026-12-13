/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.SlnSimple
import VOA.AffineGeneral.Sl3Instance

/-!
# The highest and lowest roots of sl₃

The raising operators generate the adjoint representation from the lowest
root vector. The centralizer of the highest coroot is the Cartan subalgebra.
-/

namespace VOA.AffineSl3

open LieAlgebra.SpecialLinear
noncomputable section

theorem highest_ne_zero : e12 ≠ 0 := by
  intro h
  have e := root_pairings.2.2
  rw [h, map_zero, LinearMap.zero_apply] at e
  exact zero_ne_one e

private theorem root_relations :
    ⁅e1, e12⁆ = 0 ∧ ⁅e2, e12⁆ = 0 ∧
    ⁅e1, f12⁆ = -f2 ∧ ⁅e2, f12⁆ = f1 ∧
    ⁅e1, h1⁆ = (-2 : ℂ) • e1 ∧ ⁅e2, h2⁆ = (-2 : ℂ) • e2 ∧
    ⁅h1 + h2, e12⁆ = (2 : ℂ) • e12 ∧ ⁅h1 + h2, f12⁆ = (-2 : ℂ) • f12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [sl_bracket, Ring.lie_def, e1, e2, e12, f1, f2, f12, h1, h2,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.single, Fin.reduceFinMk, Fin.mk.injEq,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem highest_weights :
    ⁅h1 + h2, e12⁆ = (2 : ℂ) • e12 ∧ ⁅h1 + h2, f12⁆ = (-2 : ℂ) • f12 :=
  root_relations.2.2.2.2.2.2

theorem lowest_cyclic {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : Sl3 →ₗ[ℂ] M) (h : F f12 = 0)
    (hs : ∀ a b : Sl3, ⁅a, e12⁆ = 0 → F b = 0 → F ⁅a, b⁆ = 0) :
    ∀ x, F x = 0 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, _⟩ := root_relations
  have hf1 := hs e2 _ r2 h
  have hf2 := hs e1 _ r1 h
  rw [r4] at hf1
  rw [r3, map_neg, neg_eq_zero] at hf2
  have hh1 := hs e1 _ r1 hf1
  have hh2 := hs e2 _ r2 hf2
  rw [e1_f1] at hh1
  rw [e2_f2] at hh2
  have he1 := hs e1 _ r1 hh1
  have he2 := hs e2 _ r2 hh2
  rw [r5, map_smul, smul_eq_zero, or_iff_right (by norm_num : (-2 : ℂ) ≠ 0)] at he1
  rw [r6, map_smul, smul_eq_zero, or_iff_right (by norm_num : (-2 : ℂ) ≠ 0)] at he2
  have he := hs e1 _ r1 he2
  rw [e1_e2] at he
  intro x
  rw [← reconstruct x, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  fin_cases i <;> simp [generator, he1, he2, he, hf1, hf2, h, hh1, hh2]

theorem centralizer_highest_coroot (a : Sl3) (ha : ⁅h1 + h2, a⁆ = 0) :
    a ∈ Submodule.span ℂ {h1, h2} := by
  have h (i j : Fin 3) := congrArg (fun b : Sl3 => b.val i j) ha
  have h01 := h 0 1
  have h12 := h 1 2
  have h02 := h 0 2
  have h10 := h 1 0
  have h21 := h 2 1
  have h20 := h 2 0
  norm_num [sl_bracket, Ring.lie_def, h1, h2, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.single, Fin.reduceFinMk, Fin.mk.injEq, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide] at h01 h12 h02 h10 h21 h20
  have e02 : a.val 0 2 = 0 := h02
  have e20 : a.val 2 0 = 0 := by linear_combination -h20 / 2
  rw [← reconstruct a]
  apply Submodule.sum_mem
  intro i _
  fin_cases i
  · simp [coordinates, h01]
  · simp [coordinates, h12]
  · simp [coordinates, e02]
  · simp [coordinates, h10]
  · simp [coordinates, h21]
  · simp [coordinates, e20]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert h1 _))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem h1 rfl))

end
end VOA.AffineSl3
