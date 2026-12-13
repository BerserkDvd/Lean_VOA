/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixIntegrable
import VOA.Examples.MatrixBoundary
import VOA.Examples.DiagonalMatrixEnergy

/-!
# Absence of positive-grade primary states in the integrable vacuum

The affine root strings bound the spread of the coordinates by the
level. The resulting norm estimate is strictly smaller than the value
forced by the Sugawara energy in positive grade.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I
local notation "L" => sl (Fin n) ℂ

open Finset

private theorem short_norm {w : Wt} {κ d : ℕ} (h : WeightBound d w)
    (hz : ∑ i, w i = 0) (hb : ∀ i j, w i - w j ≤ (κ : ℤ)) :
    normSq w ≤ (κ : ℤ) * (2 * d) := by
  have hs (i : I) : |w i| ≤ (κ : ℤ) := by
    have hn : 0 < (n : ℤ) := by exact_mod_cast NeZero.pos n
    apply abs_le.mpr
    constructor
    · have e := sum_le_sum (s := univ) fun j _ => hb j i
      rw [sum_sub_distrib,hz,sum_const,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,nsmul_eq_mul] at e
      apply le_of_mul_le_mul_left _ hn
      linarith
    have e := sum_le_sum (s := univ) fun j _ => hb i j
    rw [sum_sub_distrib,hz,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul] at e
    exact le_of_mul_le_mul_left (by linarith) hn
  apply le_trans _ (mul_le_mul_of_nonneg_left h.total (Int.natCast_nonneg κ))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hs i) (abs_nonneg _)

open Sl2CosetConcrete Sl2SemiInfinite
variable [Nontrivial (Fin n)] {k : ℂ} (V : VertexOperatorAlgebra M)
  (A : VacuumCurrents (form (Fin n)) k V.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (hg : NegativeGenerated A) (hs : V.conformalVector = sugawara (data (Fin n)) A)
local notation "G" => V.toPreVertexAlgebra.toSuper.grading

omit [Nontrivial (Fin n)] in
include hr hw hg in
theorem occurring_bound {d : ℕ} {w : Wt} (h : (matrixAction A).Occurs (G d) w) :
    WeightBound d w := by
  obtain ⟨x,hx,hne⟩ := h
  let := V.toPreVertexAlgebra.toSuper.finrank d
  obtain ⟨p,hp,he⟩ := (grade_stable V A hr hw d).project_weight w
  by_contra hn
  have hl : G d ≤ LinearMap.ker p := by
    refine (grade_bounded V A hr hw hg d).trans (iSup_le fun u =>
      iSup_le fun hu => ?_)
    exact fun y hy => LinearMap.mem_ker.mpr
      (he u (fun e => hn (e ▸ hu)) y hy)
  exact hne ((hp x hx).symm.trans (LinearMap.mem_ker.mp (hl hx.1)))

include hr hw hg hs in
theorem vacuum_energy {κ : ℕ} (hk : k = κ) :
    CurrentEnergy V.toPreVertexAlgebra.toSuper A
      (sugawaraEnergy V.toPreVertexAlgebra.toSuper A) := by
  refine energy_of_difference (n := n) (k := k) V.toPreVertexAlgebra.toSuper A
    (voaTranslation V) (fun _ => DSMor.mem_parity_zero_toSuper _ _)
    hr hw ?_ (integral_of_generated A hg) (voaNatSupported V) V.conformalVector
    (voa_L0_complex_grading V) (by erw [hs,sub_self]; exact Submodule.zero_mem _)
  rw [hk, Fintype.card_fin, Complex.add_re, Complex.natCast_re, Complex.natCast_re]
  have := NeZero.pos n
  positivity

include hr hw hg hs in
theorem no_primary {κ d : ℕ} (hk : k = κ)
    (hz : ∀ i j : I, i ≠ j → rootPower A (matrixRoot i j) (κ + 1) = 0)
    (hd : 0 < d) {x : M} (hx : x ∈ G d)
    (hp : ∀ m : ℤ, 0 < m → ∀ a, A.op m a x = 0) : x = 0 := by
  by_contra hne
  let S := G d ⊓ ⨅ m : ℤ, ⨅ _ : 0 < m, ⨅ a, LinearMap.ker (A.op m a)
  have mem (y : M) : y ∈ S ↔ y ∈ G d ∧ ∀ m : ℤ, 0 < m → ∀ a, A.op m a y = 0 := by
    simp only [S,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker]
  have hn : S ≠ ⊥ := by
    intro e
    have h := (mem x).mpr ⟨hx,hp⟩
    exact hne (by rwa [e,Submodule.mem_bot] at h)
  have stab : (matrixAction A).Stable S := by
    intro i j y hy
    obtain ⟨hy,ha⟩ := (mem y).mp hy
    refine (mem _).mpr ⟨grade_stable V A hr hw d i j y hy,?_⟩
    intro m hm a
    change A.op m a (A.op 0 (matrixRoot i j) y) = 0
    rw [A.comm, add_zero, ha m hm, ha m hm, map_zero, ite_eq_right hm.ne', zero_smul,
      zero_add, zero_add]
  let := V.toPreVertexAlgebra.toSuper.finrank d
  let := Submodule.finiteDimensional_of_le (show S ≤ G d from inf_le_left)
  have en := vacuum_energy V A hr hw hg hs hk
  have hc (y : M) (hy : y ∈ S) :
      (matrixAction A).cas y = (2 * ((κ : ℂ) + n) * d) • y := by
    obtain ⟨hy,ha⟩ := (mem y).mp hy
    have he : sugawaraEnergy V.toPreVertexAlgebra.toSuper A y = (d : ℂ) • y := by
      unfold sugawaraEnergy
      change mode (V.Y (sugawara D A)) 1 y = _
      rw [← hs]
      exact voa_L0_complex_grading V d y hy
    erw [en.primary y ha, he, smul_smul, hk, Fintype.card_fin]
  obtain ⟨w,⟨y,hy,hy'⟩,e⟩ := en.integral.max_weight stab hn hc
  have hocc : (matrixAction A).Occurs (G d) w := ⟨y,⟨hy.1.1,hy.2⟩,hy'⟩
  have hb := occurring_bound V A hr hw hg hocc
  have hdiff (i j : I) : w i - w j ≤ (κ : ℤ) := by
    by_cases hij : i = j
    · simp [hij]
    exact primary_difference A hg hk hij (hz i j hij) hy hy' (((mem y).mp hy.1).2 1 (by decide) _)
  have hi : 2 * ((κ : ℤ) + n) * d =
      (∑ i, ∑ j ∈ Ioi i, |w i - w j|) + normSq w := by
    apply Int.cast_injective (α := ℂ)
    push_cast at e ⊢
    exact e
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  linarith [short_norm hb (weight_sum V A hocc) hdiff, hb.differences]

end
end VOA.AffineGeneral.MatrixCurrent
