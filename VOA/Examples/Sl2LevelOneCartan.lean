/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2SugawaraKernel
import VOA.Examples.Sl2CosetConcreteSimpleSugawara

/-!
# Cartan reduction at level one

The normalized Cartan field alone gives the full Sugawara vector on the
simple vacuum algebra. The energy of a Cartan highest vector of charge a
is therefore a²/4. In particular the charge-zero highest vectors are
exactly the vacuum line.
-/

namespace VOA.Sl2LevelOneCartan

open AffineVOA Sl2SemiInfinite Sl2CosetConcrete Sl2DiagonalProjection Sl2Sugawara
open DiagonalProjection VacuumMoments AffineSl2GeneralRigidity

noncomputable section

section General

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : VertexOperatorAlgebra M}
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper 1)

local notation "H" => Jop B 2

private theorem test (a : Fin 3) :
    Jop B a 1 (H (-1) (B.current 2)) = (4 : ℂ) • B.current a := by
  have e := Jop_comm B a 2 1 (-1) (B.current 2)
  have hp : Jop B a 1 (B.current 2) = kappa a 2 • W.vacuum := by
    simpa only [one_mul] using! B.current_product_one a 2
  have hz (i : Fin 3) : Jop B i 0 (B.current 2) = ∑ j, fabc i 2 j • B.current j :=
    B.current_product_zero i 2
  have hc : H (-1) W.vacuum = B.current 2 := W.smul_vacuum_neg_one _
  rw [hp, map_smul, hc, show (1 : ℤ) + -1 = 0 by decide, ite_eq_left rfl,
    Int.cast_one, one_mul, one_mul] at e
  rw [sub_eq_iff_eq_add.mp e]
  simp only [hz]
  fin_cases a <;> norm_num [Fin.sum_univ_three, fabc, kappa] <;> module

/-- The weight-two Cartan relation follows from first-mode separation. -/
theorem cartan_of_separates {hv : W.vacuum ≠ 0}
    (hs : Separates (nonnegModes W B.current) (bra W hv)) :
    sugawaraState B = (1 / 4 : ℂ) • H (-1) (B.current 2) := by
  apply sub_eq_zero.mp
  have hω : sugawaraState B ∈ W.grading 2 := by
    have h := sugawaraState_weight B
    change _ ∈ W.toPreVertexAlgebra.gradingC 2 at h
    rw [← show ((2 : ℤ) : ℂ) = 2 by norm_num, W.toPreVertexAlgebra.gradingC_intCast] at h
    exact h
  have hd := W.smul_mem_grading (weight_one B 2) (weight_one B 2) (-1)
  rw [show (1 : ℤ) + 1 - -1 - 1 = 2 by decide] at hd
  refine eq_zero_weight B hs (by decide : (0 : ℤ) < 2) (Submodule.sub_mem _ hω
    (Submodule.smul_mem _ _ hd)) ?_
  intro a
  have h : Jop B a 1 (sugawaraState B) = B.current a := by
    simpa only [ite_true] using current_sugawara B (by norm_num) a 1 (by decide)
  rw [map_sub, h, map_smul, test]
  module

/-- Only the zero-mode pair survives normal ordering on a Cartan primary. -/
theorem cartan_primary (hw : W.conformalVector = (1 / 4 : ℂ) • H (-1) (B.current 2))
    {a : ℂ} {x : M} (hx : ∀ n : ℤ, 0 < n → H n x = 0) (ha : H 0 x = a • x) :
    W.L 0 x = (a ^ 2 / 4) • x := by
  have e := quadratic_mode B (voaTranslation W) 2 2 x
  rw [finsum_eq_single _ (-1)] at e
  · simp only [show ¬ (0 : ℤ) ≤ -1 by decide, ite_false, neg_neg, sub_self, neg_add_cancel] at e
    rw [VertexOperatorAlgebra.L_def, zero_add, hw, map_smul, mode_smul, LinearMap.smul_apply]
    change (1 / 4 : ℂ) • mode (W.toPreVertexAlgebra.toSuper.Y (H (-1) (B.current 2))) 1 x = _
    rw [e, ha, map_smul, ha]
    module
  intro m hm
  split <;> rw [hx _ (by omega), map_zero]

/-- At any nonnegative weight the neutral sector is spanned by Cartan
creation words. On a positive weight use the number operator and recurse
on the vector obtained by applying its annihilation mode. -/
theorem neutral_span (hw : W.conformalVector = (1 / 4 : ℂ) • H (-1) (B.current 2))
    (n : ℕ) {x : M} (hx : x ∈ W.grading n) (hz : H 0 x = 0) :
    x ∈ iterProdSpan W {B.current 2} := by
  let S := iterProdSpan W {B.current 2}
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h0 : n = 0
    · rw [h0, Nat.cast_zero, W.vacuum_grade, Submodule.mem_span_singleton] at hx
      obtain ⟨c,rfl⟩ := hx
      exact S.smul_mem _ (vacuum_mem_iterProdSpan _ _)
    have step (m : ℤ) (hm : 0 < m) : H (-m) (H m x) ∈ S := by
      have hg : H m x ∈ W.grading (n - m) := by
        have h := W.smul_mem_grading (weight_one B 2) hx m
        rw [show (1 : ℤ) + n - m - 1 = n - m by omega] at h
        exact h
      have hneut : H 0 (H m x) = 0 := by
        have h := Jop_comm B 2 2 0 m x
        rw [hz, map_zero, sub_zero] at h
        simpa [Fin.sum_univ_three, fabc] using h
      have hmem : H m x ∈ S := by
        by_cases h : (n : ℤ) < m
        · rw [W.positivity _ (by omega), Submodule.mem_bot] at hg
          rw [hg]
          exact S.zero_mem
        have heq : (n : ℤ) - m = ↑((n : ℤ) - m).toNat := by omega
        rw [heq] at hg
        exact ih _ (by omega) hg hneut
      exact smul_mem_iterProdSpan W {B.current 2} (Set.mem_singleton _) hm hmem
    have he : W.L 0 x ∈ S := by
      rw [VertexOperatorAlgebra.L_def, zero_add, hw, map_smul, mode_smul, LinearMap.smul_apply]
      apply S.smul_mem
      change mode (W.toPreVertexAlgebra.toSuper.Y (H (-1) (B.current 2))) 1 x ∈ S
      rw [quadratic_mode B (voaTranslation W)]
      apply QuotVOA.finsum_mem_submodule
      intro m
      split
      · rw [show -m - 1 = -(m + 1) by omega]
        exact step _ (by omega)
      · by_cases h : m = -1
        · subst m
          rw [show -(-1 : ℤ) - 1 = 0 by decide, hz, map_zero]
          exact S.zero_mem
        rw [show m + 1 = -(-m - 1) by omega]
        exact step _ (by omega)
    rw [W.L_zero_grading _ hx, Int.cast_natCast] at he
    have h := S.smul_mem (n : ℂ)⁻¹ he
    rwa [inv_smul_smul₀ (by exact_mod_cast h0 : (n : ℂ) ≠ 0)] at h

end General

variable (h : (1 : ℂ) + 2 ≠ 0)
local notation "A" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction 1 h)

theorem conformalVector :
    (simple 1 h).conformalVector = (1 / 4 : ℂ) • Jop A 2 (-1) ((A).current 2) :=
  (simpleAction_sugawara 1 h).symm.trans (cartan_of_separates A (simple_separates 1 h))

theorem neutral_primary {x : WakModule 1 ⧸ QuotVOA.maxGradedIdeal (universal 1 h)}
    (hx : ∀ n : ℤ, 0 ≤ n → Jop A 2 n x = 0) :
    x ∈ ℂ ∙ (simple 1 h).vacuum := by
  have he := cartan_primary A (conformalVector h) (a := 0) (x := x)
    (fun n hn => hx n hn.le) (by rw [zero_smul, hx _ le_rfl])
  rw [← (simple 1 h).vacuum_grade, Deform.grading_eq_L_zero_eigenspace,
    Module.End.mem_eigenspace_iff]
  simpa using he

end
end VOA.Sl2LevelOneCartan
