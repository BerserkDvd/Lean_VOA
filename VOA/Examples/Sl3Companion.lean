/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CurrentInvariants
import VOA.Examples.TraceCubic
import VOA.AffineGeneral.Sl3Instance
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The companion section for the two sl₃ current invariants
-/

namespace VOA.Sl3CubicCoset
open AffineSl3 AffineGeneral AffineGeneral.CurrentInvariants
noncomputable section

private def axes : Fin 3 → Sl3 := ![e1 + e2, f2, f12]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The trace pairing with the companion matrix of X³ - uX - v. -/
def companion (u v : R) : Sl3 →ₗ[ℂ] R :=
  CurrentInvariants.restrict axes ![1, u, v] AffineSl3.form

private theorem metric (i j : Fin 3) :
    AffineSl3.form (axes i) (axes j) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [axes, form_apply, e1, e2, f2, f12, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.single, Fin.ext_iff]

private theorem tensor (i j k : Fin 3) :
    (traceCubic (Fin 3)).form (axes i) (axes j) (axes k) =
      if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨
        (i = 2 ∧ j = 0 ∧ k = 0) then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [axes, traceCubic, e1, e2, f2, f12, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.single, Fin.ext_iff]

theorem quadratic_companion (u v : R) :
    quadratic sl3Data (companion u v) = (2 : ℂ) • u := by
  rw [companion, quadratic_restrict]
  simp [Fin.sum_univ_three, metric, two_smul]

theorem cubic_companion (u v : R) :
    cubic sl3Data (traceCubic (Fin 3)) (companion u v) = (6 : ℂ) • v := by
  rw [companion, cubic_restrict]
  simp [Fin.sum_univ_three, tensor]
  module


/-- Restriction to companion jets is a simultaneous section for the two
normalized invariants, for arbitrary coefficients in a complex algebra. -/
theorem companion_section {α β : ℂ} (ha : α ≠ 0) (hb : β ≠ 0)
    (u v : PowerSeries R) :
    ∃ J : Sl3 →ₗ[ℂ] PowerSeries R,
      α • quadratic sl3Data J = u ∧ β • cubic sl3Data (traceCubic (Fin 3)) J = v := by
  refine ⟨companion ((α * 2)⁻¹ • u) ((β * 6)⁻¹ • v), ?_, ?_⟩
  · rw [quadratic_companion, ← mul_smul, smul_inv_smul₀ (mul_ne_zero ha (by norm_num))]
  · rw [cubic_companion, ← mul_smul, smul_inv_smul₀ (mul_ne_zero hb (by norm_num))]

/-- The joint coefficients are algebraically independent even after
restriction to a single polynomial family of companion matrices. -/
theorem independent_section {α β : ℂ} (ha : α ≠ 0) (hb : β ≠ 0) :
    ∃ J : Sl3 →ₗ[ℂ] PowerSeries (MvPolynomial (Fin 2 × ℕ) ℂ),
      AlgebraicIndependent ℂ (fun p : Fin 2 × ℕ => PowerSeries.coeff p.2
        (if p.1 = 0 then α • quadratic sl3Data J
        else β • cubic sl3Data (traceCubic (Fin 3)) J)) := by
  obtain ⟨J, hq, hc⟩ := companion_section ha hb
    (PowerSeries.mk fun n => MvPolynomial.X (R := ℂ) ((0 : Fin 2), n))
    (PowerSeries.mk fun n => MvPolynomial.X ((1 : Fin 2), n))
  refine ⟨J, ?_⟩
  rw [hq, hc]
  convert MvPolynomial.algebraicIndependent_X (Fin 2 × ℕ) ℂ using 1
  funext ⟨i, n⟩
  fin_cases i <;> simp

end
end VOA.Sl3CubicCoset
