/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TracePBWBasis
import VOA.Examples.MatrixCurrentWeights

/-!
# An arithmetic criterion for the full trace basis

A failure of the basis and projection theorem in degree d requires
a positive integer q at most d with 2q times the shifted level a
nonnegative integer. This gives every grade at nonrational levels.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents OscillatorTowers DiagonalProjection VacuumMoments
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)

namespace TraceFactor

theorem resonance_integral {z : ℂ} {d : ℕ} (h : z ∈ resonances D W B d) :
    ∃ q ∈ Set.Icc 1 d, ∃ m : ℕ, 2 * (z + (Fintype.card I : ℂ)) * q = m := by
  obtain ⟨q,hq,v,hv,hne,e⟩ := Set.mem_iUnion₂.mp h
  refine ⟨q,hq,?_⟩
  exact grade_spectrum W B (simple_generated 1 (levelOne_shift I))
    (simple_realized D 1 (levelOne_shift I)) (simple_weightOne D 1 (levelOne_shift I))
    hv hne e

theorem arithmetic_basis {k : TraceLevel n} {d : ℕ}
    (h : ∀ q ∈ Set.Icc 1 d, ∀ m : ℕ, 2 * (k.val + (Fintype.card I : ℂ)) * q ≠ m) :
    Both k d := by
  have hr : k.val ∉ resonances D W B d := by
    intro e
    obtain ⟨q,hq,m,hm⟩ := resonance_integral e
    exact h q hq m hm
  exact ⟨(universalFactor k).complete_of_nonresonant hr,
    (simpleFactor k).complete_of_nonresonant hr⟩

private theorem irrational_shift {z : ℂ} (h : ∀ a : ℚ, z ≠ a)
    (c m q : ℕ) (hq : q ≠ 0) : (z + c) * q ≠ m := by
  intro he
  apply h ((m:ℚ) / q - c)
  push_cast
  rw [eq_sub_iff_add_eq, eq_div_iff (by exact_mod_cast hq)]
  exact he

/-- The two actual cosets, in all grades, for any complex level outside ℚ. -/
theorem nonrational_basis (r : ℕ) {z : ℂ} (hz : ∀ a : ℚ, z ≠ a) :
    ∃ k : TraceLevel r, k.val = z ∧ ∀ d, Both k d := by
  have hr : Regular (Fin (r + 2)) z := by
    intro q hq
    rw [mul_comm (q:ℂ)]
    exact ⟨by simpa using irrational_shift hz (Fintype.card (Fin (r + 2))) 0 q hq.ne',
      sub_ne_zero.mpr (irrational_shift hz _ _ _ hq.ne')⟩
  have hd : z + 1 + (Fintype.card (Fin (r + 2)) : ℂ) ≠ 0 := by
    intro h
    apply hz (-(Fintype.card (Fin (r + 2)) : ℚ) - 1)
    push_cast
    exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨z,hr,hd⟩,rfl,fun d => arithmetic_basis ?_⟩
  intro q hq m e
  have hp : 1 ≤ q := hq.1
  apply irrational_shift hz (Fintype.card (Fin (r + 2))) m (2*q) (by omega)
  push_cast
  rw [← mul_assoc, mul_comm _ (2:ℂ)]
  exact e

theorem left_half_plane {k : TraceLevel n} (h : (k.val + (Fintype.card I : ℂ)).re < 0)
    (d : ℕ) : Both k d := by
  apply arithmetic_basis
  intro q hq m e
  have he := congrArg Complex.re e
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, sub_zero] at he
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq.1)
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h) hq').not_ge
    (he.symm ▸ (Nat.cast_nonneg m : 0 ≤ (m:ℝ)))

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
