/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixRootGround

/-!
# An invariant test of the root string

Apply L(2q), L(2q-2), ..., L(2) in that order. Commuting each mode
through the creation operators reduces q by one and leaves a factor q.
The resulting horizontal invariant functional evaluates to q factorial.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I

open VacuumMoments
open Module (End)

section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {b : LinearMap.BilinForm ℂ 𝔤}
  {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℂ 𝔤]
  (T : LieData b ι) (k : ℂ) (hk : k + T.h ≠ 0)

theorem universal_zero_L (m : ℤ) (a : 𝔤) (x : Vacuum T k) :
    (affineVOA T k hk).L m ((universal T k).op 0 a x) =
      (universal T k).op 0 a ((affineVOA T k hk).L m x) := by
  have point (i : ι) := Lcomm_J_apply T k hk m i 0 x
  simp only [Int.cast_zero, neg_zero, zero_smul, add_zero] at point
  rw [← T.reconstruct a]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (point i)

theorem simple_zero_L (m : ℤ) (a : 𝔤) (x : Vacuum T k ⧸ maxIdeal T k hk) :
    (simpleVOA T k hk).L m ((simple T k hk).op 0 a x) =
      (simple T k hk).op 0 a ((simpleVOA T k hk).L m x) := by
  have proj (u : Vacuum T k) : (simpleVOA T k hk).L m (simpleProjection T k hk u) =
      simpleProjection T k hk ((affineVOA T k hk).L m u) :=
    SimpleQuot.maxQuotientVOA_mkQ_smul (affineVOA T k hk) _ _ _
  obtain ⟨u,rfl⟩ := (maxIdeal T k hk).mkQ_surjective x
  change (simpleVOA T k hk).L m (modes _ _ 0 a (simpleProjection T k hk u)) =
    modes _ _ 0 a ((simpleVOA T k hk).L m (simpleProjection T k hk u))
  rw [simple_modes, proj, proj, simple_modes, universal_zero_L]

end

variable {i j : Fin n}
local notation "L" => sl (Fin n) ℂ
variable (W : VertexOperatorAlgebra M) (B : VacuumCurrents (form (Fin n)) 1 W.vacuum)
  (C : CartanModel W B)
local notation "E" => matrixRoot i j
local notation "F" => matrixRoot j i

variable (hc : ∀ m, B.Covariant (W.L m) m)
  (hz : ∀ m a x, W.L m (B.op 0 a x) = B.op 0 a (W.L m x))

def evenProbe (hv : W.vacuum ≠ 0) : ℕ → M →ₗ[ℂ] ℂ
  | 0 => bra W hv
  | q + 1 => (evenProbe hv q).comp (W.L (2 * (q + 1)))

include C hz in
theorem probe_zero (q : ℕ) (a : L) (x : M) :
    evenProbe W C.nonzero q (B.op 0 a x) = 0 := by
  induction q generalizing x with
  | zero =>
    have he : B.op (-1) a W.vacuum ∈ W.grading 1 := by
      rw [← W.toPreVertexAlgebra.gradingC_intCast, Int.cast_one]
      exact C.one a
    rw [evenProbe, ← C.real 0 a]
    exact bra_zero_mode C.nonzero he x
  | succ q ih =>
    rw [evenProbe, LinearMap.comp_apply, hz, ih]

include C hz in
theorem L_ground (h : i ≠ j) (q : ℕ) {m : ℤ} (hm : 0 < m) :
    W.L m (rootGround W B i j q) = 0 := by
  have hv := ground_mem W B C i j q
  apply C.below (w := rootCharge i j q) (d := (q : ℤ)^2 - m)
  · refine ⟨?_, fun a => ?_⟩
    · have e := W.grading_mode W.conformalVector W.conformal_mem _ hv.1 (m + 1)
      rw [show 2 + (q : ℤ)^2 - (m + 1) - 1 = q^2 - m by ring] at e
      exact e
    change B.op 0 (axis a) _ = _
    rw [← hz, ((sector_mem W B).mp hv).2, map_smul]
  rw [charge_energy h]
  omega

def rootString (e : L) (x : M) : ℕ → M
  | 0 => x
  | r + 1 => B.op (-1) e (rootString e x r)

theorem string_commute (h : i ≠ j) (x : M) (r : ℕ) (m : ℤ) :
    B.op m E (rootString W B E x r) = rootString W B E (B.op m E x) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [rootString, rootString, B.comm, ih, root_isotropic h, lie_self]
    simp

include hc in
theorem string_L (h : i ≠ j) (x : M) (r : ℕ) (m : ℤ) (hx : W.L m x = 0) :
    W.L m (rootString W B E x (r + 1)) =
      ((r : ℂ) + 1) • rootString W B E (B.op (m + -1) E x) r := by
  induction r with
  | zero =>
    simp only [rootString]
    rw [hc, hx, map_zero, zero_add, Nat.cast_zero, zero_add, one_smul]
  | succ r ih =>
    rw [rootString.eq_2, hc, ih, map_smul,
      string_commute W B h x (r + 1) (m + -1), ← rootString.eq_2, Nat.cast_succ]
    rw [add_smul ((r : ℂ) + 1), one_smul]

include C hc hz in
theorem probe_string (h : i ≠ j) (q : ℕ) :
    evenProbe W C.nonzero q (rootString W B E (rootGround W B i j q) q) = q.factorial := by
  induction q with
  | zero => simp [rootString, rootGround, evenProbe]
  | succ q ih =>
    rw [evenProbe, LinearMap.comp_apply,
      string_L W B hc h _ q _ (L_ground W B C hz h _ (by omega)),
      show 2 * ((q : ℤ) + 1) + -1 = 2 * q + 1 by ring, ground_lower W B C h, map_smul,
      ih, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

include C in
theorem string_grade (e : L) {x : M} {d : ℤ} (hx : x ∈ W.grading d) (r : ℕ) :
    rootString W B e x r ∈ W.grading (d + r) := by
  induction r with
  | zero => simpa [rootString] using hx
  | succ r ih =>
    rw [rootString, Nat.cast_succ, ← add_assoc, ← sub_neg_eq_add]
    exact grade_shift W B C.real C.one e (-1) ih

include C in
theorem ground_string_grade (i j : I) (q : ℕ) :
    rootString W B (matrixRoot i j) (rootGround W B i j q) q ∈
      W.toPreVertexAlgebra.toSuper.grading (↑(q * (q + 1) : ℕ) : ℂ) := by
  have e := string_grade W B C (matrixRoot i j) (ground_mem W B C i j q).1 q
  rw [← W.toPreVertexAlgebra.gradingC_intCast,
    show (q : ℤ)^2 + q = ↑(q * (q + 1) : ℕ) by push_cast; ring, Int.cast_natCast] at e
  exact e


end
end VOA.AffineGeneral.MatrixCurrent
