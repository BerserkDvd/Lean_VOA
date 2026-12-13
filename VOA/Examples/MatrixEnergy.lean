/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixCurrentWeights
import VOA.Core.ZeroEigenspace
import VOA.Core.BRSTCohomology

/-!
# The zero eigenspace of a type A current energy

The ambient grade bounds the induction. The matrix Casimir rules out
negative integral eigenvalues and generalized eigenvectors at zero.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl Sl2SemiInfinite Sl2CosetConcrete
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ}
local notation "I" => Fin n
local notation "L" => sl (Fin n) ℂ
local notation "N" => (Fintype.card (Fin n) : ℂ)
variable {U : SuperVertexAlgebra M} {A : VacuumCurrents (form (Fin n)) k U.vacuum}
  {E : End ℂ M}

/-- Data needed from the Sugawara construction, relative to an ambient grading. -/
structure CurrentEnergy (U : SuperVertexAlgebra M)
    (A : VacuumCurrents (form (Fin n)) k U.vacuum) (E : End ℂ M) : Prop where
  positive : 0 < (k + Fintype.card (Fin n)).re
  integral : (matrixAction A).Integral
  supported : DSMor.NatSupported U.grading
  grade : ∀ d x, x ∈ U.grading d → E x ∈ U.grading d
  shift : ∀ (m : ℤ) a d x, x ∈ U.grading d → A.op m a x ∈ U.grading (d - m)
  comm : ∀ m a x, E (A.op m a x) = A.op m a (E x) - (m : ℂ) • A.op m a x
  primary : ∀ x, (∀ m, 0 < m → ∀ a, A.op m a x = 0) →
    (matrixAction A).cas x = (2 * (k + Fintype.card (Fin n))) • E x
  vanishes : ∀ x ∈ A.invariants, E x = 0

namespace CurrentEnergy
variable (h : CurrentEnergy U A E)
include h

theorem stable (d : ℂ) : (matrixAction A).Stable (U.grading d) := by
  intro i j x hx
  have e := h.shift 0 (matrixRoot i j) d x hx
  rw [Int.cast_zero, sub_zero] at e
  exact e

private theorem primary_zero {x : M} {d : ℂ} (hx : x ∈ U.grading d)
    (hp : ∀ m, 0 < m → ∀ a, A.op m a x = 0)
    (he : E x ∈ A.invariants) : x ∈ A.invariants := by
  let := U.finrank d
  have e : (matrixAction A).cas ((matrixAction A).cas x) = 0 := by
    rw [h.primary x hp, map_smul, h.primary (E x) (fun m hm => he m hm.le),
      h.vanishes _ he, smul_zero, smul_zero]
  have hf := h.integral.fixed_of_square (h.stable d) hx e
  rw [matrixAction_fixed] at hf
  intro m hm a
  rcases hm.eq_or_lt with rfl | hpos
  · simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hf
    exact hf.2 a
  · exact hp m hpos a

private theorem primary_negative {x : M} {d : ℂ} (hx : x ∈ U.grading d)
    (hp : ∀ m, 0 < m → ∀ a, A.op m a x = 0) {m : ℕ} (hm : 0 < m)
    (he : E x = -(m : ℂ) • x) : x = 0 := by
  let := U.finrank d
  by_contra hn
  have e := h.primary x hp
  rw [he, smul_smul, mul_neg] at e
  obtain ⟨p,hp'⟩ := h.integral.spectrum (h.stable d) hx hn e
  have ha := congrArg Complex.re hp'
  rw [Complex.neg_re, Complex.mul_re, Complex.natCast_im, mul_zero, sub_zero,
    Complex.natCast_re, Complex.mul_re, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.re_ofNat, Complex.natCast_re] at ha
  have ht := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) h.positive)
    (show 0 < (m:ℝ) by exact_mod_cast hm)
  exact (neg_neg_of_pos ht).not_ge (ha.symm ▸ (Nat.cast_nonneg p : 0 ≤ (p:ℝ)))

theorem eigen_nonpos {x : M} {d : ℂ} (hx : x ∈ U.grading d) {m : ℕ}
    (he : E x = -(m : ℂ) • x) : x ∈ A.invariants ∧ (m : ℂ) • x = 0 := by
  by_cases hd : ∃ j : ℕ, (j : ℂ) = d
  · obtain ⟨j,rfl⟩ := hd
    induction j using Nat.strong_induction_on generalizing x m with
    | h j ih =>
      have hp (r : ℤ) (hr : 0 < r) (a : L) : A.op r a x = 0 := by
        obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hr.le
        have hy := h.shift i a j x hx
        rw [Int.cast_natCast] at hy
        by_cases hij : i ≤ j
        · rw [← Nat.cast_sub hij] at hy
          have e := h.comm i a x
          rw [he, map_smul, Int.cast_natCast, ← sub_smul, show -(m:ℂ) - i = -((m:ℂ) + i) by ring,
            ← Nat.cast_add] at e
          have hz := (ih (j-i) (by omega) e hy).2
          exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by omega : m+i ≠ 0))
        · have hno : ¬ ∃ r : ℕ, (r : ℂ) = (j : ℂ) - i := by
            rintro ⟨r, hr'⟩
            have : r + i = j := by exact_mod_cast (eq_sub_iff_add_eq.mp hr')
            omega
          rwa [h.supported _ hno, Submodule.mem_bot] at hy
      by_cases hm : m = 0
      · subst m
        rw [Nat.cast_zero, neg_zero, zero_smul] at he
        exact ⟨h.primary_zero hx hp (he.symm ▸ A.invariants.zero_mem), by simp⟩
      have hz := h.primary_negative hx hp (Nat.pos_of_ne_zero hm) he
      exact ⟨hz.symm ▸ A.invariants.zero_mem, by rw [hz, smul_zero]⟩
  rw [h.supported _ hd, Submodule.mem_bot] at hx
  exact ⟨hx.symm ▸ A.invariants.zero_mem, by rw [hx, smul_zero]⟩

theorem ker_iff {x : M} {d : ℂ} (hx : x ∈ U.grading d) :
    E x = 0 ↔ x ∈ A.invariants :=
  ⟨fun he => (h.eigen_nonpos hx (m := 0) (by simpa using he)).1, h.vanishes x⟩

theorem semisimple (d : ℂ) (x : M) (hx : x ∈ U.grading d) (he : E (E x) = 0) :
    E x = 0 := by
  have hi := (h.ker_iff (h.grade d x hx)).mp he
  apply (h.ker_iff hx).mpr
  refine h.primary_zero hx ?_ hi
  intro m hm a
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  have e := h.comm i a x
  rw [show A.op i a (E x) = 0 from hi _ hm.le a, zero_sub, Int.cast_natCast,
    ← neg_smul] at e
  have hz := (h.eigen_nonpos (h.shift i a d x hx) e).2
  exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by omega : i ≠ 0))

end CurrentEnergy

end
end VOA.AffineGeneral.MatrixCurrent
