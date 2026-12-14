/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.SimpleCasimir
import VOA.Examples.SuperSugawara

/-!
# Sugawara spectrum for simple current algebras

Assume the ratio of the shifted level to half the adjoint Casimir
is outside the nonpositive rationals. Then zero is semisimple,
its eigenspace is the full current commutant, and there are no
strictly negative integral eigenvalues.

Compare Arakawa, Creutzig and Linshaw, Lemma 2.1. The spectral input here
comes from a Casimir trace on each finite stable space. See Notes/SimpleBRST.md
for the level convention and the hypotheses on the ambient grading.

The induction on weights adapts the argument for traceless matrix currents.
-/

namespace VOA.AffineGeneral.Gauging.Simple
open VacuumCurrents SimpleTrace
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Denominator-free form of (k+h)/h ∉ ℚ≤0 for nonzero h. -/
def Nonresonant (h k : ℂ) : Prop :=
  ∀ p q : ℕ, q ≠ 0 → (p : ℂ) * h + q * (k + h) ≠ 0

theorem Nonresonant.ne {h k : ℂ} (hr : Nonresonant h k) : k + h ≠ 0 := by
  simpa using hr 0 1 one_ne_zero

/-- The excluded values are exactly the nonpositive rationals in ℂ. -/
theorem nonresonant_iff {h k : ℂ} (hh : h ≠ 0) :
    Nonresonant h k ↔ ∀ r : ℚ, r ≤ 0 → (k + h) / h ≠ (r : ℂ) := by
  constructor
  · intro hr r hr' e
    have hq : ((-r).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (-r).den_nz
    have en := congrArg (fun z : ℂ => -z) e
    change -((k + h) / h) = -(r : ℂ) at en
    rw [← Rat.cast_neg, Rat.cast_def, ← neg_div, div_eq_div_iff hh hq] at en
    apply hr (-r).num.toNat (-r).den (-r).den_nz
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (neg_nonneg.mpr hr'))]
    linear_combination -en
  · intro hr p q hq e
    apply hr (-((p : ℚ) / q)) (neg_nonpos.mpr (by positivity))
    rw [Rat.cast_neg, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, ← neg_div,
      div_eq_div_iff hh (Nat.cast_ne_zero.mpr hq)]
    linear_combination e

theorem nonresonant_of_pos {h k : ℂ} (hh : h ≠ 0) (hp : 0 < ((k + h) / h).re) :
    Nonresonant h k := by
  intro p q hq e
  have eq : (p : ℂ) + q * ((k + h) / h) = 0 := by
    field_simp
    rwa [mul_zero]
  have ht : 0 < (q : ℝ) * ((k + h) / h).re := mul_pos (by positivity) hp
  have he := congrArg Complex.re eq
  rw [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.natCast_re, Complex.zero_re] at he
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg p) ht).ne' he

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {U : Space M} {k : ℂ} (D : LieData κ (Fin n)) (X : Action U κ k)

/-- The genuine Lie representation given by the zero modes. -/
def zeroModes : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M where
  toLinearMap := X.C.op 0
  map_lie' {a b} := by
    apply LinearMap.ext
    intro x
    change X.C.op 0 ⁅a, b⁆ x = X.C.op 0 a (X.C.op 0 b x) - X.C.op 0 b (X.C.op 0 a x)
    rw [X.C.comm]
    simp

theorem weight_shift (m : ℤ) (a : 𝔤) (d : ℂ) (x : M) (hx : x ∈ U.va.grading d) :
    X.C.op m a x ∈ U.va.grading (d - m) := by
  have e := U.va.grading_mode _ (X.wt a) _ hx m
  rw [X.real, show 1 + d - m - 1 = d - m by ring] at e
  exact e

theorem stable (d : ℂ) : Stable (zeroModes X) (U.va.grading d) := by
  intro a x hx
  have e := weight_shift X 0 a d x hx
  rw [Int.cast_zero, sub_zero] at e
  exact e

variable (h : Nonresonant D.h k)
local notation "E" => X.energy D

include h

theorem primary (x : M) (hp : ∀ m, 0 < m → ∀ a, X.C.op m a x = 0) :
    casimir D (zeroModes X) x = (2 * (k + D.h)) • (E) x := by
  rw [X.energy_primary D hp, smul_inv_smul₀ (mul_ne_zero two_ne_zero h.ne), casimir_apply]
  rfl

variable [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]

private theorem primary_zero {x : M} {d : ℂ} (hx : x ∈ U.va.grading d)
    (hp : ∀ m, 0 < m → ∀ a, X.C.op m a x = 0)
    (he : (E) x ∈ X.C.invariants) : x ∈ X.C.invariants := by
  let := U.va.finrank d
  have e : casimir D (zeroModes X) (casimir D (zeroModes X) x) = 0 := by
    rw [primary D X h x hp, map_smul, primary D X h ((E) x) (fun m hm => he m hm.le),
      X.energy_vanishes D he, smul_zero, smul_zero]
  intro m hm a
  rcases hm.eq_or_lt with rfl | hpos
  · exact (square_iff D (stable X d) hx).mp e a
  · exact hp m hpos a

private theorem primary_negative {x : M} {d : ℂ} (hx : x ∈ U.va.grading d)
    (hp : ∀ m, 0 < m → ∀ a, X.C.op m a x = 0) {m : ℕ} (hm : 0 < m)
    (he : (E) x = -(m : ℂ) • x) : x = 0 := by
  let := U.va.finrank d
  by_contra hn
  have e := primary D X h x hp
  rw [he, smul_smul] at e
  obtain ⟨p, q, hq, eq⟩ := (eigen D (stable X d) hx hn e).1
  apply h p (q * m) (by positivity)
  push_cast
  linear_combination eq / 2

theorem comm (m : ℤ) (a : 𝔤) (x : M) :
    (E) (X.C.op m a x) = X.C.op m a ((E) x) - (m : ℂ) • X.C.op m a x :=
  X.energy_comm D (h_ne D) h.ne m a x

/-- A homogeneous eigenvector with nonpositive integral eigenvalue is invariant. -/
theorem eigen_nonpos {x : M} {d : ℂ} (hx : x ∈ U.va.grading d) {m : ℕ}
    (he : (E) x = -(m : ℂ) • x) : x ∈ X.C.invariants ∧ (m : ℂ) • x = 0 := by
  by_cases hd : ∃ j : ℕ, (j : ℂ) = d
  · obtain ⟨j,rfl⟩ := hd
    induction j using Nat.strong_induction_on generalizing x m with
    | h j ih =>
      have hp (r : ℤ) (hr : 0 < r) (a : 𝔤) : X.C.op r a x = 0 := by
        obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hr.le
        have hy := weight_shift X i a j x hx
        rw [Int.cast_natCast] at hy
        by_cases hij : i ≤ j
        · rw [← Nat.cast_sub hij] at hy
          have e := comm D X h i a x
          rw [he, map_smul, Int.cast_natCast, ← sub_smul, show -(m:ℂ) - i = -((m:ℂ) + i) by ring,
            ← Nat.cast_add] at e
          have hz := (ih (j-i) (by omega) e hy).2
          exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by omega : m+i ≠ 0))
        · have hno : ¬ ∃ r : ℕ, (r : ℂ) = (j : ℂ) - i := by
            rintro ⟨r, hr'⟩
            have : r + i = j := by exact_mod_cast (eq_sub_iff_add_eq.mp hr')
            omega
          rwa [U.nat _ hno, Submodule.mem_bot] at hy
      by_cases hm : m = 0
      · subst m
        rw [Nat.cast_zero, neg_zero, zero_smul] at he
        exact ⟨primary_zero D X h hx hp (he.symm ▸ X.C.invariants.zero_mem), by simp⟩
      have hz := primary_negative D X h hx hp (Nat.pos_of_ne_zero hm) he
      exact ⟨hz.symm ▸ X.C.invariants.zero_mem, by rw [hz, smul_zero]⟩
  rw [U.nat _ hd, Submodule.mem_bot] at hx
  exact ⟨hx.symm ▸ X.C.invariants.zero_mem, by rw [hx, smul_zero]⟩

theorem ker_iff {x : M} {d : ℂ} (hx : x ∈ U.va.grading d) :
    (E) x = 0 ↔ x ∈ X.C.invariants :=
  ⟨fun he => (eigen_nonpos D X h hx (m := 0) (by simpa using he)).1,
    fun hh => X.energy_vanishes D hh⟩

/-- Zero has no length-two Jordan chains on any ambient graded piece. -/
theorem semisimple (d : ℂ) (x : M) (hx : x ∈ U.va.grading d) (he : (E) ((E) x) = 0) :
    (E) x = 0 := by
  have hi := (ker_iff D X h (X.energy_grade D d x hx)).mp he
  apply (ker_iff D X h hx).mpr
  refine primary_zero D X h hx ?_ hi
  intro m hm a
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  have e := comm D X h i a x
  rw [show X.C.op i a ((E) x) = 0 from hi _ hm.le a, zero_sub, Int.cast_natCast,
    ← neg_smul] at e
  have hz := (eigen_nonpos D X h (weight_shift X i a d x hx) e).2
  exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by omega : i ≠ 0))

local instance : DirectSum.Decomposition U.va.grading :=
  U.va.isInternal.chooseDecomposition U.va.grading

/-- Zero has no nontrivial Jordan blocks. -/
theorem zero (x : M) (hx : (E) ((E) x) = 0) : (E) x = 0 := by
  have hq (d : ℂ) (y : M) :=
    BRST.homogProj_shift U.va.grading (E) (Equiv.refl ℂ) (X.energy_grade D) d y
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj U.va.grading x
  rw [← hs, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  apply semisimple D X h d _ (homogProj_mem _ _ _)
  rw [← hq d x, Equiv.refl_apply, ← hq d ((E) x), hx, map_zero]

/-- There are no strictly negative integral eigenvalues. -/
theorem negative (r : ℕ) (hr : r ≠ 0) (x : M) (hx : (E) x + r • x = 0) : x = 0 := by
  have e := eq_neg_of_add_eq_zero_left hx
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul] at e
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj U.va.grading x
  rw [← hs]
  apply Finset.sum_eq_zero
  intro d _
  have he := BRST.homogProj_shift U.va.grading (E) (Equiv.refl ℂ) (X.energy_grade D) d x
  rw [Equiv.refl_apply, e, map_smul] at he
  exact (smul_eq_zero.mp (eigen_nonpos D X h (homogProj_mem _ d x) he.symm).2).resolve_left
    (Nat.cast_ne_zero.mpr hr)

/-- The Sugawara kernel is exactly the current commutant. -/
theorem kernel (x : M) : (E) x = 0 ↔ x ∈ X.C.invariants := by
  refine ⟨fun hx => ?_, fun hh => X.energy_vanishes D hh⟩
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj U.va.grading x
  rw [← hs]
  apply Submodule.sum_mem
  intro d _
  apply (ker_iff D X h (homogProj_mem _ d x)).mp
  rw [← BRST.homogProj_shift U.va.grading (E) (Equiv.refl ℂ) (X.energy_grade D) d x, hx, map_zero]

end
end VOA.AffineGeneral.Gauging.Simple
