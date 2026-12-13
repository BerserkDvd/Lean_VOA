/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2CasimirKernel
import VOA.Examples.Sl2CurrentDetection
import VOA.Examples.Sl2CosetConcreteConformal

/-!
# Current invariants and the Sugawara zero eigenspace

The sl₂ case of the zero block argument in Arakawa–Creutzig–Linshaw,
*W-algebras as coset vertex algebras*, §2, in an ambient graded vertex
algebra. We use the ambient grading for induction and the Sugawara
operator of the given currents for eigenvalues. The two may differ.
-/

namespace VOA.Sl2Sugawara

open AffineVOA Sl2SemiInfinite Sl2Coset Sl2CosetConcrete Sl2DiagonalProjection
noncomputable section

/-- The shifted level excludes the nonpositive rational numbers. -/
def Nonresonant (k : ℂ) : Prop :=
  ∀ p q : ℕ, q ≠ 0 → (p : ℂ) + q * (k + 2) ≠ 0

theorem nonresonant_of_pos {k : ℂ} (hk : 0 < (k + 2).re) : Nonresonant k := by
  intro p q hq h
  have ht : 0 < (q : ℝ) * (k + 2).re := mul_pos (by positivity) hk
  have he := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.zero_re] at he
  rw [Complex.add_re] at ht
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg p) ht).ne' he

theorem Nonresonant.ne {k : ℂ} (hk : Nonresonant k) : k + 2 ≠ 0 := by
  simpa using hk 0 1 one_ne_zero

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {V : SuperVertexAlgebra M} {k : ℂ} (A : AffineSl2Action V k)
  (T : TranslationCovariant V)

/-- The Sugawara energy of the current action. -/
def energy : Module.End ℂ M := mode (V.Y (sugawaraState A)) 1

theorem energy_grade (d : ℂ) (x : M) (hx : x ∈ V.grading d) :
    energy A x ∈ V.grading d := by
  unfold energy
  convert V.grading_mode _ (sugawaraState_weight A) _ hx 1 using 1
  congr 1
  push_cast
  ring

theorem current_grade (a : Fin 3) (n : ℤ) (d : ℂ) {x : M} (hx : x ∈ V.grading d) :
    Jop A a n x ∈ V.grading (d - (n : ℂ)) := by
  convert V.grading_mode _ (A.current_weight a) _ hx n using 1
  congr 1
  ring

theorem horizontal_grade (a : Fin 3) (d : ℂ) (x : M) (hx : x ∈ V.grading d) :
    Jop A a 0 x ∈ V.grading d := by simpa using current_grade A a 0 d hx

include T in
theorem current_energy (hk : k + 2 ≠ 0) (a : Fin 3) (m : ℤ) (x : M) :
    Jop A a m (energy A x) - energy A (Jop A a m x) = (m : ℂ) • Jop A a m x := by
  have h := congrArg (fun f : Module.End ℂ M => f x) (current_sugawara_comm A T hk a m 1)
  simpa only [energy, Jop, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    add_sub_cancel_right] using h

/-- Killed by the strictly positive modes. -/
def Primary (x : M) : Prop := ∀ a n, 0 < n → Jop A a n x = 0

theorem primary_horizontal (b : Fin 3) {x : M} (hx : Primary A x) :
    Primary A (Jop A b 0 x) := by
  intro a n hn
  have h := Jop_comm A a b n 0 x
  simpa only [add_zero, hx _ _ hn, map_zero, sub_zero, smul_zero,
    Finset.sum_const_zero, ite_eq_right hn.ne'] using h

include T in
theorem quadratic_mode (b c : Fin 3) (x : M) :
    mode (V.Y (Jop A b (-1) (A.current c))) 1 x =
      ∑ᶠ m : ℤ, if 0 ≤ m then Jop A b (-m-1) (Jop A c (m + 1) x)
        else Jop A c (m + 1) (Jop A b (-m-1) x) := by
  rw [T.normal_product_mode (A.current_even b) (A.current_even c)]
  apply finsum_congr
  intro m
  rw [normalOrderedε_apply, koszul_zero_left]
  split <;> simp only [one_smul, Module.End.mul_apply, Jop, mode_apply,
    show -(-m-1)-1 = m by omega,
    show -(m + 1)-1 = -1-1-m by omega]

include T in
theorem quadratic_primary (b c : Fin 3) {x : M} (hx : Primary A x) :
    mode (V.Y (Jop A b (-1) (A.current c))) 1 x = Jop A c 0 (Jop A b 0 x) := by
  rw [quadratic_mode A T, finsum_eq_single _ (-1)]
  · norm_num
  intro m hm
  split
  · rw [hx _ _ (by omega), map_zero]
  · rw [hx _ _ (by omega), map_zero]

theorem energy_expand (x : M) :
    energy A x = (2 * (k + 2))⁻¹ •
      ∑ b : Fin 3, ∑ c : Fin 3, kappaInv b c •
        mode (V.Y (Jop A b (-1) (A.current c))) 1 x := by
  simp only [energy, sugawaraState, quadraticState, Jop, Fin.sum_univ_three,
    map_smul, map_add, mode_smul, mode_add, LinearMap.smul_apply, LinearMap.add_apply]

local notation "E" => Jop A 0 0
local notation "F" => Jop A 1 0
local notation "H" => Jop A 2 0

include T in
theorem energy_primary {x : M} (hx : Primary A x) :
    energy A x = (2 * (k + 2))⁻¹ •
      (F (E x) + E (F x) + (1 / 2 : ℂ) • H (H x)) := by
  rw [energy_expand]
  simp only [quadratic_primary A T _ _ hx]
  simp [Fin.sum_univ_three, kappaInv]

theorem ef (x : M) : E (F x) - F (E x) = H x := by
  simpa [Fin.sum_univ_three, fabc] using Jop_comm A 0 1 0 0 x

theorem he (x : M) : H (E x) - E (H x) = (2 : ℂ) • E x := by
  simpa [Fin.sum_univ_three, fabc] using Jop_comm A 2 0 0 0 x

theorem hf (x : M) : H (F x) - F (H x) = (-2 : ℂ) • F x := by
  simpa [Fin.sum_univ_three, fabc] using Jop_comm A 2 1 0 0 x

include T in
private theorem primary_eigen (hk : Nonresonant k) {d : ℂ} {m : ℕ} {x : M}
    (hx : x ∈ V.grading d) (hp : Primary A x) (hm : energy A x = -(m : ℂ) • x) :
    x ∈ cosetSubspace A ∧ (m : ℂ) • x = 0 := by
  let P := fun y => y ∈ V.grading d ∧ Primary A y ∧ energy A y = -(m : ℂ) • y
  have stable (a : Fin 3) (y : M) (hy : P y) : P (Jop A a 0 y) := by
    refine ⟨horizontal_grade A a d y hy.1, primary_horizontal A a hy.2.1, ?_⟩
    have e := current_energy A T hk.ne a 0 y
    rw [hy.2.2, map_smul, Int.cast_zero, zero_smul, sub_eq_zero] at e
    exact e.symm
  have : FiniteDimensional ℂ (V.grading d) := V.finrank d
  obtain ⟨r, hr⟩ := ZeroEigenspace.eventually_zero H E two_ne_zero (he A)
    (V.grading d) (horizontal_grade A 2 d) (horizontal_grade A 0 d)
  obtain ⟨s, hs⟩ := ZeroEigenspace.eventually_zero H F (neg_ne_zero.mpr two_ne_zero)
    (hf A) (V.grading d) (horizontal_grade A 2 d) (horizontal_grade A 1 d)
  let c := -(4 * (m : ℂ) * (k + 2))
  have avoid (i : ℕ) (hi : i ≠ 0) : (i : ℂ) * (i + 2) ≠ c := by
    intro e
    by_cases hm0 : m = 0
    · simp [c, hm0] at e
      have h : (i : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : i + 2 ≠ 0)
      exact h (e.resolve_left hi)
    apply hk (i * (i + 2)) (4 * m) (by omega)
    push_cast
    exact eq_neg_iff_add_eq_zero.mp e
  have cas (y : M) (hy : P y) :
      (2 : ℂ) • (E (F y) + F (E y)) + H (H y) = c • y := by
    have e := hy.2.2
    rw [energy_primary A T hy.2.1, inv_smul_eq_iff₀ (mul_ne_zero two_ne_zero hk.ne)] at e
    unfold c
    linear_combination (norm := module) (2 : ℂ) • e
  obtain ⟨hE, hF, hH, _⟩ := Sl2Casimir.trivial_of_casimir E F H
    (ef A) (hf A) (he A) P (stable 0) (stable 1)
    (fun y hy => ⟨r, hr y hy.1⟩) (fun y hy => ⟨s, hs y hy.1⟩) avoid cas
    (x := x) ⟨hx, hp, hm⟩
  have hi : x ∈ cosetSubspace A := by
    intro a n hn
    rcases hn.eq_or_lt with rfl | h
    · fin_cases a
      · exact hE
      · exact hF
      · exact hH
    · exact hp _ _ h
  refine ⟨hi, ?_⟩
  have hz : energy A x = 0 := sugawara_mode_coset A T hi 1 (by decide)
  rwa [hz, neg_smul, eq_comm, neg_eq_zero] at hm

include T in
/-- There is no negative integral energy. At energy zero every current
of nonnegative index vanishes. The ambient grade is the induction variable. -/
theorem eigen_nonpos (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)
    {d : ℂ} {m : ℕ} {x : M} (hx : x ∈ V.grading d)
    (hm : energy A x = -(m : ℂ) • x) :
    x ∈ cosetSubspace A ∧ (m : ℂ) • x = 0 := by
  by_cases hd : ∃ j : ℕ, (j : ℂ) = d
  · obtain ⟨j, rfl⟩ := hd
    induction j using Nat.strong_induction_on generalizing x m with
    | h j ih =>
      apply primary_eigen A T hk hx _ hm
      intro a n hn
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
      have hi : 0 < i := by omega
      have hy := current_grade A a i j hx
      rw [Int.cast_natCast] at hy
      by_cases hij : i ≤ j
      · rw [← Nat.cast_sub hij] at hy
        have e : energy A (Jop A a i x) = -((m + i : ℕ) : ℂ) • Jop A a i x := by
          have he' := current_energy A T hk.ne a i x
          rw [hm, map_smul, Int.cast_natCast] at he'
          push_cast
          linear_combination (norm := module) -he'
        have hz := (ih (j - i) (by omega) e hy).2
        exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by omega : m + i ≠ 0))
      · have h : ¬ ∃ r : ℕ, (r : ℂ) = (j : ℂ) - i := by
          rintro ⟨r, hr⟩
          have e : r + i = j := by exact_mod_cast (eq_sub_iff_add_eq.mp hr)
          omega
        rwa [hV _ h, Submodule.mem_bot] at hy
  · rw [hV _ hd, Submodule.mem_bot] at hx
    exact ⟨hx ▸ (cosetSubspace A).zero_mem, by rw [hx, smul_zero]⟩

local instance : DirectSum.Decomposition V.grading :=
  V.isInternal.chooseDecomposition V.grading

include T in
theorem eigen_nonpos_all (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)
    {m : ℕ} {x : M} (hm : energy A x = -(m : ℂ) • x) :
    x ∈ cosetSubspace A ∧ (m : ℂ) • x = 0 := by
  have hp (d : ℂ) : homogProj V.grading d x ∈ cosetSubspace A ∧
      (m : ℂ) • homogProj V.grading d x = 0 := by
    apply eigen_nonpos A T hk hV (homogProj_mem _ _ _)
    have e := BRST.homogProj_shift V.grading (energy A) (Equiv.refl ℂ)
      (energy_grade A) d x
    rw [hm, map_smul] at e
    exact e.symm
  obtain ⟨s, hs, _⟩ := exists_sum_homogProj V.grading x
  rw [← hs, Finset.smul_sum]
  exact ⟨Submodule.sum_mem _ (fun i _ => (hp i).1), Finset.sum_eq_zero (fun i _ => (hp i).2)⟩

include T in
/-- A possible Jordan chain at zero already terminates at its first vector. -/
theorem energy_mem_iff (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)
    {x : M} : energy A x ∈ cosetSubspace A ↔ x ∈ cosetSubspace A := by
  refine ⟨fun hx => ?_, fun h => ?_⟩
  · have h (a : Fin 3) (n : ℕ) :
        Jop A a n x ∈ cosetSubspace A ∧ (n : ℂ) • Jop A a n x = 0 := by
      apply eigen_nonpos_all A T hk hV
      have e := current_energy A T hk.ne a n x
      rw [show Jop A a n (energy A x) = 0 from hx a _ (Int.natCast_nonneg n),
        zero_sub, Int.cast_natCast] at e
      rw [neg_smul, ← e, neg_neg]
    have hh (a b : Fin 3) : Jop A a 0 (Jop A b 0 x) = 0 := (h b 0).1 a 0 le_rfl
    intro a n hn
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    by_cases hi : i = 0
    · subst i
      change Jop A a 0 x = 0
      fin_cases a
      · have e := (he A x).symm
        rw [hh, hh, sub_zero] at e
        exact (smul_eq_zero.mp e).resolve_left two_ne_zero
      · have e := (hf A x).symm
        rw [hh, hh, sub_zero] at e
        exact (smul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr two_ne_zero)
      · have e := (ef A x).symm
        rw [hh, hh, sub_zero] at e
        exact e
    · exact (smul_eq_zero.mp (h a i).2).resolve_left (by exact_mod_cast hi)
  · rw [show energy A x = 0 from sugawara_mode_coset A T h 1 (by decide)]
    exact (cosetSubspace A).zero_mem

include T in
/-- The entire generalized zero eigenspace equals the current commutant. -/
theorem generalized_zero_iff (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)
    (x : M) : (∃ n : ℕ, (energy A ^ n) x = 0) ↔ x ∈ cosetSubspace A := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      simp only [pow_zero, Module.End.one_apply] at hn
      rw [hn]
      exact (cosetSubspace A).zero_mem
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at hn
      exact (energy_mem_iff A T hk hV).mp (ih _ hn)
  · intro h
    exact ⟨1, by rw [pow_one]; exact sugawara_mode_coset A T h 1 (by decide)⟩

include T in
theorem energy_zero_iff (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)
    (x : M) : energy A x = 0 ↔ x ∈ cosetSubspace A :=
  ⟨fun h => (generalized_zero_iff A T hk hV x).mp ⟨1, by rwa [pow_one]⟩,
    fun h => sugawara_mode_coset A T h 1 (by decide)⟩

end
end VOA.Sl2Sugawara
