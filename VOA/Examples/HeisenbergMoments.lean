/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.CosetVOA
import VOA.Core.MomentFamily
import VOA.Core.RationalFamily
import VOA.Examples.HeisenbergVOA

/-!
# Test case: the rank-one free boson with variable level

The current strongly generates the Fock space. The current commutant is the
vacuum line, and the ambient VOA is simple. Every vacuum moment is a monomial
in the level. This gives a concrete reference family for reconstruction.
-/

namespace VOA.HeisenbergMoments

open ModeCommutant VacuumMoments RationalFamily

noncomputable section

/-- The parameter is the nonzero complex level. -/
def domain : Set (Unit → ℂ) := {x | x () ≠ 0}

abbrev level (x : domain) := x.val ()

/-- The usual current is the single marked field. -/
def boson : Family Unit (fun _ : domain => Fock) where
  alg x := heisenbergVOA (level x) x.property
  gen x _ := osc (level x) (-1) vacuum
  nonzero _ := one_ne_zero

variable (x : domain)

theorem boson_vacuum : (boson.alg x).vacuum = vacuum := rfl

theorem boson_grading : (boson.alg x).grading = gradingZ := rfl

theorem current_action (i : Unit) (n : ℤ) (v : Fock) :
    (boson.alg x).smul (boson.gen x i) n v = osc (level x) n v := by
  change mode (Y _ (osc _ (-1) vacuum)) n v = _
  rw [Y_current, current_mode]

theorem current_weight (i : Unit) : boson.gen x i ∈ (boson.alg x).grading 1 := by
  exact mem_gradingZ_of_gradingW
    (osc_neg_weight (level x) (show (-1 : ℤ) < 0 by decide) vacuum_mem_gradingW)

/-- Creation modes multiply by the independent polynomial variables. -/
theorem strongly_generated : iterProdSpan (boson.alg x) (Set.range (boson.gen x)) = ⊤ := by
  apply eq_top_iff.mpr
  intro p htop
  clear htop
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h := (iterProdSpan (boson.alg x) (Set.range (boson.gen x))).smul_mem c
      (vacuum_mem_iterProdSpan _ _)
    change c • (1 : Fock) ∈ _ at h
    rwa [MvPolynomial.smul_eq_C_mul, mul_one] at h
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | mul_X p n hp =>
    have h := smul_mem_iterProdSpan (boson.alg x) (Set.range (boson.gen x))
      (Set.mem_range_self ()) (show 1 ≤ (n : ℤ) + 1 by omega) hp
    rw [current_action, osc_apply_neg _ (by omega),
      show (-(-((n : ℤ) + 1)) - 1).toNat = n by omega, mul_comm] at h
    exact h

theorem cyclic : Cyclic (boson.alg x) (boson.gen x) :=
  cyclic_of_strong _ _ (strongly_generated x)

theorem denominator : Denominator (boson.alg x) (Set.range (boson.gen x))
    (boson.alg x).conformalVector 1 := by
  refine Denominator.of_generators ?_ (boson.alg x).virasoro (fun _ _ _ _ => rfl)
  rw [strongly_generated]
  exact Submodule.mem_top

/-- The current is homogeneous, so its commutant has a pre-vertex structure
independently of which stress tensor one chooses. -/
def currentRestriction : GradedVARestriction (boson.alg x) :=
  restriction (S := Set.range (boson.gen x)) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, current_weight x i⟩)

/-- Taking all products of the current gives the same commutant. -/
theorem commutant_top : commutant (boson.alg x) (⊤ : Submodule ℂ Fock) =
    commutant (boson.alg x) (Set.range (boson.gen x)) := by
  simpa only [strongly_generated x] using
    commutant_iterProdSpan (boson.alg x) (Set.range (boson.gen x))

theorem commutant_eq : commutant (boson.alg x) (Set.range (boson.gen x)) =
    ℂ ∙ (boson.alg x).vacuum :=
  commutant_eq_vacuum (denominator x).commutes

theorem coset_charge : (denominator x).coset.centralCharge = 0 := by
  rw [Denominator.centralCharge]
  exact sub_self 1

theorem simple : (boson.alg x).IsSimple := by
  apply simple_of_currents (boson.nonzero x) _ _ (denominator x).commutes
  · rintro _ ⟨i, rfl⟩
    exact current_weight x i
  · rintro _ ⟨i, rfl⟩ v
    rw [current_action, osc_zero, LinearMap.zero_apply]

/-- The fibre of level one. -/
def unitLevel : domain := ⟨fun _ => 1, one_ne_zero⟩

/-- Number of annihilation modes. -/
def degree : Word Unit → ℕ
  | [] => 0
  | (_, n) :: w => if 0 < n then degree w + 1 else degree w

theorem act_level (w : Word Unit) (p : Fock) :
    act (boson.alg x) (boson.gen x) w p =
      level x ^ degree w • act (boson.alg unitLevel) (boson.gen unitLevel) w p := by
  induction w with
  | nil => simp [degree]
  | cons l w ih =>
    obtain ⟨i, n⟩ := l
    rw [act_cons, act_cons, current_action, current_action, ih, map_smul, degree]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp only [osc_apply_neg _ hn, ite_eq_right hn.not_gt]
    · simp only [osc_zero, LinearMap.zero_apply, smul_zero]
    · rw [ite_eq_left hn, pow_succ, mul_smul, osc_apply_pos _ hn, osc_apply_pos _ hn,
        show level unitLevel = 1 by rfl, one_smul, smul_comm (level x) (n : ℂ)]

/-- All vacuum moments depend polynomially on the level. -/
theorem coeff_level (w : Word Unit) :
    boson.coeff w x = level x ^ degree w * boson.coeff w unitLevel := by
  exact moment_of_act_smul (boson.alg x) (boson.gen x)
    (boson.alg unitLevel) (boson.gen unitLevel) (boson.nonzero x) (boson.nonzero unitLevel)
    ((boson_vacuum x).trans (boson_vacuum unitLevel).symm)
    ((boson_grading x).trans (boson_grading unitLevel).symm) w _ (act_level x w vacuum)

theorem rationalMoments : boson.HasMomentsIn (rationalFunctions domain) := by
  intro w
  refine ⟨MvPolynomial.X () ^ degree w * MvPolynomial.C (boson.coeff w unitLevel), 1, ?_⟩
  intro y
  simp only [map_one, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, div_one]
  exact ⟨one_ne_zero, coeff_level y w⟩

section
open MvPolynomial

theorem level_mem : (fun x : domain => level x) ∈ rationalFunctions domain :=
  ⟨X (), 1, fun _ => by simp⟩

/-- An independent proof from the explicit mode expansions on constant sections. -/
theorem rationalMoments_via_modes : boson.HasMomentsIn (rationalFunctions domain) := by
  refine Family.moments_of_modes boson (rationalFunctions domain) (β := Fock)
    (fun p _ => p) vacuum (fun x => (boson_vacuum x).symm) ?_ ?_
  · intro p
    have h : (fun x : domain => bra (boson.alg x) (boson.nonzero x) p) =
        fun _ => bra (boson.alg unitLevel) (boson.nonzero unitLevel) p := by
      funext x
      rw [bra_eq (boson.alg x) (boson.alg unitLevel) (boson.nonzero x)
        (boson.nonzero unitLevel) ((boson_vacuum x).trans (boson_vacuum unitLevel).symm)
        ((boson_grading x).trans (boson_grading unitLevel).symm)]
    rw [h]
    exact RationalOn.const _
  · intro i n p
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · refine ⟨{X (-n - 1).toNat * p}, fun _ _ => 1, fun _ _ => RationalOn.const 1, fun x => ?_⟩
      rw [current_action, osc_apply_neg _ hn, Finset.sum_singleton, one_smul]
    · refine ⟨∅, fun _ _ => 0, fun _ h => absurd h (Finset.notMem_empty _), fun x => ?_⟩
      rw [current_action, osc_zero, LinearMap.zero_apply, Finset.sum_empty]
    · refine ⟨{(n : ℂ) • pderiv (n - 1).toNat p}, fun _ x => level x,
        fun _ _ => level_mem, fun x => ?_⟩
      rw [current_action, osc_apply_pos _ hn, Finset.sum_singleton, smul_comm]

end

/-- A normalization check. The two-point coefficient reads off the level. -/
theorem two_point : boson.coeff [((), 1), ((), -1)] x = level x := by
  have h : osc (level x) 1 (osc (level x) (-1) vacuum) = level x • vacuum := by
    have hc := DFunLike.congr_fun (osc_comm (level x) 1 (-1)) vacuum
    simp only [LinearMap.sub_apply, Module.End.mul_apply, osc_vacuum (level x) 1 zero_le_one,
      map_zero, sub_zero, add_neg_cancel, ite_true, Int.cast_one, one_mul, LinearMap.smul_apply,
      LinearMap.id_apply] at hc
    exact hc
  unfold Family.coeff
  rw [moment_eq, act_cons, act_cons, act_nil, current_action, current_action, boson_vacuum,
    h, map_smul, ← boson_vacuum x, bra_vacuum, smul_eq_mul, mul_one]

variable {U : domain → Type*} [∀ t, AddCommGroup (U t)] [∀ t, Module ℂ (U t)]
variable (G : Family Unit U)

/-- The set of levels on which a coefficient agrees can depend on the word. -/
def MatchesInfinitelyOften : Prop :=
  ∀ w, {x | boson.coeff w x = G.coeff w x}.Infinite

theorem samples (h : MatchesInfinitelyOften G) :
    boson.AgreeOnSamples G (rationalFunctions domain) :=
  fun w => ⟨_, determines_of_infinite (h w), fun _ hx => hx⟩

/-- Recognize the free boson from samples at infinitely many levels. Simplicity and cyclicity
of the comparison family are needed only at the target level. The hypothesis
on the stress tensor uses the usual quadratic Sugawara expression. -/
theorem recognize (hr : G.HasMomentsIn (rationalFunctions domain)) (h : MatchesInfinitelyOften G)
    (hc : Cyclic (G.alg x) (G.gen x)) (hs : (G.alg x).IsSimple)
    (hω : (G.alg x).conformalVector =
      (1 / (2 * level x)) • (G.alg x).smul (G.gen x ()) (-1) (G.gen x ())) :
    ∃! e : Fock ≃ₗ[ℂ] U x, IsVOAHom (boson.alg x) (G.alg x) e.toLinearMap ∧
      (∀ i, e (boson.gen x i) = G.gen x i) ∧
      e (boson.alg x).conformalVector = (G.alg x).conformalVector := by
  obtain ⟨e, ⟨hh, hg⟩, hu⟩ := Family.reconstruct_at rationalMoments hr (samples G h) x
    (cyclic x) hc (simple x) hs
  refine ⟨e, ⟨hh, hg, ?_⟩, fun e' he => hu e' ⟨he.1, he.2.1⟩⟩
  have hsug : (boson.alg x).conformalVector =
      (1 / (2 * level x)) • (boson.alg x).smul (boson.gen x ()) (-1) (boson.gen x ()) := by
    rw [current_action]
    rfl
  rw [hsug, hω, map_smul]
  have hm := hh.map_smul (boson.gen x ()) (-1) (boson.gen x ())
  simp only [LinearEquiv.coe_coe, hg] at hm
  rw [hm]

end
end VOA.HeisenbergMoments

namespace VOA

/-- Simplicity of the rank-one Heisenberg VOA at any nonzero level. -/
theorem heisenbergVOA_isSimple (k : ℂ) (hk : k ≠ 0) : (heisenbergVOA k hk).IsSimple :=
  HeisenbergMoments.simple ⟨fun _ => k, hk⟩

/-- The single current strongly generates the rank-one Heisenberg VOA. -/
theorem heisenbergVOA_strongly_generated (k : ℂ) (hk : k ≠ 0) :
    iterProdSpan (heisenbergVOA k hk) {osc k (-1) vacuum} = ⊤ := by
  let x : HeisenbergMoments.domain := ⟨fun _ => k, hk⟩
  have e : Set.range (HeisenbergMoments.boson.gen x) = {osc k (-1) vacuum} := by
    ext v
    exact ⟨by rintro ⟨i, rfl⟩; rfl, by rintro rfl; exact ⟨(), rfl⟩⟩
  rw [← e]
  exact HeisenbergMoments.strongly_generated x

end VOA
