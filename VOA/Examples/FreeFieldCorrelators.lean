/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Examples.BetaGammaInstance
import VOA.Examples.HeisenbergVOA
import VOA.Examples.SymplecticFermionVOA
import VOA.SphereCorrelators.TwoThreePoint
import VOA.SphereCorrelators.Wick

/-!
# Correlation functions of free fields

The generators of three standard examples are free fields in the sense of
`SphereCorrelators.FreeFields`:

* the current of the free boson of level `k`, `J(z) J(w) ∼ k / (z - w)²`;
* the symplectic bosons `β`, `γ` of weight `1/2`, `β(z) γ(w) ∼ 1 / (z - w)`;
* the symplectic fermions, two odd currents with `χᵃ(z) χᵇ(w) ∼ ωᵃᵇ / (z - w)²`.

Wick's theorem gives all their correlation functions.  In the last two examples weight and
statistics are not related in the usual way: symplectic bosons are even of weight `1/2`, symplectic
fermions are odd of weight `1`.

## Main declarations

* `heisenbergVac`, `bgVac`, `sfVac` — the vacuum functionals.
* `heisenberg_freeFields`, `bg_freeFields`, `sf_freeFields` — **the generators are free fields.**
* `heisenberg_four`, `bg_four`, `sf_four` — their four-point functions.
* `heisenberg_two_conformalVector`, `bg_two_conformalVector`, `sf_two_conformalVector` — the
  two-point functions of the conformal vectors, with the central charges `1`, `-1` and `-2`.
-/

namespace VOA.FreeFieldCorrelators

open SphereCorrelators

noncomputable section

/-! ## The free boson -/

section Heisenberg

variable (k : ℂ) (hk : k ≠ 0)

/-- The vacuum functional of the free boson. -/
def heisenbergVac : VacuumFunctional (heisenbergVOA k hk).toSuper.toSuperNearVOA :=
  .ofVOA (heisenbergVOA k hk) one_ne_zero

/-- The current of the free boson is a free field, `J(z) J(w) ∼ k / (z - w)²`. -/
theorem heisenberg_freeFields : FreeFields (heisenbergVac k hk)
    (fun _ : Unit => osc k (-1) vacuum) (fun _ => 0) (fun _ _ => 1) (fun _ _ => k) where
  mem_parity _ := by
    change _ ∈ (ParityGrading.even Fock).parity 0
    simp
  map_eq_zero _ := vacCoord_of_mem_ne _ _ one_ne_zero
    (mem_gradingZ_of_gradingW (osc_neg_weight k (by decide) vacuum_mem_gradingW))
  smul_eq _ _ m := by
    change mode (Y k (osc k (-1) vacuum)) m (osc k (-1) vacuum) = if m = 1 then k • vacuum else 0
    have h := LinearMap.congr_fun (osc_comm k m (-1)) vacuum
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, osc_vacuum k m (by omega),
      map_zero, sub_zero, LinearMap.smul_apply, LinearMap.id_apply] at h
    rw [Y_current, current_mode, h]
    rcases eq_or_ne m 1 with rfl | hm
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right hm, zero_smul]

/-- `⟨J(z₀) J(z₁)⟩ = k / (z₀ - z₁)²`. -/
theorem heisenberg_two :
    sphereCorr (heisenbergVac k hk) 2 ![osc k (-1) vacuum, osc k (-1) vacuum] =
      k • zPole 2 0 1 1 :=
  (heisenberg_freeFields k hk).sphereCorr_two () ()

/-- The four-point function of the current is `k²` times the sum over the three pairings. -/
theorem heisenberg_four :
    sphereCorr (heisenbergVac k hk) 4
        ![osc k (-1) vacuum, osc k (-1) vacuum, osc k (-1) vacuum, osc k (-1) vacuum] =
      (k * k) • (zPole 4 0 1 1 * zPole 4 2 3 1 + zPole 4 0 2 1 * zPole 4 1 3 1 +
        zPole 4 0 3 1 * zPole 4 1 2 1) := by
  rw [(heisenberg_freeFields k hk).sphereCorr_four () () () ()]
  simp [smul_add]

/-- `⟨T(z₀) T(z₁)⟩ = (1/2) / (z₀ - z₁)⁴` for the free boson, whose central charge is `1`. -/
theorem heisenberg_two_conformalVector :
    sphereCorr (heisenbergVac k hk) 2 ![ω k, ω k] = (1 / 2 : ℂ) • zDiff 2 0 1 ^ (-4 : ℤ) :=
  sphereCorr_two_conformalVector (heisenbergVac k hk) (VacuumFunctional.ofVOA_of_mem_ne _ _)

end Heisenberg

/-! ## Symplectic bosons -/

section BetaGamma

open BetaGamma BGInst BGGrad

/-- The nonzero weights of the symplectic bosons are positive half-integers. -/
theorem bgSVOA_pos (h : ℂ) (hh : h ≠ 0) (hne : bgSVOA.grading h ≠ ⊥) : 0 < h.re := by
  obtain ⟨n, hn⟩ := exists_nat_two_mul_of_gradingBG_ne_bot hne
  obtain rfl : h = n / 2 := by rw [hn]; ring
  have hn0 : n ≠ 0 := by rintro rfl; simp at hh
  simpa using Nat.pos_of_ne_zero hn0

/-- The vacuum functional of the symplectic bosons. -/
def bgVac : VacuumFunctional bgSVOA.toSuperNearVOA := .ofSuperVOA bgSVOA one_ne_zero bgSVOA_pos

/-- The states `β` and `γ`. -/
def bgState : Fin 2 → BetaGamma.Fock := ![MvPolynomial.X (.inl 0), MvPolynomial.X (.inr 0)]

/-- The symplectic form of the operator products of `β` and `γ`. -/
def bgForm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The symplectic bosons are free fields, `β(z) γ(w) ∼ 1 / (z - w)`. -/
theorem bg_freeFields : FreeFields bgVac bgState (fun _ => 0) (fun _ _ => 0) bgForm where
  mem_parity _ := bgSVA_mem_parity_zero _
  map_eq_zero i := by
    have h (j : ℕ ⊕ ℕ) (hj : bgWt j = 1 / 2) : bgVac (MvPolynomial.X j) = 0 :=
      VacuumFunctional.ofSuperVOA_of_mem_ne _ _ _ _ (by rw [hj]; norm_num) _ (X_mem_gradingBG j)
    fin_cases i
    exacts [h (.inl 0) (by simp), h (.inr 0) (by simp)]
  smul_eq i j m := by
    have hβ (x : BetaGamma.Fock) : mode (bgSVA.Y (MvPolynomial.X (.inl 0))) m x =
        der (.inr m) x := by
      rw [bgSVA_Y_beta, mode_apply, BG.betaZ_of_neg (by omega),
        show (-(-(m : ℤ) - 1) - 1).toNat = m by omega]
    have hγ (x : BetaGamma.Fock) : mode (bgSVA.Y (MvPolynomial.X (.inr 0))) m x =
        -der (.inl m) x := by
      rw [bgSVA_Y_gamma, mode_apply, BG.gammaZ_of_neg (by omega),
        show (-(-(m : ℤ) - 1) - 1).toNat = m by omega, LinearMap.neg_apply]
    change mode (bgSVA.Y (bgState i)) m (bgState j) = if m = 0 then bgForm i j • BG.vac else 0
    fin_cases i <;> fin_cases j
    all_goals
      simp only [bgState, bgForm, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, hβ, hγ, der_apply, MvPolynomial.pderiv_X, BG.vac]
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · simp [hm, hm.symm]

/-- The two-point functions of the symplectic bosons. -/
theorem bg_two (a b : Fin 2) :
    sphereCorr bgVac 2 ![bgState a, bgState b] = bgForm a b • zPole 2 0 1 0 :=
  bg_freeFields.sphereCorr_two a b

/-- The four-point functions of the symplectic bosons. -/
theorem bg_four (a b c d : Fin 2) :
    sphereCorr bgVac 4 ![bgState a, bgState b, bgState c, bgState d] =
      (bgForm a b * bgForm c d) • (zPole 4 0 1 0 * zPole 4 2 3 0) +
      (bgForm a c * bgForm b d) • (zPole 4 0 2 0 * zPole 4 1 3 0) +
      (bgForm a d * bgForm b c) • (zPole 4 0 3 0 * zPole 4 1 2 0) := by
  rw [bg_freeFields.sphereCorr_four]
  simp

/-- `⟨T(z₀) T(z₁)⟩ = (-1/2) / (z₀ - z₁)⁴` for the symplectic bosons, whose central charge is
`-1`. -/
theorem bg_two_conformalVector :
    sphereCorr bgVac 2 ![bgOmega, bgOmega] = (-1 / 2 : ℂ) • zDiff 2 0 1 ^ (-4 : ℤ) :=
  sphereCorr_two_conformalVector bgVac (VacuumFunctional.ofSuperVOA_of_mem_ne _ _ _)

end BetaGamma

/-! ## Symplectic fermions -/

section SymplecticFermion

open SympFerm

/-- The nonzero weights of the symplectic fermions are positive integers. -/
theorem sympFermSVOA_pos (h : ℂ) (hh : h ≠ 0) (hne : sympFermSVOA.grading h ≠ ⊥) : 0 < h.re := by
  obtain ⟨l, hl⟩ : (sfWordsAt h).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hne ?_
    change Submodule.span ℂ (stWordSF '' sfWordsAt h) = ⊥
    rw [hemp, Set.image_empty, Submodule.span_empty]
  obtain rfl : ((sfWeight l : ℕ) : ℂ) = h := hl
  rw [Complex.natCast_re, Nat.cast_pos]
  exact Nat.pos_of_ne_zero fun h0 => hh (by rw [h0, Nat.cast_zero])

/-- The vacuum functional of the symplectic fermions. -/
def sfVac : VacuumFunctional sympFermSVOA.toSuperNearVOA :=
  .ofSuperVOA sympFermSVOA one_ne_zero sympFermSVOA_pos

/-- The two odd currents. -/
def sfState (a : Fin 2) : FockSF := creSF a 0 vacSF

theorem sfState_mem_parity (a : Fin 2) : sfState a ∈ sympFermSVOA.parity 1 :=
  stWordSF_mem_evenOdd [(0, a)]

/-- The symplectic fermions are free fields, `χᵃ(z) χᵇ(w) ∼ ωᵃᵇ / (z - w)²`. -/
theorem sf_freeFields : FreeFields sfVac sfState (fun _ => 1) (fun _ _ => 1) sfOmega where
  mem_parity a := sfState_mem_parity a
  map_eq_zero a := sfVac.apply_odd (sfState_mem_parity a)
  smul_eq a b m := by
    change mode (YSF (sfState a)) m (sfState b) = if m = 1 then sfOmega a b • vacSF else 0
    have hY : YSF (sfState a) = chi a := by
      rw [show sfState a = stWordSF [(0, a)] from rfl, YSF_word, YwordSF_singleton,
        sfGenField_zero_eq]
    have hc : chi a (-(m : ℤ) - 1) = annSF a m := by
      rw [chi, ite_eq_right (by omega), show (-(-(m : ℤ) - 1) - 1).toNat = m by omega]
    have h₀ : annSF a m vacSF = 0 := by
      rw [← hc, ← hY]
      exact YSF_creation_neg _ (by omega)
    have h := annSF_creSF_omega a b m 0 vacSF
    rw [h₀, map_zero, add_zero] at h
    rw [hY, mode_apply, hc, sfState, h]
    rcases eq_or_ne m 1 with rfl | hm
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right hm, zero_smul]

/-- The two-point functions of the symplectic fermions. -/
theorem sf_two (a b : Fin 2) :
    sphereCorr sfVac 2 ![sfState a, sfState b] = sfOmega a b • zPole 2 0 1 1 :=
  sf_freeFields.sphereCorr_two a b

/-- The four-point functions of the symplectic fermions; the second term carries the sign of the
exchange of two odd fields. -/
theorem sf_four (a b c d : Fin 2) :
    sphereCorr sfVac 4 ![sfState a, sfState b, sfState c, sfState d] =
      (sfOmega a b * sfOmega c d) • (zPole 4 0 1 1 * zPole 4 2 3 1) -
      (sfOmega a c * sfOmega b d) • (zPole 4 0 2 1 * zPole 4 1 3 1) +
      (sfOmega a d * sfOmega b c) • (zPole 4 0 3 1 * zPole 4 1 2 1) := by
  rw [sf_freeFields.sphereCorr_four, koszul_one_one, neg_one_mul, neg_smul, neg_mul_neg, one_mul,
    one_mul, sub_eq_add_neg]

/-- `⟨T(z₀) T(z₁)⟩ = - 1 / (z₀ - z₁)⁴` for the symplectic fermions, whose central charge is
`-2`. -/
theorem sf_two_conformalVector :
    sphereCorr sfVac 2 ![ωSF, ωSF] = (-1 : ℂ) • zDiff 2 0 1 ^ (-4 : ℤ) := by
  refine (sphereCorr_two_conformalVector sfVac
    (VacuumFunctional.ofSuperVOA_of_mem_ne _ _ _)).trans ?_
  rw [show sympFermSVOA.toSuperNearVOA.centralCharge = -2 from rfl, neg_div, div_self two_ne_zero]

end SymplecticFermion

end

end VOA.FreeFieldCorrelators
