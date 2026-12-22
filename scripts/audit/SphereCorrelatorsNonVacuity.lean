/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
/-
Non-vacuity witnesses for the headline results on correlation functions on the sphere
(audit probe; not part of `lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met. The headlines with
nontrivial hypotheses are instantiated here at concrete algebras, with every hypothesis discharged
by a library theorem or a closed proof. This rules out unsatisfiable hypotheses for the theorems
that are listed. It does not certify the strength of their conclusions. The algebras are
* the universal affine vertex algebra of sl₂ at level -8/5, which is not simple, and its simple
  quotient;
* free bosons, also with a background charge, and the coset of `r + 1` free bosons by one of them;
* the symplectic fermions;
* a Koszul complex with constant fields.
The free-field theorems are instantiated in `VOA/Examples/FreeFieldCorrelators.lean`.

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/SphereCorrelatorsNonVacuity.lean
-/
import VOA.Core.BRSTCurrent
import VOA.Examples.AffineSl2NotSimple85
import VOA.Examples.ConstantFields
import VOA.Examples.FreeBosonGeneralC
import VOA.Examples.FreeFieldCorrelators
import VOA.Examples.HeisenbergReconstruction
import VOA.SphereCorrelators

/-- `witness name := proof` declares `theorem name : type_of% proof := proof`, so that the
statement is exactly the instantiated headline. -/
local macro doc:(docComment)? "witness " n:ident " := " t:term : command =>
  `($[$doc]? theorem $n : type_of% $t := $t)

namespace VOA.SphereCorrelatorsNonVacuity

open SphereCorrelators

noncomputable section

/-! ## The affine vertex algebra of `sl₂` at level `-8/5` -/

section Affine

open AffineVOA Sl2NotSimple85 QuotVOA

/-- The universal affine vertex algebra of `sl₂` at level `-8/5`. -/
abbrev affine := affineSl2VOA_closed (-8 / 5 : ℂ) WakLY.hk85

/-- `MobiusVacuumFunctional.ofVOA`. -/
def affineVac : MobiusVacuumFunctional affine.toSuper.toSuperNearVOA :=
  .ofVOA affine vacuum85_ne_zero qp85

/-- The currents `e`, `f`, `h`, for `a = 0, 1, 2`. -/
def current (a : Fin 3) : WakModule (-8 / 5) := J _ a (-1) (vacuumA _)

theorem current_mem (a : Fin 3) : current a ∈ affine.grading 1 :=
  Vir.current_state_mem _ a

theorem current_mem_grading (a : Fin 3) :
    current a ∈ affine.toSuper.toSuperNearVOA.grading 1 := by
  change _ ∈ affine.toPreVertexAlgebra.gradingC 1
  rw [← Int.cast_one, PreVertexAlgebra.gradingC_intCast]
  exact current_mem a

theorem current_even (a : Fin 3) : current a ∈ affine.toSuper.toSuperNearVOA.parity 0 := by
  change _ ∈ (ParityGrading.even _).parity 0
  simp

theorem smul_current (a : Fin 3) (n : ℤ) (x : WakModule (-8 / 5)) :
    affine.toSuper.toSuperNearVOA.smul (current a) n x = J _ a n x := by
  change mode (YA _ WakLY.hk85 (J _ a (-1) (vacuumA _))) n x = _
  rw [Vir.YA_current_state, Vir.mode_Jfield]

theorem L_current (a : Fin 3) (m : ℕ) (hm : 1 ≤ m) :
    affine.toSuper.toSuperNearVOA.L m (current a) = 0 := by
  have h := Vir.smul_omega_current_ge2 (-8 / 5) WakLY.hk85 a (j := m + 1) (by omega)
  push_cast at h
  exact h

/-- The products of the currents: `J^a₍₀₎ J^b = ∑ f^{ab}_d J^d`. -/
theorem current_zero_current (a b : Fin 3) :
    affine.toSuper.toSuperNearVOA.smul (current a) 0 (current b) =
      ∑ d, fabc a b d • current d :=
  (smul_current a 0 _).trans (Vir.J0_current _ b a)

/-- `J^a₍₁₎ J^b = -8/5 κ^{ab} 𝟙`. -/
theorem current_one_current (a b : Fin 3) :
    affine.toSuper.toSuperNearVOA.smul (current a) 1 (current b) =
      (-8 / 5 * kappa a b) • affine.toSuper.toSuperNearVOA.vacuum :=
  (smul_current a 1 _).trans (Vir.J1_neg1_vac _ a b)

/-- `sphereCorr_two_ofVOA`: the two-point functions of the currents. -/
witness two_currents := fun a b : Fin 3 =>
  sphereCorr_two_ofVOA affine vacuum85_ne_zero qp85 (p := 1) (current_mem a) (current_mem b)
    (L_current a 1 le_rfl)

/-- `sphereCorr_two_quasiPrimary_of_ne`: a current and the conformal vector are orthogonal. -/
witness current_conformalVector := fun a : Fin 3 =>
  sphereCorr_two_quasiPrimary_of_ne affineVac (show (1 : ℂ) ≠ 2 by norm_num)
    (current_mem_grading a) affine.toSuper.toSuperNearVOA.conformal_mem (L_current a 1 le_rfl)
    ((affine.toSuper.toSuperNearVOA.L_conformalVector_of_pos one_pos).trans
      (ite_eq_right (by norm_num)))

/-- `sphereCorr_three_current`: the three-point function of `e`, `f` and `h` is
`-16/5 (z₀ - z₁)⁻¹ (z₀ - z₂)⁻¹ (z₁ - z₂)⁻¹`. -/
theorem three_currents :
    sphereCorr affineVac.toVacuumFunctional 3 ![current 0, current 1, current 2] =
      (-16 / 5 : ℂ) • (zDiff 3 0 1 * zDiff 3 0 2 * zDiff 3 1 2)⁻¹ := by
  rw [sphereCorr_three_current affineVac (current_mem_grading 0) (current_mem_grading 1)
    (current_mem_grading 2) (L_current 0 1 le_rfl) (L_current 1 1 le_rfl) (L_current 2 1 le_rfl),
    current_zero_current]
  simp [Fin.sum_univ_three, fabc, current_one_current, kappa]
  norm_num

/-- `sphereCorr_three_quasiPrimary` for three states of different weights, two currents and the
conformal vector. -/
witness current_current_conformalVector := fun a b : Fin 3 =>
  sphereCorr_three_quasiPrimary affineVac (h := ![1, 1, 2])
    (v := ![current a, current b, affine.toSuper.toSuperNearVOA.conformalVector])
    (Fin.forall_fin_succ.mpr ⟨current_mem_grading a, Fin.forall_fin_two.mpr
      ⟨current_mem_grading b, affine.toSuper.toSuperNearVOA.conformal_mem⟩⟩)
    (Fin.forall_fin_succ.mpr ⟨L_current a 1 le_rfl, Fin.forall_fin_two.mpr
      ⟨L_current b 1 le_rfl, (affine.toSuper.toSuperNearVOA.L_conformalVector_of_pos one_pos).trans
        (ite_eq_right (by norm_num))⟩⟩)
    (a := 0) (b := 2) (c := 2) (by simp; norm_num) (by simp) (by simp)

/-- `exists_int_of_sphereCorr_three_ne_zero`: its hypotheses hold for `e`, `f` and `h`. -/
witness three_currents_exponents :=
  exists_int_of_sphereCorr_three_ne_zero affineVac (h := fun _ => 1)
    (v := ![current 0, current 1, current 2])
    (by simp [Fin.forall_fin_succ, current_mem_grading])
    (by simpa [Fin.forall_fin_succ] using fun a => L_current a 1 le_rfl)
    (by
      rw [three_currents]
      exact smul_ne_zero (by norm_num) (inv_ne_zero (mul_ne_zero (mul_ne_zero
        (zDiff_ne_zero (by decide)) (zDiff_ne_zero (by decide))) (zDiff_ne_zero (by decide)))))

/-- `sphereCorr_charge_conservation`: `⟨e(z₀) e(z₁)⟩ = 0`, since `e` has charge `2` under `h`. -/
theorem charge_conservation :
    sphereCorr affineVac.toVacuumFunctional 2 ![current 0, current 0] = 0 := by
  have h := sphereCorr_charge_conservation affineVac.toVacuumFunctional (current_even 2)
    (VacuumFunctional.ofVOA_smul_zero affine vacuum85_ne_zero (current_mem 2)) (c := fun _ => 2)
    (w := ![current 0, current 0]) (by
      simp [Fin.forall_fin_two, current_zero_current, Fin.sum_univ_three, fabc])
  exact (smul_eq_zero.mp h).resolve_left (by simp)

/-- `sphereCorr_specialConformal_quasiPrimary` for the three currents. -/
witness special_conformal := sphereCorr_specialConformal_quasiPrimary affineVac (h := fun _ => 1)
  current_mem_grading fun a => L_current a 1 le_rfl

/-- `sphereCorr_conformalVector_primary` for two currents. -/
witness conformalVector_currents := fun a b : Fin 3 =>
  sphereCorr_conformalVector_primary affineVac.toVacuumFunctional affineVac.map_conformalVector
    (h := fun _ => 1) (w := ![current a, current b])
    (Fin.forall_fin_two.mpr ⟨current_mem_grading a, current_mem_grading b⟩)
    (Fin.forall_fin_two.mpr ⟨L_current a, L_current b⟩)

/-- `Screening.isSuperScreening_of_primary` for a current. -/
witness current_screening := fun a : Fin 3 =>
  Screening.isSuperScreening_of_primary _ (current_mem_grading a) (current_even a) (L_current a)

/-- `isSimple_iff_sphereCorr_two`: some nonzero state has vanishing two-point functions. -/
theorem exists_ne_zero_sphereCorr_two_eq_zero : ∃ x : WakModule (-8 / 5), x ≠ 0 ∧
    ∀ y, sphereCorr (VacuumFunctional.ofVOA affine vacuum85_ne_zero) 2 ![x, y] = 0 := by
  by_contra! h
  refine not_isSimple_85 ((isSimple_iff_sphereCorr_two _ vacuum85_ne_zero).mpr fun x hx => ?_)
  by_contra hx0
  obtain ⟨y, hy⟩ := h x hx0
  exact hy (hx y)

/-- `exists_linearMap_of_sphereCorr_map` for the projection to the simple quotient. -/
witness projection := exists_linearMap_of_sphereCorr_map
  ((isSimple_iff_correlatorRadical_eq_bot (maxQuotientVOA affine)
    (isSimple_maxQuotientVOA' affine vacuum85_ne_zero).vacuum_ne_zero).mp
      (isSimple_maxQuotientVOA' affine vacuum85_ne_zero))
  (maxGradedIdeal affine).mkQ_surjective fun _ => sphereCorr_maxQuotient vacuum85_ne_zero

/-- `CorrelatorSystem.exists_linearEquiv`: the algebra that is reconstructed from the correlation
functions of the universal algebra is its simple quotient. -/
witness reconstruction_simple := (CorrelatorSystem.ofMobius affineVac).exists_linearEquiv
  ((isSimple_iff_correlatorRadical_eq_bot (maxQuotientVOA affine)
    (isSimple_maxQuotientVOA' affine vacuum85_ne_zero).vacuum_ne_zero).mp
      (isSimple_maxQuotientVOA' affine vacuum85_ne_zero))
  (maxGradedIdeal affine).mkQ_surjective fun _ => sphereCorr_maxQuotient vacuum85_ne_zero

/-- `ConformalCorrelatorSystem`: the correlation functions of the universal algebra form a system
with a stress tensor, and the reconstructed algebra has the same correlation functions. -/
witness reconstruction :=
  (ConformalCorrelatorSystem.ofMobius affineVac).sphereCorr_toVacuumFunctional

end Affine

/-! ## Free bosons and their cosets -/

section Heisenberg

open HeisenbergCoset VacuumMoments

variable {k : ℂ} (hk : k ≠ 0) (r : ℕ) (a : Fin (r + 1))

/-- `existsUnique_linearEquiv_of_sphereCorr_eq`: `r` free bosons are isomorphic to the coset of
`r + 1` free bosons by one of them, since the currents have the same correlation functions. -/
witness coset_unique := existsUnique_linearEquiv_of_sphereCorr_eq
  (cyclic_of_strong _ _ (ambient_generated hk r)) (cyclic_of_strong _ _ (residual_generated hk a))
  (ambient_simple hk r) (residual_simple hk a)
  ((moment_eq_iff_sphereCorr_eq _ _).mp (moments hk a))

/-- `existsUnique_linearEquiv_maxQuotient_of_sphereCorr_eq` for the same algebras. -/
witness coset_unique_maxQuotient := existsUnique_linearEquiv_maxQuotient_of_sphereCorr_eq
  (cyclic_of_strong _ _ (ambient_generated hk r)) (cyclic_of_strong _ _ (residual_generated hk a))
  (ambient_simple hk r).vacuum_ne_zero (residual_simple hk a).vacuum_ne_zero
  ((moment_eq_iff_sphereCorr_eq _ _).mp (moments hk a))

/-- `isSimple_iff_sphereCorr_two`: in a simple algebra every nonzero state has a nonzero two-point
function. -/
witness boson_two_ne_zero :=
  (isSimple_iff_sphereCorr_two _ (ambient_simple hk r).vacuum_ne_zero).mp (ambient_simple hk r)

/-- `CorrelatorSystem.exists_linearEquiv_ofSuperNearVOA`: free bosons are recovered from their
correlation functions. -/
witness boson_reconstruction := CorrelatorSystem.exists_linearEquiv_ofSuperNearVOA
  (ω := .ofVOA (ambient r hk) (ambient_simple hk r).vacuum_ne_zero)
  (VacuumFunctional.ofVOA_of_mem_ne _ _)
  ((isSimple_iff_correlatorRadical_eq_bot _ _).mp (ambient_simple hk r))

end Heisenberg

/-! ## The free boson with a background charge -/

section BackgroundCharge

open FBgc

variable (lam : ℂ) {n : ℕ} (w : Fin n → Fock)

/-- The coefficient of the vacuum, for the conformal vector `ω - λ a₋₂𝟙`. -/
def chargedVac : VacuumFunctional (freeBosonVOA lam).toSuper.toSuperNearVOA :=
  .ofVOA (freeBosonVOA lam) one_ne_zero

/-- The functional `chargedVac` is not Möbius invariant for `λ ≠ 0`, since `L₁ a₋₁𝟙 = 2λ𝟙`. -/
theorem chargedVac_L_one (hlam : lam ≠ 0) :
    chargedVac lam ((freeBosonVOA lam).toSuper.toSuperNearVOA.L 1 (osc 1 (-1) vacuum)) ≠ 0 := by
  have h : mode (Y 1 (omegaLD lam)) (1 + 1) (osc 1 (-1) vacuum) = (2 * lam) • vacuum := by
    have hosc := LinearMap.congr_fun (osc_comm 1 1 (-1)) vacuum
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      osc_vacuum 1 1 zero_le_one, map_zero, sub_zero] at hosc
    rw [mode_Y_omegaLD, Lld, LinearMap.add_apply, LinearMap.smul_apply, Lvir_osc 1 one_ne_zero,
      Lvir_vacuum 1 (by norm_num), hosc]
    simp [mul_comm lam, one_add_one_eq_two]
  change chargedVac lam (mode (Y 1 (omegaLD lam)) (1 + 1) (osc 1 (-1) vacuum)) ≠ 0
  rw [h, map_smul]
  exact smul_ne_zero (mul_ne_zero two_ne_zero hlam)
    ((chargedVac lam).apply_vacuum.trans_ne one_ne_zero)

/-- `sphereCorr_dilation` for `chargedVac`. -/
witness charged_dilation :=
  sphereCorr_dilation (chargedVac lam) (VacuumFunctional.ofVOA_of_mem_ne _ _) w

/-- `sphereCorr_conformalVector` for `chargedVac`. -/
witness charged_conformalVector := sphereCorr_conformalVector (chargedVac lam)
  (VacuumFunctional.ofVOA_of_mem_ne _ _ 2 two_ne_zero _ (SuperNearVOA.conformal_mem _)) w

end BackgroundCharge

/-! ## Symplectic fermions -/

section SymplecticFermions

open FreeFieldCorrelators SympFerm

theorem fermion_mem : sfState 0 ∈ sympFermSVOA.grading 1 := by
  have h := stWordSF_mem_gradingSF [(0, 0)]
  rwa [show ((sfWeight [(0, 0)] : ℕ) : ℂ) = 1 by simp [sfWeight]] at h

theorem fermion_zero_mode (x : FockSF) :
    sympFermSVOA.toSuperNearVOA.smul (sfState 0) 0 x = 0 := by
  change mode (YSF (sfState 0)) 0 x = 0
  rw [show sfState 0 = stWordSF [(0, 0)] from rfl, YSF_word, YwordSF_singleton, sfGenField_zero_eq,
    mode_apply, chi, ite_eq_right (by decide)]
  exact LinearMap.congr_fun (annSF_zero 0) x

/-- `BRST.ofCurrent`: its hypotheses hold for a symplectic fermion. The differential is zero. -/
def fermionComplex : BRST.BRSTComplex sympFermSVOA.toSuperNearVOA.toSuperVertexAlgebra :=
  BRST.ofCurrent _ (fun g => if g = 0 then ⊤ else if g = 1 then ⊥ else ⊥)
    (SupercommutativeAlgebra.isInternal_of_isCompl isCompl_top_bot zero_ne_one) (sfState 0)
    fermion_mem (sfState_mem_parity 0) (fun g v _ => by rw [fermion_zero_mode]; exact zero_mem _)
    ⟨0, by rw [fermion_zero_mode, map_zero]⟩

/-- `FreeFields.sphereCorr_congr`: the correlation functions of the symplectic fermions do not
depend on the choice of the vacuum functional. -/
theorem fermion_unique (ω : VacuumFunctional sympFermSVOA.toSuperNearVOA) {n : ℕ}
    (i : Fin n → Fin 2) :
    sphereCorr ω n (fun l => sfState (i l)) = sphereCorr sfVac n fun l => sfState (i l) :=
  FreeFields.sphereCorr_congr (p := fun _ => 1) (k := fun _ _ => 1) (c := sfOmega)
    { sf_freeFields with map_eq_zero := fun a => ω.apply_odd (sfState_mem_parity a) }
    sf_freeFields i

end SymplecticFermions

/-! ## Koszul complexes -/

section Koszul

open KoszulComplex

/-- The dual numbers `ℂ[ε]`. -/
abbrev Dual := DualNumber ℂ

/-- `brstComplex_Q_ne_zero`: the Koszul differential for `ε` is not zero. -/
theorem koszul_ne_zero : (brstComplex (.inr 1 : Dual)).Q ≠ 0 :=
  brstComplex_Q_ne_zero fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)

/-- `sphereCorr_cohomology`, for a differential that is not zero. -/
witness koszul_cohomology := fun n : ℕ => sphereCorr_cohomology_eq (R := Dual) (n := n)
  (x := .inr 1) (ε := TrivSqZeroExt.fstHom ℂ ℂ ℂ) (TrivSqZeroExt.fst_inr ℂ 1)

/-- `exists_sphereCorr_eq_algebraMap_of_conformalVector_mem_imQ`; here the conformal vector is
zero. -/
witness koszul_constant := fun (n : ℕ) (v : Fin n → DualNumber Dual) =>
  exists_sphereCorr_eq_algebraMap_of_conformalVector_mem_imQ (v := v) (brstComplex (.inr 1 : Dual))
    (brstInvariant (ε := TrivSqZeroExt.fstHom ℂ ℂ ℂ) (TrivSqZeroExt.fst_inr ℂ 1))
    (Submodule.zero_mem _)

end Koszul

end

end VOA.SphereCorrelatorsNonVacuity

#print axioms VOA.SphereCorrelatorsNonVacuity.affineVac
#print axioms VOA.SphereCorrelatorsNonVacuity.two_currents
#print axioms VOA.SphereCorrelatorsNonVacuity.current_conformalVector
#print axioms VOA.SphereCorrelatorsNonVacuity.three_currents
#print axioms VOA.SphereCorrelatorsNonVacuity.current_current_conformalVector
#print axioms VOA.SphereCorrelatorsNonVacuity.three_currents_exponents
#print axioms VOA.SphereCorrelatorsNonVacuity.charge_conservation
#print axioms VOA.SphereCorrelatorsNonVacuity.special_conformal
#print axioms VOA.SphereCorrelatorsNonVacuity.conformalVector_currents
#print axioms VOA.SphereCorrelatorsNonVacuity.current_screening
#print axioms VOA.SphereCorrelatorsNonVacuity.exists_ne_zero_sphereCorr_two_eq_zero
#print axioms VOA.SphereCorrelatorsNonVacuity.projection
#print axioms VOA.SphereCorrelatorsNonVacuity.reconstruction_simple
#print axioms VOA.SphereCorrelatorsNonVacuity.reconstruction
#print axioms VOA.SphereCorrelatorsNonVacuity.coset_unique
#print axioms VOA.SphereCorrelatorsNonVacuity.coset_unique_maxQuotient
#print axioms VOA.SphereCorrelatorsNonVacuity.boson_two_ne_zero
#print axioms VOA.SphereCorrelatorsNonVacuity.boson_reconstruction
#print axioms VOA.SphereCorrelatorsNonVacuity.chargedVac
#print axioms VOA.SphereCorrelatorsNonVacuity.chargedVac_L_one
#print axioms VOA.SphereCorrelatorsNonVacuity.charged_dilation
#print axioms VOA.SphereCorrelatorsNonVacuity.charged_conformalVector
#print axioms VOA.SphereCorrelatorsNonVacuity.fermionComplex
#print axioms VOA.SphereCorrelatorsNonVacuity.fermion_unique
#print axioms VOA.SphereCorrelatorsNonVacuity.koszul_ne_zero
#print axioms VOA.SphereCorrelatorsNonVacuity.koszul_cohomology
#print axioms VOA.SphereCorrelatorsNonVacuity.koszul_constant
