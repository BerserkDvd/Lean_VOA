/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Algebra.DualNumber
import VOA.SphereCorrelators.BRST

/-!
# Supercommutative algebras as vertex superalgebras

A finite-dimensional supercommutative algebra `A` is a conformal vertex superalgebra with constant
fields, `Y(a, z) b = a b`: all states have weight zero, and the conformal vector and the central
charge vanish.  An even character of `A` is a vacuum functional, and the correlation functions are
products of its values.

An odd derivation `Q` of degree one with `Q² = 0` is a BRST differential.  The simplest case is the
Koszul complex of an element `x` of a finite-dimensional commutative algebra `R`: the algebra is
`R ⊕ R θ` with an odd generator `θ`, and `Q θ = x`.  A character of `R` that vanishes at `x` is
invariant under `Q` and gives correlation functions on the cohomology.  In these examples `Q` is not
zero as soon as `x` is not.

## Main declarations

* `SupercommutativeAlgebra.nearVOA` — **the vertex superalgebra of a supercommutative algebra.**
* `SupercommutativeAlgebra.vacuumFunctional`, `SupercommutativeAlgebra.sphereCorr_eq` — the vacuum
  functional of a character, and the correlation functions.
* `SupercommutativeAlgebra.brstComplex` — the BRST complex of an odd derivation.
* `KoszulComplex.brstComplex` — **the Koszul complex of an element as a BRST complex.**
* `KoszulComplex.sphereCorr_cohomology_eq` — the correlation functions on its cohomology.
-/

open Module (End)

namespace VOA

/-- **A supercommutative algebra**: an algebra with a parity grading such that
`a b = (-1)^(|a| |b|) b a`. -/
structure SupercommutativeAlgebra (A : Type*) [Ring A] [Algebra ℂ A] extends ParityGrading A where
  one_mem : (1 : A) ∈ parity 0
  mul_mem : ∀ {p q : ZMod 2} {a b : A}, a ∈ parity p → b ∈ parity q → a * b ∈ parity (p + q)
  mul_comm : ∀ {p q : ZMod 2} {a b : A}, a ∈ parity p → b ∈ parity q → a * b = koszul p q • (b * a)

namespace SupercommutativeAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A decomposition into two submodules is a grading with at most two nonzero components. -/
theorem isInternal_of_isCompl {M ι : Type*} [AddCommGroup M] [Module ℂ M] [DecidableEq ι]
    {P Q : Submodule ℂ M} (h : IsCompl P Q) {i j : ι} (hij : i ≠ j) :
    DirectSum.IsInternal fun k => if k = i then P else if k = j then Q else ⊥ := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun k => ?_) ?_
  · by_cases hi : k = i
    · rw [ite_eq_left hi]
      refine h.disjoint.mono_right (iSup₂_le fun l hl => ?_)
      rw [ite_eq_right (hi ▸ hl)]
      split_ifs
      exacts [le_rfl, bot_le]
    · rw [ite_eq_right hi]
      split_ifs with hj
      · refine h.disjoint.symm.mono_right (iSup₂_le fun l hl => ?_)
        split_ifs with hl' hl''
        exacts [le_rfl, absurd (hl''.trans hj.symm) hl, bot_le]
      · exact disjoint_bot_left
  · refine eq_top_iff.mpr (h.sup_eq_top.symm.le.trans (sup_le ?_ ?_))
    · exact le_iSup_of_le i (by rw [ite_eq_left rfl])
    · exact le_iSup_of_le j (by rw [ite_eq_right hij.symm, ite_eq_left rfl])

/-- The grading concentrated in weight zero. -/
noncomputable def weightZero (A : Type*) [AddCommGroup A] [Module ℂ A] (h : ℂ) : Submodule ℂ A :=
  if h = 0 then ⊤ else ⊥

theorem eq_zero_or_eq_zero_of_mem_weightZero {h : ℂ} {a : A} (ha : a ∈ weightZero A h) :
    h = 0 ∨ a = 0 := by
  by_cases hh : h = 0
  · exact .inl hh
  · exact .inr (by simpa [weightZero, hh] using ha)

theorem isInternal_weightZero (A : Type*) [AddCommGroup A] [Module ℂ A] :
    DirectSum.IsInternal (weightZero A) := by
  change DirectSum.IsInternal fun h : ℂ => if h = 0 then (⊤ : Submodule ℂ A) else ⊥
  simpa using isInternal_of_isCompl (ι := ℂ) (isCompl_top_bot (α := Submodule ℂ A)) zero_ne_one

/-- The constant field of left multiplication. -/
noncomputable def constantField : A →ₗ[ℂ] FormalDist (End ℂ A) :=
  (LinearMap.single ℂ (fun _ : ℤ => End ℂ A) 0).comp (LinearMap.mul ℂ A)

theorem constantField_apply (a : A) (j : ℤ) :
    constantField a j = if j = 0 then LinearMap.mulLeft ℂ a else 0 :=
  Pi.single_apply _ _ _

theorem mode_constantField (a : A) (n : ℤ) (b : A) :
    mode (constantField a) n b = if n = -1 then a * b else 0 := by
  rw [mode_apply, constantField_apply]
  rcases eq_or_ne n (-1) with rfl | hn
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right hn, LinearMap.zero_apply]

variable [FiniteDimensional ℂ A]

/-- **A finite-dimensional supercommutative algebra as a conformal vertex superalgebra** with
constant fields `Y(a, z) b = a b`, conformal vector `0` and central charge `0`. -/
noncomputable def nearVOA (S : SupercommutativeAlgebra A) : SuperNearVOA A where
  grading := weightZero A
  isInternal := isInternal_weightZero A
  finrank _ := inferInstance
  parity := S.parity
  parity_isInternal := S.isInternal
  Y := constantField
  vacuum := 1
  vacuum_mem := by simp [weightZero]
  vacuum_parity := S.one_mem
  grading_mode {h k} a ha b hb n := by
    rw [mode_constantField]
    split_ifs with hn
    · rcases eq_zero_or_eq_zero_of_mem_weightZero ha with rfl | rfl
      · rcases eq_zero_or_eq_zero_of_mem_weightZero hb with rfl | rfl
        · simp [weightZero, hn]
        · simp
      · simp
    · exact zero_mem _
  parity_mode a ha b hb n := by
    rw [mode_constantField]
    split_ifs
    exacts [S.mul_mem ha hb, zero_mem _]
  vacuum_Y := by
    funext j
    rw [constantField_apply, FormalDist.one_apply]
    simp [Module.End.one_eq_id]
  creation a :=
    ⟨by rw [mode_constantField, ite_eq_left rfl, mul_one], fun n hn => by
      rw [mode_constantField, ite_eq_right (by omega)]⟩
  locality a ha b hb := by
    refine ⟨0, ?_⟩
    funext i j
    refine LinearMap.ext fun x => ?_
    change (constantField a i * constantField b j -
      koszul _ _ • (constantField b j * constantField a i)) x = 0
    rw [constantField_apply, constantField_apply]
    split_ifs
    · simp [← mul_assoc, S.mul_comm ha hb]
    all_goals simp
  regularity a b := ⟨0, fun n hn => by rw [mode_constantField, ite_eq_right (by omega)]⟩
  conformalVector := 0
  conformal_mem := zero_mem _
  conformal_parity := zero_mem _
  centralCharge := 0
  virasoro m n := by
    simp only [map_zero, mode_zero, smul_zero, mul_zero, zero_smul, ite_self, add_zero,
      LieRing.of_associative_ring_bracket, sub_zero]
  L0_grading {h} a ha := by
    rw [mode_constantField, zero_mul, ite_self]
    rcases eq_zero_or_eq_zero_of_mem_weightZero ha with rfl | rfl <;> simp
  translation a := by
    rw [mode_constantField, zero_mul, ite_self, map_zero]
    funext j
    rw [deriv_apply, constantField_apply]
    split_ifs with hj
    · rw [hj, zero_smul]
      rfl
    · rw [smul_zero]
      rfl

open SphereCorrelators

variable (S : SupercommutativeAlgebra A)

theorem nearVOA_smul (a : A) (n : ℤ) (b : A) :
    S.nearVOA.smul a n b = if n = -1 then a * b else 0 := mode_constantField a n b

/-- An even character is a vacuum functional. -/
noncomputable def vacuumFunctional (ε : A →ₐ[ℂ] ℂ) (hε : ∀ a ∈ S.parity 1, ε a = 0) :
    MobiusVacuumFunctional S.nearVOA where
  toLinearMap := ε.toLinearMap
  map_vacuum := map_one ε
  map_odd := hε
  map_smul_neg a ha n _ b := by
    rw [nearVOA_smul]
    split_ifs
    · exact (map_mul ε a b).trans (by rw [show ε a = 0 from ha, zero_mul])
    · exact map_zero _
  map_L1 a := by
    change ε (S.nearVOA.smul 0 2 a) = 0
    rw [nearVOA_smul, ite_eq_right (by decide), map_zero]

/-- **The correlation functions of constant fields are constant**: they are products of vacuum
expectation values. -/
theorem sphereCorr_eq (ω : VacuumFunctional S.nearVOA) {n : ℕ} (v : Fin n → A) :
    sphereCorr ω n v = algebraMap ℂ (MvRat n) (∏ i, ω (v i)) := by
  induction n with
  | zero => rw [sphereCorr_zero, Fin.prod_univ_zero, map_one]
  | succ n ih =>
    rw [sphereCorr_succ, Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ =>
      finsum_eq_zero_of_forall_eq_zero fun m => by
        rw [map_modeAt_eq_zero _ p (by rw [nearVOA_smul, ite_eq_right (by omega)]), map_zero,
          mul_zero], add_zero, ih, AlgHom.commutes, Fin.prod_univ_succ, map_mul, Algebra.smul_def]

/-- An odd derivation `Q` of degree one with `Q² = 0` is a BRST differential. -/
noncomputable def brstComplex (ghost : ℤ → Submodule ℂ A) (hghost : DirectSum.IsInternal ghost)
    (Q : End ℂ A) (hodd : ∀ p, ∀ a ∈ S.parity p, Q a ∈ S.parity (p + 1))
    (hQ : ∀ g, ∀ a ∈ ghost g, Q a ∈ ghost (g + 1)) (hsq : Q * Q = 0)
    (hder : ∀ a b, Q (a * b) = Q a * b + S.parityInvol a * Q b) :
    BRST.BRSTComplex S.nearVOA.toSuperVertexAlgebra where
  ghost := ghost
  ghost_isInternal := hghost
  Q := Q
  Q_wt h a ha := by
    rcases eq_zero_or_eq_zero_of_mem_weightZero ha with rfl | rfl
    · simp [nearVOA, weightZero]
    · rw [map_zero]
      exact zero_mem _
  Q_odd := hodd
  Q_ghost := hQ
  Q_sq := hsq
  Q_deriv a b n := by
    change Q (mode (constantField a) n b) = mode (constantField (Q a)) n b +
      mode (constantField (S.parityInvol a)) n (Q b)
    simp only [mode_constantField]
    split_ifs
    exacts [hder a b, by rw [map_zero, add_zero]]

end SupercommutativeAlgebra

/-! ## Koszul complexes -/

namespace KoszulComplex

open TrivSqZeroExt SphereCorrelators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The even part `R` of `R ⊕ R θ`. -/
def evenPart (R : Type*) [CommRing R] [Algebra ℂ R] : Submodule ℂ (DualNumber R) :=
  LinearMap.ker ((sndHom R R).restrictScalars ℂ)

/-- The odd part `R θ` of `R ⊕ R θ`. -/
def oddPart (R : Type*) [CommRing R] [Algebra ℂ R] : Submodule ℂ (DualNumber R) :=
  LinearMap.ker (fstHom ℂ R R).toLinearMap

theorem mem_evenPart {a : DualNumber R} : a ∈ evenPart R ↔ a.snd = 0 := Iff.rfl

theorem mem_oddPart {a : DualNumber R} : a ∈ oddPart R ↔ a.fst = 0 := Iff.rfl

theorem isCompl_evenPart_oddPart : IsCompl (evenPart R) (oddPart R) := by
  refine ⟨Submodule.disjoint_def.mpr fun a h₀ h₁ => TrivSqZeroExt.ext h₁ h₀,
    codisjoint_iff.mpr (eq_top_iff.mpr fun a _ => ?_)⟩
  rw [← inl_fst_add_inr_snd_eq a]
  exact Submodule.add_mem_sup (mem_evenPart.mpr (snd_inl _ _)) (mem_oddPart.mpr (fst_inr _ _))

/-- The supercommutative algebra `R ⊕ R θ` with an odd generator `θ`. -/
noncomputable def algebra (R : Type*) [CommRing R] [Algebra ℂ R] :
    SupercommutativeAlgebra (DualNumber R) where
  parity p := if p = 0 then evenPart R else if p = 1 then oddPart R else ⊥
  isInternal := SupercommutativeAlgebra.isInternal_of_isCompl isCompl_evenPart_oddPart zero_ne_one
  one_mem := by simp [mem_evenPart]
  mul_mem {p q} a b ha hb := by
    rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl <;>
      simp_all [mem_evenPart, mem_oddPart, CharTwo.add_self_eq_zero]
  mul_comm {p q} a b ha hb := by
    rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl
    · rw [koszul_zero_left, one_smul, mul_comm]
    · rw [koszul_zero_left, one_smul, mul_comm]
    · rw [koszul_zero_right, one_smul, mul_comm]
    · have h : a * b = 0 := by
        simp_all [mem_oddPart, TrivSqZeroExt.ext_iff]
      rw [h, _root_.mul_comm, h, smul_zero]

theorem parityInvol_eq (a : DualNumber R) :
    (algebra R).parityInvol a = inl a.fst - inr a.snd := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq a]
  rw [map_add, (algebra R).parityInvol_even (snd_inl R a.fst),
    (algebra R).parityInvol_odd (u := inr a.snd) (fst_inr R a.snd), ← sub_eq_add_neg]

/-- The Koszul differential `Q (a + b θ) = x b`. -/
def differential (x : R) : End ℂ (DualNumber R) where
  toFun a := inl (x * a.snd)
  map_add' a b := by rw [snd_add, mul_add, inl_add]
  map_smul' c a := by rw [snd_smul, mul_smul_comm, inl_smul, RingHom.id_apply]

theorem differential_apply (x : R) (a : DualNumber R) : differential x a = inl (x * a.snd) := rfl

theorem differential_eq_zero_iff {x : R} : differential x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [differential_apply] using congrArg fst (LinearMap.congr_fun h (inr 1))
  · ext a <;> simp [h, differential_apply]

variable [FiniteDimensional ℂ R]

instance : FiniteDimensional ℂ (DualNumber R) := inferInstanceAs (FiniteDimensional ℂ (R × R))

/-- **The Koszul complex of `x ∈ R` as a BRST complex** with constant fields. The generator `θ` has
ghost number `-1`. -/
noncomputable def brstComplex (x : R) : BRST.BRSTComplex (algebra R).nearVOA.toSuperVertexAlgebra :=
  (algebra R).brstComplex (fun g => if g = 0 then evenPart R else if g = -1 then oddPart R else ⊥)
    (SupercommutativeAlgebra.isInternal_of_isCompl isCompl_evenPart_oddPart (by decide))
    (differential x)
    (fun p a ha => by
      rcases zmod2_cases p with rfl | rfl
      · have h : a.snd = 0 := ha
        rw [differential_apply, h, mul_zero, inl_zero]
        exact zero_mem _
      · exact snd_inl R (x * a.snd))
    (fun g a ha => by
      rcases eq_or_ne g (-1) with rfl | hg
      · exact snd_inl R (x * a.snd)
      · have h : a.snd = 0 := by
          split_ifs at ha
          · exact ha
          · rw [(Submodule.mem_bot ℂ).mp ha, snd_zero]
        rw [differential_apply, h, mul_zero, inl_zero]
        exact zero_mem _)
    (LinearMap.ext fun a => by simp [differential_apply])
    (fun a b => by
      rw [parityInvol_eq]
      ext
      · simp [differential_apply]; ring
      · simp [differential_apply]; ring)

/-- The vacuum functional given by a character of `R`. -/
noncomputable def vacuumFunctional (ε : R →ₐ[ℂ] ℂ) : MobiusVacuumFunctional (algebra R).nearVOA :=
  (algebra R).vacuumFunctional (ε.comp (fstHom ℂ R R)) fun a ha => by
    have h : a.fst = 0 := ha
    simp [h]

theorem brstComplex_Q_ne_zero {x : R} (hx : x ≠ 0) : (brstComplex x).Q ≠ 0 :=
  fun h => hx (differential_eq_zero_iff.mp h)

/-- A character that vanishes at `x` is invariant under the differential. -/
theorem brstInvariant {x : R} {ε : R →ₐ[ℂ] ℂ} (hx : ε x = 0) :
    BRSTInvariant (brstComplex x) (vacuumFunctional ε).toVacuumFunctional := fun a => by
  change ε (x * a.snd) = 0
  rw [map_mul, hx, zero_mul]

theorem Q_conformalVector (x : R) :
    (brstComplex x).Q (algebra R).nearVOA.conformalVector = 0 := map_zero _

/-- The correlation functions of the cohomology classes of a Koszul complex. -/
theorem sphereCorr_cohomology_eq {x : R} {ε : R →ₐ[ℂ] ℂ} (hx : ε x = 0) {n : ℕ}
    (v : Fin n → (brstComplex x).kerQ) :
    sphereCorr ((vacuumFunctional ε).toVacuumFunctional.toCohomology (brstComplex x)
      (Q_conformalVector x) (brstInvariant hx)) n (fun i => (brstComplex x).prj (v i)) =
      algebraMap ℂ (MvRat n) (∏ i, ε (v i : DualNumber R).fst) :=
  (sphereCorr_cohomology _ _ (Q_conformalVector x) (brstInvariant hx) v).trans
    ((algebra R).sphereCorr_eq _ _)

end KoszulComplex

end VOA
