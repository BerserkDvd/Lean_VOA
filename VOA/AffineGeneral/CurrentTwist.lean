/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.Singular
import VOA.AffineGeneral.SmoothModule
import VOA.Modules.ContravariantPairing

/-!
# Endomorphisms of affine vertex algebras from endomorphisms of the Lie algebra

Let `θ` be a homomorphism of the Lie algebra `𝔤` that preserves the invariant form.  It gives an
endomorphism of the universal affine vertex algebra `V^k(𝔤)` that takes the current of `x` to the
current of `θx` (`vacuumTwist`), by the universal property of the vacuum module.  It preserves the
vacuum, the weights and the products with the currents, so it can be used as a twist for
contravariant pairings of modules (`vacuumTwist_isTwist`).

If `θ` is an involution, the endomorphism of `V^k(𝔤)` preserves the maximal ideal and gives an
involution of the simple quotient `L_k(𝔤)` (`simpleTwist`, `simpleTwist_isTwist`).

## Main declarations

* `VacuumCurrents.twist`, **`vacuumTwist`**, `vacuumTwist_op`, `vacuumTwist_grading`,
  `vacuumTwist_isTwist`, `vacuumTwist_vacuumTwist`.
* `isIdeal_of_currents`, `vacuumTwist_mem_maxIdeal`.
* **`simpleTwist`**, `simpleTwist_op`, `simpleTwist_isTwist`, `simpleTwist_simpleTwist`.
* `simpleVOA_generatedBy`, `simple_qp` — the currents generate `L_k(𝔤)` and are primary.
-/

namespace VOA.AffineGeneral

open Module (End)
open VOA.AffineLie VacuumCurrents

noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}

/-- **Currents twisted by a homomorphism** `θ` of the Lie algebra that preserves the form: the
current of `x` is replaced by that of `θ x`. -/
def VacuumCurrents.twist {X : Type*} [AddCommGroup X] [Module ℂ X] {k : ℂ} {v : X}
    (A : VacuumCurrents κ k v) (θ : 𝔤 →ₗ⁅ℂ⁆ 𝔤) (hθ : ∀ x y, κ (θ x) (θ y) = κ x y) :
    VacuumCurrents κ k v where
  op n := A.op n ∘ₗ θ.toLinearMap
  vacuum n hn x := A.vacuum n hn (θ x)
  comm m n x y u := by
    have h := A.comm m n (θ x) (θ y) u
    rw [← LieHom.map_lie, hθ] at h
    exact h

variable [FiniteDimensional ℂ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LieData κ ι)
  (θ : 𝔤 →ₗ⁅ℂ⁆ 𝔤) (hθ : ∀ x y, κ (θ x) (θ y) = κ x y)

/-! ## §1  The universal affine vertex algebra -/

section Universal

variable (k : ℂ)

/-- **The endomorphism of `V^k(𝔤)`** given by a homomorphism `θ` of the Lie algebra that preserves
the form. -/
def vacuumTwist : Vacuum D k →ₗ[ℂ] Vacuum D k :=
  vacuumEval D.invariant ((universal D k).twist θ hθ).op ((universal D k).twist θ hθ).comm
    (v := vacuumA D k) fun n x hn => ((universal D k).twist θ hθ).vacuum n hn x

omit [FiniteDimensional ℂ 𝔤] in
theorem vacuumTwist_vacuum : vacuumTwist D θ hθ k (vacuumA D k) = vacuumA D k :=
  vacuumEval_vacuum _ _ _ _

omit [FiniteDimensional ℂ 𝔤] in
theorem vacuumTwist_op (n : ℤ) (x : 𝔤) (a : Vacuum D k) :
    vacuumTwist D θ hθ k ((universal D k).op n x a) =
      (universal D k).op n (θ x) (vacuumTwist D θ hθ k a) :=
  vacuumEval_rho _ _ _ _ n x a

omit [FiniteDimensional ℂ 𝔤] in
theorem vacuumTwist_current (x : 𝔤) :
    vacuumTwist D θ hθ k (currentState D k x) = currentState D k (θ x) :=
  (vacuumTwist_op D θ hθ k (-1) x (vacuumA D k)).trans
    (congrArg _ (vacuumTwist_vacuum D θ hθ k))

variable {k} (hk : k + D.h ≠ 0)

theorem vacuumTwist_grading {d : ℤ} {a : Vacuum D k} (ha : a ∈ (affineVOA D k hk).grading d) :
    vacuumTwist D θ hθ k a ∈ (affineVOA D k hk).grading d := by
  let S : Submodule ℂ (Vacuum D k) :=
    { carrier := {a | ∀ d, piHom (affineVOA D k hk) d (vacuumTwist D θ hθ k a) =
        vacuumTwist D θ hθ k (piHom (affineVOA D k hk) d a)}
      zero_mem' := fun d => by simp only [map_zero]
      add_mem' := fun ha hb d => by simp only [map_add, ha d, hb d]
      smul_mem' := fun c a ha d => by simp only [map_smul, ha d] }
  have hS : S = ⊤ := by
    refine affineVOA_generatedBy D hk S (fun d => ?_) ?_
    · have h0 : vacuumA D k ∈ (affineVOA D k hk).grading 0 := (affineVOA D k hk).vacuum_mem
      change piHom (affineVOA D k hk) d (vacuumTwist D θ hθ k (vacuumA D k)) =
        vacuumTwist D θ hθ k (piHom (affineVOA D k hk) d (vacuumA D k))
      rw [vacuumTwist_vacuum]
      by_cases hd : 0 = d
      · subst hd
        rw [piHom_of_mem _ h0, vacuumTwist_vacuum]
      · rw [piHom_of_mem_ne _ hd h0, map_zero]
    · rintro _ ⟨x, rfl⟩ n a ha d
      have h1 := ModeCommutant.mode_piHom (W := affineVOA D k hk)
        (currentState_mem_grading D k (θ x)) n (d + n) (vacuumTwist D θ hθ k a)
      have h2 := ModeCommutant.mode_piHom (W := affineVOA D k hk)
        (currentState_mem_grading D k x) n (d + n) a
      rw [show 1 + (d + n) - n - 1 = d by ring] at h1 h2
      rw [currentState_smul, currentState_smul] at h1 h2
      rw [currentState_smul, vacuumTwist_op, ← h1, ha (d + n), ← h2, vacuumTwist_op]
  have h1 : a ∈ S := hS ▸ Submodule.mem_top
  have h2 := h1 d
  rw [piHom_of_mem _ ha] at h2
  rw [← h2]
  exact piHom_mem _ _ _

/-- The endomorphism of `V^k(𝔤)` is a twist for contravariant pairings. -/
theorem vacuumTwist_isTwist :
    IsTwist (affineVOA D k hk) (Set.range (currentState D k)) (vacuumTwist D θ hθ k) where
  vacuum := vacuumTwist_vacuum D θ hθ k
  grading ha := vacuumTwist_grading D θ hθ hk ha
  smul := by
    rintro _ ⟨x, rfl⟩ n a
    rw [currentState_smul, vacuumTwist_op, vacuumTwist_current, currentState_smul]

include hk in
/-- A second homomorphism that is an inverse gives the inverse endomorphism. -/
theorem vacuumTwist_vacuumTwist {θ' : 𝔤 →ₗ⁅ℂ⁆ 𝔤} (hθ' : ∀ x y, κ (θ' x) (θ' y) = κ x y)
    (h : ∀ x, θ (θ' x) = x) (a : Vacuum D k) :
    vacuumTwist D θ hθ k (vacuumTwist D θ' hθ' k a) = a := by
  let S : Submodule ℂ (Vacuum D k) :=
    LinearMap.eqLocus (vacuumTwist D θ hθ k ∘ₗ vacuumTwist D θ' hθ' k) LinearMap.id
  have hS : S = ⊤ := by
    refine affineVOA_generatedBy D hk S ?_ ?_
    · change vacuumTwist D θ hθ k (vacuumTwist D θ' hθ' k (vacuumA D k)) = vacuumA D k
      rw [vacuumTwist_vacuum, vacuumTwist_vacuum]
    · rintro _ ⟨x, rfl⟩ n a ha
      have ha' : vacuumTwist D θ hθ k (vacuumTwist D θ' hθ' k a) = a := ha
      change vacuumTwist D θ hθ k (vacuumTwist D θ' hθ' k
        ((affineVOA D k hk).smul (currentState D k x) n a)) = _
      rw [currentState_smul, vacuumTwist_op, vacuumTwist_op, ha', h]
      rfl
  have h1 : a ∈ S := hS ▸ Submodule.mem_top
  exact h1

end Universal

/-! ## §2  The simple quotient -/

section Simple

variable {k : ℂ} (hk : k + D.h ≠ 0) (h2 : ∀ x, θ (θ x) = x)

/-- A subspace that is stable under the currents is an ideal of `V^k(𝔤)`. -/
theorem isIdeal_of_currents {S : Submodule ℂ (Vacuum D k)}
    (hS : ∀ (n : ℤ) (x : 𝔤), ∀ a ∈ S, (universal D k).op n x a ∈ S) :
    (affineVOA D k hk).IsIdeal S := fun u _ n hv =>
  ((affineVOA_generatedBy D hk).submodule (adjointWeakModule (affineVOA D k hk)) S (by
    rintro _ ⟨x, rfl⟩ n a ha
    have h1 := hS n x a ha
    rw [← currentState_smul D hk] at h1
    exact h1)).act_mem u n hv

include h2 in
/-- The involution preserves the maximal ideal. -/
theorem vacuumTwist_mem_maxIdeal {a : Vacuum D k} (ha : a ∈ maxIdeal D k hk) :
    vacuumTwist D θ hθ k a ∈ maxIdeal D k hk := by
  have h1 : (maxIdeal D k hk).comap (vacuumTwist D θ hθ k) ≤ maxIdeal D k hk := by
    refine QuotVOA.le_maxGradedIdeal' (isIdeal_of_currents D hk fun n x a ha => ?_) fun h => ?_
    · rw [Submodule.mem_comap, vacuumTwist_op, ← currentState_smul D hk]
      exact QuotVOA.maxGradedIdeal_isIdeal _ _ _ n ha
    · rw [Submodule.mem_comap] at h
      have h3 : vacuumTwist D θ hθ k (affineVOA D k hk).vacuum = (affineVOA D k hk).vacuum :=
        vacuumTwist_vacuum D θ hθ k
      rw [h3] at h
      exact QuotVOA.vacuum_not_mem_maxGradedIdeal _ (vacuumA_ne_zero D k) h
  exact h1 (by rwa [Submodule.mem_comap, vacuumTwist_vacuumTwist D θ hθ hk hθ h2])

/-- **The involution of `L_k(𝔤)`** given by an involution `θ` of the Lie algebra that preserves the
form. -/
def simpleTwist : (Vacuum D k ⧸ maxIdeal D k hk) →ₗ[ℂ] (Vacuum D k ⧸ maxIdeal D k hk) :=
  (maxIdeal D k hk).mapQ (maxIdeal D k hk) (vacuumTwist D θ hθ k)
    fun _ ha => vacuumTwist_mem_maxIdeal D θ hθ hk h2 ha

theorem simpleTwist_projection (a : Vacuum D k) :
    simpleTwist D θ hθ hk h2 (simpleProjection D k hk a) =
      simpleProjection D k hk (vacuumTwist D θ hθ k a) := rfl

theorem simpleTwist_op (n : ℤ) (x : 𝔤) (a : Vacuum D k ⧸ maxIdeal D k hk) :
    simpleTwist D θ hθ hk h2 ((simple D k hk).op n x a) =
      (simple D k hk).op n (θ x) (simpleTwist D θ hθ hk h2 a) := by
  obtain ⟨a, rfl⟩ := (maxIdeal D k hk).mkQ_surjective a
  change simpleTwist D θ hθ hk h2 (modes _ _ n x (simpleProjection D k hk a)) =
    modes _ _ n (θ x) (simpleTwist D θ hθ hk h2 (simpleProjection D k hk a))
  rw [simple_modes, simpleTwist_projection, simpleTwist_projection, simple_modes, vacuumTwist_op]

theorem simpleTwist_vacuum :
    simpleTwist D θ hθ hk h2 (simpleVOA D k hk).vacuum = (simpleVOA D k hk).vacuum :=
  congrArg (simpleProjection D k hk) (vacuumTwist_vacuum D θ hθ k)

theorem simpleTwist_current (x : 𝔤) : simpleTwist D θ hθ hk h2 (simpleCurrentState D k hk x) =
    simpleCurrentState D k hk (θ x) :=
  congrArg (simpleProjection D k hk) (vacuumTwist_current D θ hθ k x)

theorem simpleTwist_simpleTwist (a : Vacuum D k ⧸ maxIdeal D k hk) :
    simpleTwist D θ hθ hk h2 (simpleTwist D θ hθ hk h2 a) = a := by
  obtain ⟨a, rfl⟩ := (maxIdeal D k hk).mkQ_surjective a
  exact congrArg (simpleProjection D k hk) (vacuumTwist_vacuumTwist D θ hθ hk hθ h2 a)

/-- The simple affine vertex algebra is generated by the currents. -/
theorem simpleVOA_generatedBy :
    (simpleVOA D k hk).GeneratedBy (Set.range (simpleCurrentState D k hk)) := by
  intro S h1 hS
  have h3 : S.comap (simpleProjection D k hk) = ⊤ := by
    refine affineVOA_generatedBy D hk _ h1 ?_
    rintro _ ⟨x, rfl⟩ n a ha
    have h4 := hS _ ⟨x, rfl⟩ n _ ha
    have h5 := simple_modes D k hk n x a
    rw [← universal_modes D k hk] at h5
    exact (congrArg (· ∈ S) h5).mp h4
  rw [eq_top_iff]
  intro a _
  obtain ⟨a, rfl⟩ := (maxIdeal D k hk).mkQ_surjective a
  exact (h3 ▸ Submodule.mem_top : a ∈ S.comap (simpleProjection D k hk))

theorem simpleCurrentState_mem_grading (x : 𝔤) :
    simpleCurrentState D k hk x ∈ (simpleVOA D k hk).grading 1 := by
  rw [simple_grading_one_eq_range]
  exact LinearMap.mem_range_self _ x

theorem simpleTwist_grading {d : ℤ} {a : Vacuum D k ⧸ maxIdeal D k hk}
    (ha : a ∈ (simpleVOA D k hk).grading d) :
    simpleTwist D θ hθ hk h2 a ∈ (simpleVOA D k hk).grading d := by
  obtain ⟨a, ha, rfl⟩ := ha
  exact ⟨_, vacuumTwist_grading D θ hθ hk ha, rfl⟩

/-- The involution of `L_k(𝔤)` is a twist for contravariant pairings. -/
theorem simpleTwist_isTwist : IsTwist (simpleVOA D k hk) (Set.range (simpleCurrentState D k hk))
    (simpleTwist D θ hθ hk h2) where
  vacuum := simpleTwist_vacuum D θ hθ hk h2
  grading ha := simpleTwist_grading D θ hθ hk h2 ha
  smul := by
    rintro _ ⟨x, rfl⟩ n a
    rw [simpleTwist_current]
    exact simpleTwist_op D θ hθ hk h2 n x a

/-- The states of weight one of `L_k(𝔤)` are primary. -/
theorem simple_qp (v : Vacuum D k ⧸ maxIdeal D k hk) (hv : v ∈ (simpleVOA D k hk).grading 1) :
    (simpleVOA D k hk).L 1 v = 0 := by
  obtain ⟨v, hv, rfl⟩ := hv
  have h3 : (simpleVOA D k hk).L 1 (simpleProjection D k hk v) =
      simpleProjection D k hk ((affineVOA D k hk).L 1 v) :=
    SimpleQuot.maxQuotientVOA_mkQ_smul (affineVOA D k hk) _ _ _
  exact h3.trans ((congrArg _ (affine_qp D k hk v hv)).trans (map_zero _))

end Simple

end

end VOA.AffineGeneral
