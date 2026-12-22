/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.BRSTRestriction
import VOA.SphereCorrelators.ConformalWard
import VOA.SphereCorrelators.Functoriality

/-!
# Correlation functions of BRST cohomology classes

Let `Q` be the differential of a BRST complex on a vertex superalgebra and let `ω` be a vacuum
functional that vanishes on `Q`-exact states.  The Ward identity of the odd derivation `Q` is

  `∑_i (-1)^(|v₀| + ⋯ + |v_{i-1}|) ⟨v₀(z₀) ⋯ (Q v_i)(z_i) ⋯⟩ = 0`.

Correlation functions of `Q`-closed states depend only on the cohomology classes of the states, and
they are the correlation functions of these classes in the cohomology vertex superalgebra, for the
vacuum functional induced by `ω`.  If the conformal vector is `Q`-exact, they do not depend on the
positions of the insertions.

## Main declarations

* `BRSTInvariant` — the condition that `ω` vanishes on `Q`-exact states; it is automatic if the
  states of weight zero are the multiples of the vacuum (`BRSTInvariant.of_weightZero`).
* `sphereCorr_brst`, `sphereCorr_brst_homog` — **the Ward identity of `Q`.**
* `sphereCorr_brst_congr`, `sphereCorr_brst_exact` — independence of the representatives, and
  vanishing if one insertion is exact and the others are closed.
* `exists_sphereCorr_eq_algebraMap_of_conformalVector_mem_imQ` — **if the conformal vector is
  exact, the correlation functions of closed states are constant.**
* `VacuumFunctional.toCohomology`, `MobiusVacuumFunctional.toCohomology` — the induced functional on
  the cohomology.
* `sphereCorr_cohomology` — **the correlation functions of cohomology classes are the correlation
  functions of their representatives.**
* `sphereCorr_cohomology_ghost` — conservation of the ghost number.
* `VacuumFunctional.toRelative`, `sphereCorr_relative` — the same for relative cohomology, that is
  for the cohomology of a vertex subalgebra that `Q` preserves.
-/

namespace VOA.SphereCorrelators

universe u

variable {𝒲 : Type u} [AddCommGroup 𝒲] [Module ℂ 𝒲] {W : SuperNearVOA 𝒲} {n : ℕ}

/-! ## Invariant functionals -/

/-- A vacuum functional is **BRST-invariant** if it vanishes on `Q`-exact states. -/
def BRSTInvariant (C : BRST.BRSTComplex W.toSuperVertexAlgebra) (ω : VacuumFunctional W) : Prop :=
  ∀ x : 𝒲, ω (C.Q x) = 0

/-- A vacuum functional that vanishes on the states of nonzero weight is BRST-invariant if the
states of weight zero are the multiples of the vacuum. -/
theorem BRSTInvariant.of_weightZero (C : BRST.BRSTComplex W.toSuperVertexAlgebra)
    (ω : VacuumFunctional W) (hne : ∀ h ≠ 0, ∀ x ∈ W.grading h, ω x = 0)
    (h0 : ∀ x ∈ W.grading 0, ∃ c : ℂ, x = c • W.vacuum) : BRSTInvariant C ω :=
  ω.map_of_weight_preserving hne h0 C.Q_wt C.Q_vacuum

/-- The canonical vacuum functional of a super vertex operator algebra is invariant under every BRST
differential. -/
theorem BRSTInvariant.ofSuperVOA (W : SuperVertexOperatorAlgebra 𝒲) (hne : W.vacuum ≠ 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → W.grading h ≠ ⊥ → 0 < h.re)
    (C : BRST.BRSTComplex W.toSuperVertexAlgebra) :
    BRSTInvariant C (VacuumFunctional.ofSuperVOA W hne hpos) :=
  VacuumFunctional.ofSuperVOA_of_weight_preserving W hne hpos C.Q_wt C.Q_vacuum

/-! ## The Ward identity -/

/-- The fermion parity `(-1)^F` is the sign operator of parity one. -/
theorem sgn_eq_koszulOp_one (W : SuperNearVOA 𝒲) (x : 𝒲) :
    BRST.sgn W.toSuperVertexAlgebra x = koszulOp W 1 x := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := W.toParityGrading.exists_parity_decomp x
  rw [map_add, map_add, BRST.sgn_even h₀, BRST.sgn_odd h₁, W.toParityGrading.koszulOp_homog 1 h₀,
    W.toParityGrading.koszulOp_homog 1 h₁, koszul_zero_right, koszul_one_one, one_smul,
    neg_one_smul]

/-- **The BRST Ward identity**, for arbitrary insertions; the differential acts on the `i`-th
insertion and the fermion parity `(-1)^F` on the preceding ones. -/
theorem sphereCorr_brst (C : BRST.BRSTComplex W.toSuperVertexAlgebra) {ω : VacuumFunctional W}
    (hQ : BRSTInvariant C ω) (v : Fin n → 𝒲) :
    ∑ i : Fin n, sphereCorr ω n (W.toParityGrading.actAt 1 C.Q i v) = 0 :=
  sphereCorr_derivation ω (fun u k x => by
    rw [← sgn_eq_koszulOp_one]
    exact C.Q_deriv u x k) hQ v

/-- **The BRST Ward identity** for homogeneous insertions. -/
theorem sphereCorr_brst_homog (C : BRST.BRSTComplex W.toSuperVertexAlgebra)
    {ω : VacuumFunctional W} (hQ : BRSTInvariant C ω) {q : Fin n → ZMod 2} {v : Fin n → 𝒲}
    (hv : ∀ i, v i ∈ W.parity (q i)) :
    ∑ i : Fin n, (∏ j ∈ Finset.Iio i, koszul 1 (q j)) •
      sphereCorr ω n (Function.update v i (C.Q (v i))) = 0 := by
  rw [← sphereCorr_brst C hQ v]
  exact Finset.sum_congr rfl fun i _ =>
    (W.toParityGrading.map_actAt_homog (sphereCorr ω n) 1 C.Q i hv).symm

/-- **Correlation functions of closed states depend only on the cohomology classes.** -/
theorem sphereCorr_brst_congr (C : BRST.BRSTComplex W.toSuperVertexAlgebra)
    {ω : VacuumFunctional W} (hQ : BRSTInvariant C ω) {u v : Fin n → 𝒲}
    (hu : ∀ i, C.Q (u i) = 0) (hv : ∀ i, C.Q (v i) = 0) (h : ∀ i, u i - v i ∈ C.imQ) :
    sphereCorr ω n u = sphereCorr ω n v := by
  refine sphereCorr_eq_of_rel ω ω (r := fun x y => C.Q x = 0 ∧ C.Q y = 0 ∧ x - y ∈ C.imQ)
    ⟨C.Q_vacuum, C.Q_vacuum, by rw [sub_self]; exact C.imQ.zero_mem⟩ ?_ ?_
    fun i => ⟨hu i, hv i, h i⟩
  · rintro u u' x x' ⟨hu, hu', hd⟩ ⟨hx, hx', hd'⟩ k
    refine ⟨C.Q_mode_eq_zero hu k hx, C.Q_mode_eq_zero hu' k hx', ?_⟩
    have hsub : W.smul u k x - W.smul u' k x' = W.smul (u - u') k x + W.smul u' k (x - x') := by
      rw [sub_eq_add_neg u u', W.smul_add_left, ← neg_one_smul ℂ u', W.smul_smul_left,
        sub_eq_add_neg x x', W.smul_add_right, ← neg_one_smul ℂ x', W.smul_smul_right]
      module
    rw [hsub]
    exact C.imQ.add_mem (C.mode_mem_imQ_left hd k x hx) (C.mode_mem_imQ_right hu' k hd')
  · rintro x x' ⟨-, -, hd⟩
    obtain ⟨a, ha⟩ := C.mem_imQ.mp hd
    rw [← sub_eq_zero, ← map_sub, ← ha]
    exact hQ a

/-- A correlation function vanishes if one insertion is exact and the others are closed. -/
theorem sphereCorr_brst_exact (C : BRST.BRSTComplex W.toSuperVertexAlgebra)
    {ω : VacuumFunctional W} (hQ : BRSTInvariant C ω) {v : Fin n → 𝒲} (i : Fin n)
    (hi : v i ∈ C.imQ) (hv : ∀ j ≠ i, C.Q (v j) = 0) : sphereCorr ω n v = 0 := by
  have hv' (j) : C.Q (v j) = 0 := by
    rcases eq_or_ne j i with rfl | hj
    · exact C.imQ_le_kerQ hi
    · exact hv j hj
  refine (sphereCorr_brst_congr C hQ (v := Function.update v i 0) hv' (fun j => ?_)
    fun j => ?_).trans (MultilinearMap.map_update_zero _ v i)
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, map_zero]
    · rw [Function.update_of_ne hj, hv' j]
  · rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self, sub_zero]
    · rw [Function.update_of_ne hj, sub_self]
      exact C.imQ.zero_mem

/-- **If the conformal vector is exact, the correlation functions of closed states do not depend on
the positions of the insertions.** -/
theorem exists_sphereCorr_eq_algebraMap_of_conformalVector_mem_imQ
    (C : BRST.BRSTComplex W.toSuperVertexAlgebra) {ω : VacuumFunctional W}
    (hQ : BRSTInvariant C ω) (hconf : W.conformalVector ∈ C.imQ) {v : Fin n → 𝒲}
    (hv : ∀ i, C.Q (v i) = 0) : ∃ c : ℂ, sphereCorr ω n v = algebraMap ℂ (MvRat n) c := by
  refine exists_eq_algebraMap_of_pderivRat fun i => ?_
  rw [← sphereCorr_L_neg_one ω v i]
  refine sphereCorr_brst_exact C hQ i ?_ fun j hj => ?_
  · rw [Function.update_self]
    exact C.mode_mem_imQ_left hconf 0 (v i) (hv i)
  · rw [Function.update_of_ne hj, hv j]

/-! ## Cohomology -/

/-- The vacuum functional induced on the cohomology by a BRST-invariant one. -/
noncomputable def VacuumFunctional.toCohomology (ω : VacuumFunctional W)
    (C : BRST.BRSTComplex W.toSuperVertexAlgebra) (hconf : C.Q W.conformalVector = 0)
    (hQ : BRSTInvariant C ω) : VacuumFunctional (BRST.BRSTComplex.cohomologyNearVOA C hconf) where
  toLinearMap := C.imQ'.liftQ (ω.toLinearMap ∘ₗ C.kerQ.subtype) fun x hx => by
    obtain ⟨a, ha⟩ := C.mem_imQ.mp hx
    exact (congrArg ω ha).symm.trans (hQ a)
  map_vacuum := ω.map_vacuum
  map_odd u hu := by
    obtain ⟨a, ha, rfl⟩ := C.mem_parityH.mp hu
    exact ω.apply_odd ha
  map_smul_neg u hu k hk x := by
    obtain ⟨a, rfl⟩ := C.prj_surjective u
    obtain ⟨x, rfl⟩ := C.prj_surjective x
    have hsmul : (BRST.BRSTComplex.cohomologyNearVOA C hconf).smul (C.prj a) k (C.prj x) =
        C.prj (C.modeK a k x) := C.mode_Ycohom a k x
    rw [hsmul]
    change ω ((C.modeK a k x : C.kerQ) : 𝒲) = 0
    rw [C.modeK_coe]
    exact ω.apply_smul_neg hu hk (x : 𝒲)

@[simp] theorem VacuumFunctional.toCohomology_apply (ω : VacuumFunctional W)
    (C : BRST.BRSTComplex W.toSuperVertexAlgebra) (hconf : C.Q W.conformalVector = 0)
    (hQ : BRSTInvariant C ω) (x : C.kerQ) :
    ω.toCohomology C hconf hQ (C.prj x) = ω (x : 𝒲) := rfl

/-- The Möbius-invariant vacuum functional induced on the cohomology by a BRST-invariant one. -/
noncomputable def MobiusVacuumFunctional.toCohomology (ω : MobiusVacuumFunctional W)
    (C : BRST.BRSTComplex W.toSuperVertexAlgebra) (hconf : C.Q W.conformalVector = 0)
    (hQ : BRSTInvariant C ω.toVacuumFunctional) :
    MobiusVacuumFunctional (BRST.BRSTComplex.cohomologyNearVOA C hconf) where
  __ := ω.toVacuumFunctional.toCohomology C hconf hQ
  map_L1 x := by
    obtain ⟨x, rfl⟩ := C.prj_surjective x
    have hL1 : (BRST.BRSTComplex.cohomologyNearVOA C hconf).L 1 (C.prj x) =
        C.prj (C.modeK (BRST.BRSTComplex.confK C hconf) 2 x) := C.mode_Ycohom _ 2 x
    rw [hL1]
    change ω.toVacuumFunctional ((C.modeK _ 2 x : C.kerQ) : 𝒲) = 0
    rw [C.modeK_coe]
    exact ω.map_L1 (x : 𝒲)

/-- **The correlation functions of cohomology classes are the correlation functions of their
representatives.** -/
theorem sphereCorr_cohomology (ω : VacuumFunctional W)
    (C : BRST.BRSTComplex W.toSuperVertexAlgebra) (hconf : C.Q W.conformalVector = 0)
    (hQ : BRSTInvariant C ω) (v : Fin n → C.kerQ) :
    sphereCorr (ω.toCohomology C hconf hQ) n (fun i => C.prj (v i)) =
      sphereCorr ω n (fun i => (v i : 𝒲)) := by
  refine sphereCorr_eq_of_rel _ ω (r := fun x y => ∃ a : C.kerQ, C.prj a = x ∧ (a : 𝒲) = y)
    ⟨C.vacK, rfl, rfl⟩ ?_ ?_ fun i => ⟨v i, rfl, rfl⟩
  · rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨x, rfl, rfl⟩ k
    exact ⟨C.modeK a k x, (C.mode_Ycohom a k x).symm, C.modeK_coe a k x⟩
  · rintro _ _ ⟨a, rfl, rfl⟩
    rfl

/-- **Conservation of the ghost number**: if the ghost number is additive under products and `ω`
vanishes on nonzero ghost number, a correlation function of cohomology classes vanishes unless their
ghost numbers add up to zero. -/
theorem sphereCorr_cohomology_ghost (ω : VacuumFunctional W)
    (C : BRST.BRSTComplex W.toSuperVertexAlgebra) (hconf : C.Q W.conformalVector = 0)
    (hQ : BRSTInvariant C ω) (hvac : W.vacuum ∈ C.ghost 0) (hadd : C.GhostAdditive)
    (hω : ∀ g ≠ 0, ∀ x ∈ C.ghost g, ω x = 0) {g : Fin n → ℤ} {v : Fin n → C.Coh}
    (hv : ∀ i, v i ∈ C.ghostH (g i)) (hg : ∑ i, g i ≠ 0) :
    sphereCorr (ω.toCohomology C hconf hQ) n v = 0 := by
  refine sphereCorr_eq_zero_of_grading (ω.toCohomology C hconf hQ) (G := C.ghostH)
    (C.mem_ghostH.mpr ⟨C.vacK, hvac, rfl⟩) (fun a b u hu x hx k => C.ghostH_mode hadd hu hx k)
    (fun a ha x hx => ?_) hv hg
  obtain ⟨y, hy, rfl⟩ := C.mem_ghostH.mp hx
  exact hω a ha _ hy

/-! ## Relative cohomology -/

section Relative

variable (C : BRST.BRSTComplex W.toSuperVertexAlgebra)
  (S : SuperVertexSubalgebra W.toSuperVertexAlgebra)
  (hQ : ∀ x ∈ S.carrier, C.Q x ∈ S.carrier)
  (hg : DirectSum.IsInternal fun j => (C.ghost j).comap S.carrier.subtype)
  (hω : W.conformalVector ∈ S.carrier) (hc : C.Q W.conformalVector = 0)

/-- The vacuum functional that a BRST-invariant one induces on the cohomology of a subcomplex. -/
noncomputable def VacuumFunctional.toRelative (ω : VacuumFunctional W) (h : BRSTInvariant C ω) :
    VacuumFunctional (C.relativeNearVOA S hQ hg hω hc) :=
  (ω.pullback (V₁ := (S.toVOASubalgebra hω).toSuperNearVOA) S.carrier.subtype rfl
    (fun _ _ hx => hx) fun _ _ _ => rfl).toCohomology (C.restrict S hQ hg) (Subtype.ext hc)
      fun x => h x

/-- Correlation functions of relative BRST classes are the correlation functions of their
representatives. -/
theorem sphereCorr_relative (ω : VacuumFunctional W) (h : BRSTInvariant C ω)
    (v : Fin n → (C.restrict S hQ hg).kerQ) :
    sphereCorr (ω.toRelative C S hQ hg hω hc h) n (fun i => (C.restrict S hQ hg).prj (v i)) =
      sphereCorr ω n (fun i => ((v i : S.carrier) : 𝒲)) := by
  refine sphereCorr_eq_of_rel _ ω (r := fun x y => ∃ a : (C.restrict S hQ hg).kerQ,
    (C.restrict S hQ hg).prj a = x ∧ ((a : S.carrier) : 𝒲) = y)
    ⟨(C.restrict S hQ hg).vacK, rfl, rfl⟩ ?_ ?_ fun i => ⟨v i, rfl, rfl⟩
  · rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨x, rfl, rfl⟩ k
    exact ⟨(C.restrict S hQ hg).modeK a k x, ((C.restrict S hQ hg).mode_Ycohom a k x).symm,
      congrArg Subtype.val ((C.restrict S hQ hg).modeK_coe a k x)⟩
  · rintro _ _ ⟨a, rfl, rfl⟩
    rfl

end Relative

end VOA.SphereCorrelators
