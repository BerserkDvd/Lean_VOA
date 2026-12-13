/-
Copyright (c) 2026 Fedor K. Popov and Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.DeformationLiftedModes
import VOA.Core.QuotientVOA
import VOA.Core.VirasoroVector
import VOA.Modules.FiniteGenerationProof

/-!
# Restriction with a new conformal vector

A graded subspace containing the vacuum and closed under all modes inherits
the state-field map. To obtain a VOA one may use any Virasoro
vector whose zeroth and first modes agree with the ambient ones on the subspace.
The specialization to the ambient stress tensor is definitionally equal to
`VOASubalgebra.toVOA`, as proved in `VOA.Modularity.SubalgebraRestriction`.

Adapted from `VOA.Modularity.Twisted`. The restriction here drops the ambient
conformal-vector hypothesis and allows a different stress tensor and charge.
-/

namespace VOA

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- Invariance under the grading operator suffices for closure under all projections. -/
theorem piHom_mem_of_L0_stable {W : VertexOperatorAlgebra 𝒱} {I : Submodule ℂ 𝒱}
    (hI : ∀ x ∈ I, W.L 0 x ∈ I) (n : ℤ) {x : 𝒱} (hx : x ∈ I) : piHom W n x ∈ I := by
  classical
  let s := (DirectSum.decompose W.grading x).support
  by_cases hn : n ∈ s
  · have e : ∑ k ∈ s, piHom W k x = x := DirectSum.sum_support_decompose W.grading x
    exact QuotVOA.homogeneous_mem_of_L0_stable hI s (fun k => piHom W k x)
      (fun k _ => piHom_mem W k x) (e.symm ▸ hx) n hn
  have hz : DirectSum.decompose W.grading x n = 0 := by
    by_contra h
    exact hn (DFinsupp.mem_support_iff.mpr h)
  rw [piHom_apply, hz]
  exact I.zero_mem

/-- A graded, vacuum-containing, mode-closed subspace, before choosing a stress tensor. -/
structure GradedVARestriction (W : VertexOperatorAlgebra 𝒱) where
  carrier : Submodule ℂ 𝒱
  vacuum_mem : W.vacuum ∈ carrier
  smul_mem : ∀ u ∈ carrier, ∀ (n : ℤ), ∀ v ∈ carrier, W.smul u n v ∈ carrier
  graded : ∀ (n : ℤ), ∀ v ∈ carrier, piHom W n v ∈ carrier

namespace GradedVARestriction

variable {W : VertexOperatorAlgebra 𝒱} (S : GradedVARestriction W)

/-- Every coefficient of `Y(u,z)` preserves the subalgebra when `u` does. -/
theorem coeff_mem {u : 𝒱} (hu : u ∈ S.carrier) (k : ℤ) {x : 𝒱} (hx : x ∈ S.carrier) :
    W.Y u k x ∈ S.carrier := by
  have := S.smul_mem u hu (-k - 1) x hx
  rwa [PreVertexAlgebra.smul_def, mode_apply, show -(-k - 1) - 1 = k from by ring] at this

/-- The restricted state–field correspondence `Y_S(u,z)`, `u ∈ S`. -/
noncomputable def YS : S.carrier →ₗ[ℂ] FormalDist (Module.End ℂ S.carrier) where
  toFun u := fun k => (W.Y u k).restrict (fun x hx => S.coeff_mem u.2 k hx)
  map_add' u v := by
    funext k
    ext x
    simp only [Submodule.coe_add, map_add, LinearMap.restrict_apply]
    rfl
  map_smul' c u := by
    funext k
    ext x
    simp only [Submodule.coe_smul, map_smul, LinearMap.restrict_apply, RingHom.id_apply]
    rfl

@[simp] theorem YS_apply_coe (u : S.carrier) (k : ℤ) (x : S.carrier) :
    ((S.YS u k x : S.carrier) : 𝒱) = W.Y u k x := rfl

@[simp] theorem mode_YS_coe (u : S.carrier) (n : ℤ) (x : S.carrier) :
    ((mode (S.YS u) n x : S.carrier) : 𝒱) = mode (W.Y u) n x := rfl

/-- The induced grading `Sₙ = S ∩ 𝒱ₙ`. -/
def gradingS (n : ℤ) : Submodule ℂ S.carrier := (W.grading n).comap S.carrier.subtype

theorem mem_gradingS {n : ℤ} {x : S.carrier} : x ∈ S.gradingS n ↔ (x : 𝒱) ∈ W.grading n := Iff.rfl

/-- The induced grading is finite-dimensional. -/
instance gradingS_finrank (n : ℤ) : FiniteDimensional ℂ (S.gradingS n) := by
  have := W.finrank n
  refine Module.Finite.of_injective (LinearMap.codRestrict (W.grading n)
    (S.carrier.subtype.comp (S.gradingS n).subtype) (fun x => x.2)) ?_
  intro x y hxy
  have := congrArg Subtype.val hxy
  exact Subtype.ext (Subtype.ext this)

/-- The induced grading is an internal direct sum. -/
theorem gradingS_isInternal : DirectSum.IsInternal S.gradingS := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · -- Pull independence back along the subtype inclusion.
    have hW := W.isInternal.submodule_iSupIndep
    refine iSupIndep_def.mpr (fun i => ?_)
    rw [Submodule.disjoint_def]
    intro x hxi hxrest
    have h1 : (x : 𝒱) ∈ W.grading i := hxi
    have h2 : (x : 𝒱) ∈ ⨆ (j) (_ : j ≠ i), W.grading j := by
      have hmap : Submodule.map S.carrier.subtype (⨆ (j) (_ : j ≠ i), S.gradingS j)
          ≤ ⨆ (j) (_ : j ≠ i), W.grading j := by
        rw [Submodule.map_iSup]
        refine iSup_mono (fun j => ?_)
        rw [Submodule.map_iSup]
        refine iSup_mono (fun _ => ?_)
        exact Submodule.map_comap_le _ _
      exact hmap ⟨x, hxrest, rfl⟩
    have := (iSupIndep_def.mp hW i)
    rw [Submodule.disjoint_def] at this
    exact Subtype.ext (this _ h1 h2)
  · -- All homogeneous projections still belong to the subspace.
    rw [eq_top_iff]
    intro x _
    classical
    have hdec := DirectSum.sum_support_decompose W.grading (x : 𝒱)
    have hx : x = ∑ n ∈ (DirectSum.decompose W.grading (x : 𝒱)).support,
        (⟨piHom W n (x : 𝒱), S.graded n x x.2⟩ : S.carrier) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hdec.symm
    rw [hx]
    refine Submodule.sum_mem _ (fun n _ => ?_)
    exact Submodule.mem_iSup_of_mem n (piHom_mem W n (x : 𝒱))

/-- Restricted commutators agree with the commutator's restriction, degree by degree. -/
theorem mulBySubPow_bracket_coe (u v : S.carrier) (N : ℕ) (m n : ℤ) (x : S.carrier) :
    ((mulBySubPow N (bracketDist (S.YS u) (S.YS v)) m n x : S.carrier) : 𝒱)
      = mulBySubPow N (bracketDist (W.Y u) (W.Y v)) m n x := by
  induction N generalizing m n with
  | zero =>
      simp only [mulBySubPow, LinearMap.id_apply, bracketDist_apply, LinearMap.sub_apply,
        Module.End.mul_apply, Submodule.coe_sub]
      rfl
  | succ N ih =>
      simp only [mulBySubPow, LinearMap.comp_apply, mulBySub_apply, LinearMap.sub_apply,
        Submodule.coe_sub, ih]

/-- The induced pre-vertex algebra. The choice of stress tensor is separate. -/
noncomputable def toPre : PreVertexAlgebra S.carrier where
  grading := S.gradingS
  isInternal := S.gradingS_isInternal
  finrank := S.gradingS_finrank
  Y := S.YS
  vacuum := ⟨W.vacuum, S.vacuum_mem⟩
  vacuum_mem := by rw [mem_gradingS]; exact W.vacuum_mem
  grading_mode := by
    intro k l u hu v hv n
    rw [mem_gradingS] at hu hv ⊢
    rw [mode_YS_coe]
    exact W.grading_mode u hu v hv n
  vacuum_Y := by
    funext k
    ext x
    rw [YS_apply_coe, W.vacuum_Y, FormalDist.one_apply, FormalDist.one_apply]
    by_cases hk : k = 0 <;> simp [hk]
  creation := by
    intro u
    refine ⟨Subtype.ext ?_, fun n hn => Subtype.ext ?_⟩
    · rw [mode_YS_coe]; exact (W.creation u).1
    · rw [mode_YS_coe, Submodule.coe_zero]; exact (W.creation u).2 n hn
  locality := by
    intro u v
    obtain ⟨N, hN⟩ := W.locality u v
    refine ⟨N, ?_⟩
    funext m n
    ext x
    rw [S.mulBySubPow_bracket_coe u v N m n x, hN]
    rfl
  regularity := by
    intro u v
    obtain ⟨N, hN⟩ := W.regularity u v
    exact ⟨N, fun n hn => Subtype.ext (by rw [mode_YS_coe, hN n hn]; rfl)⟩

/-- Restrict the fields and change the conformal vector. Only two modes have to
agree with the old stress tensor, and only on the subspace. -/
noncomputable def toVOA (d : 𝒱) (c : ℂ) (hd : d ∈ S.carrier)
    (hvir : IsVirasoroVector W d c)
    (hT : ∀ x ∈ S.carrier, W.smul d 0 x = W.smul W.conformalVector 0 x)
    (hL : ∀ x ∈ S.carrier, W.smul d 1 x = W.smul W.conformalVector 1 x) :
    VertexOperatorAlgebra S.carrier where
  toPreVertexAlgebra := S.toPre
  conformalVector := ⟨d, hd⟩
  conformal_mem := by
    change d ∈ W.grading 2
    rw [Deform.grading_eq_L_zero_eigenspace (W := W), Module.End.mem_eigenspace_iff]
    norm_num
    exact (hL d hd).symm.trans hvir.self_product
  centralCharge := c
  virasoro := by
    intro m n
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have h := DFunLike.congr_fun (hvir m n) (x : 𝒱)
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      toPre, mode_YS_coe] at h ⊢
    split_ifs at h ⊢ <;> simpa using h
  L0_grading := by
    intro n v hv
    exact Subtype.ext ((hL v v.2).trans (W.L0_grading v hv))
  translation := by
    intro v
    funext k
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change W.Y (W.smul d 0 v) k x = ((deriv (S.YS v) k x : S.carrier) : 𝒱)
    rw [hT v v.2, PreVertexAlgebra.smul_def, W.translation v, deriv_apply, deriv_apply,
      LinearMap.smul_apply, LinearMap.smul_apply]
    rfl
  vacuum_grade := by
    ext x
    change x ∈ S.gradingS 0 ↔ x ∈ ℂ ∙ (⟨W.vacuum, S.vacuum_mem⟩ : S.carrier)
    rw [mem_gradingS, W.vacuum_grade, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext (by rw [Submodule.coe_smul]; exact hc)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [← hc, Submodule.coe_smul]⟩
  positivity := by
    intro n hn
    ext x
    change x ∈ S.gradingS n ↔ x ∈ (⊥ : Submodule ℂ S.carrier)
    rw [mem_gradingS, W.positivity n hn]
    simp

end GradedVARestriction

end VOA
