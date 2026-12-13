/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.DeformationLiftedModes
import VOA.Core.VacuumMoments

/-!
# Vacuum moments and simple quotients

A graded homomorphism preserves all vacuum moments. In particular, passing
to a nonzero quotient loses no moments. If the marked states are cyclic in
the simple quotient, the kernel of the word probes is exactly the maximal
ideal. Thus moments reconstruct the simple quotient even when the original
algebra has singular vectors.
-/

namespace VOA

section

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
variable {W : VertexOperatorAlgebra V} {T : VertexOperatorAlgebra U} {φ : V →ₗ[ℂ] U}

/-- Preserving the conformal vector implies preservation of each weight space. -/
theorem IsVOAHom.map_grading_of_conformal (hφ : IsVOAHom W T φ)
    (hω : φ W.conformalVector = T.conformalVector) {n : ℤ} {v : V} (hv : v ∈ W.grading n) :
    φ v ∈ T.grading n := by
  rw [Deform.grading_eq_L_zero_eigenspace (W := T), Module.End.mem_eigenspace_iff,
    ← hφ.map_L hω 0 v, W.L_zero_grading v hv, _root_.map_smul]

end

namespace VacuumMoments

open QuotVOA

noncomputable section

variable {ι V U : Type*}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
variable {W : VertexOperatorAlgebra V} {T : VertexOperatorAlgebra U}
variable {g : ι → V} {f : ι → U} {φ : V →ₗ[ℂ] U}

/-- A homomorphism intertwines every word of modes. -/
theorem map_act (hφ : IsVOAHom W T φ) (hg : ∀ i, φ (g i) = f i) (w : Word ι) (x : V) :
    φ (act W g w x) = act T f w (φ x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, n⟩ := a
    rw [act_cons, act_cons, hφ.map_smul, hg, ih]

/-- Cyclicity descends along any surjective homomorphism. -/
theorem Cyclic.map (hc : Cyclic W g) (hφ : IsVOAHom W T φ) (hs : Function.Surjective φ) :
    Cyclic T (φ ∘ g) := by
  have e : (fun w => act T (φ ∘ g) w T.vacuum) =
      φ ∘ (fun w => act W g w W.vacuum) := by
    funext w
    rw [Function.comp_apply, map_act hφ (f := φ ∘ g) (fun _ => rfl), hφ.map_vacuum]
  unfold Cyclic at hc ⊢
  rw [e, Set.range_comp, ← Submodule.map_span, hc, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hs

/-- Word probes are natural for graded homomorphisms. -/
theorem probe_map (hv : W.vacuum ≠ 0) (ht : T.vacuum ≠ 0) (hφ : IsVOAHom W T φ)
    (hgr : ∀ n : ℤ, ∀ v ∈ W.grading n, φ v ∈ T.grading n)
    (hg : ∀ i, φ (g i) = f i) (x : V) :
    probe T f ht (φ x) = probe W g hv x := by
  funext w
  change bra T ht (act T f w (φ x)) = bra W hv (act W g w x)
  rw [← map_act hφ hg, bra_map W hv ht hφ.map_vacuum hgr]

theorem moment_map (hv : W.vacuum ≠ 0) (ht : T.vacuum ≠ 0) (hφ : IsVOAHom W T φ)
    (hgr : ∀ n : ℤ, ∀ v ∈ W.grading n, φ v ∈ T.grading n)
    (hg : ∀ i, φ (g i) = f i) (w : Word ι) :
    moment T f ht w = moment W g hv w := by
  have e := probe_map hv ht hφ hgr hg W.vacuum
  rw [hφ.map_vacuum] at e
  exact congrFun e w

/-- Marks on the canonical simple quotient. -/
abbrev quotientGen (W : VertexOperatorAlgebra V) (g : ι → V) :=
  (maxGradedIdeal W).mkQ ∘ g

theorem Cyclic.quotient (hg : Cyclic W g) : Cyclic (maxQuotientVOA W) (quotientGen W g) :=
  hg.map (isVOAHom_mkQ_max W) (maxGradedIdeal W).mkQ_surjective

theorem probe_quotient (hv : W.vacuum ≠ 0) (g : ι → V) (x : V) :
    probe (maxQuotientVOA W) (quotientGen W g) (isSimple_maxQuotientVOA' W hv).vacuum_ne_zero
      ((maxGradedIdeal W).mkQ x) = probe W g hv x :=
  probe_map hv _ (isVOAHom_mkQ_max W) (fun _ _ h => Submodule.mem_map_of_mem h)
    (fun _ => rfl) x

/-- The invisible states are precisely the maximal ideal. Only the quotient
has to be cyclic. -/
theorem ker_probe_eq_maxGradedIdeal (hv : W.vacuum ≠ 0)
    (hg : Cyclic (maxQuotientVOA W) (quotientGen W g)) :
    LinearMap.ker (probe W g hv) = maxGradedIdeal W := by
  ext x
  rw [LinearMap.mem_ker, ← probe_quotient hv]
  have hi := probe_injective hg (isSimple_maxQuotientVOA' W hv)
  rw [map_eq_zero_iff _ hi, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Equal moments determine a unique marked isomorphism of simple quotients.
Cyclicity of the initial algebras suffices by `Cyclic.quotient`. -/
theorem reconstruct_quotients (hv : W.vacuum ≠ 0) (ht : T.vacuum ≠ 0)
    (hg : Cyclic (maxQuotientVOA W) (quotientGen W g))
    (hf : Cyclic (maxQuotientVOA T) (quotientGen T f))
    (he : ∀ w, moment W g hv w = moment T f ht w) :
    ∃! e : (V ⧸ maxGradedIdeal W) ≃ₗ[ℂ] (U ⧸ maxGradedIdeal T),
      IsVOAHom (maxQuotientVOA W) (maxQuotientVOA T) e.toLinearMap ∧
      ∀ i, e (quotientGen W g i) = quotientGen T f i := by
  apply reconstruct hg hf (isSimple_maxQuotientVOA' W hv) (isSimple_maxQuotientVOA' T ht)
  intro w
  exact (congrFun (probe_quotient hv g W.vacuum) w).trans
    ((he w).trans (congrFun (probe_quotient ht f T.vacuum) w).symm)

end
end VacuumMoments
end VOA
