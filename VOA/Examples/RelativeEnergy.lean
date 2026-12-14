/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import VOA.Core.BRSTCohomology
import VOA.RelativeCochain.VacuumComparison
import VOA.RelativeCochain.TotalComparison

/-!
# Finite ambient weights and the BRST energy

The hypotheses are weight support and the action of an operator on
each weight space. No equality of the Sugawara grading with the ambient
grading of the first factor is needed.
-/

namespace VOA.RelativeEnergy
open VOA.RelativeCochain VOA.RelativeCochain.Spectral
open Module (End)
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable (V : SuperVertexAlgebra M)

/-- An operator preserving the ambient weights is locally finite. -/
theorem finite (D : End ℂ M) (hd : ∀ w, ∀ x ∈ V.grading w, D x ∈ V.grading w) :
    LocallyFinite D := by
  classical
  let := V.isInternal.chooseDecomposition _
  intro x
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj V.grading x
  let S : Submodule ℂ M := ⨆ i : s, V.grading i
  have (i : s) : FiniteDimensional ℂ (V.grading i) := V.finrank _
  refine ⟨S, inferInstance, ?_, ?_⟩
  · rw [← hs]
    exact S.sum_mem fun w hw => Submodule.mem_iSup_of_mem (⟨w,hw⟩ : s)
      (homogProj_mem V.grading w x)
  · have h : S ≤ S.comap D := by
      refine iSup_le fun i y hy => ?_
      exact Submodule.mem_iSup_of_mem i (hd i _ hy)
    exact fun _ hy => h hy

theorem finite_of_embedding {N : Type*} [AddCommGroup N] [Module ℂ N]
    (e : N →ₗ[ℂ] M) (hi : Function.Injective e) (d : End ℂ N) (D : End ℂ M)
    (he : ∀ x, e (d x) = D (e x)) (hf : LocallyFinite D) : LocallyFinite d := by
  intro x
  obtain ⟨S, hS, hx, hs⟩ := hf (e x)
  refine ⟨S.comap e, ?_, hx, ?_⟩
  · exact Module.Finite.of_injective
      ((e.comp (S.comap e).subtype).codRestrict S (fun v => v.property))
      (fun v w h => Subtype.ext (hi (congrArg Subtype.val h)))
  · intro y hy
    change e (d y) ∈ S
    rw [he]
    exact hs _ hy

variable {V} (H : End ℂ M)
  (eig : ∀ w, ∀ x ∈ V.grading w, H x = w • x)
include eig

theorem oscillator (hn : ∀ w, (¬ ∃ n : ℕ, (n : ℂ) = w) → V.grading w = ⊥) :
    Oscillator H := by
  classical
  let := V.isInternal.chooseDecomposition _
  intro x hx
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj V.grading x
  rw [← hs]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : ∃ n : ℕ, (n : ℂ) = w
  · obtain ⟨n,rfl⟩ := hw
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro g
    apply hx n (g.comp (homogProj V.grading n))
    intro y
    have hp : ∀ d, ∀ z ∈ V.grading d, H z ∈ V.grading d := by
      intro d z hz
      rw [eig d z hz]
      exact Submodule.smul_mem _ _ hz
    rw [LinearMap.comp_apply, homogProj_comm V.grading H hp, eig _ _ (homogProj_mem _ _ _),
      map_smul, Nat.cast_smul_eq_nsmul, LinearMap.comp_apply]
  · have h := homogProj_mem V.grading w x
    rwa [hn _ hw, Submodule.mem_bot] at h

theorem ground_mem {x : M} (hx : H x = 0) : x ∈ V.grading 0 := by
  classical
  let := V.isInternal.chooseDecomposition _
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj V.grading x
  rw [← hs]
  apply Submodule.sum_mem
  intro w _
  by_cases hw : w = 0
  · subst w; exact homogProj_mem _ _ _
  have hp : ∀ d, ∀ z ∈ V.grading d, H z ∈ V.grading d := by
    intro d z hz
    rw [eig d z hz]
    exact Submodule.smul_mem _ _ hz
  have h := homogProj_comm V.grading H hp w x
  rw [hx, map_zero, eig _ _ (homogProj_mem _ _ _)] at h
  rw [(smul_eq_zero.mp h.symm).resolve_left hw]
  exact Submodule.zero_mem _

omit eig in
/-- Turn the state equation into the operator equation.
For a weight-two primitive the conformal zero mode is mode 1. -/
theorem cartan (B : BRST.BRSTComplex V) {g : M} (hg : g ∈ V.parity 1) (x : M) :
    B.Q (mode (V.Y g) 1 x) + mode (V.Y g) 1 (B.Q x) =
      mode (V.Y (B.Q g)) 1 x := by
  rw [B.Q_deriv, BRST.sgn_odd hg, map_neg, mode_neg, LinearMap.neg_apply,
    add_assoc, neg_add_cancel, add_zero]

end
end VOA.RelativeEnergy
