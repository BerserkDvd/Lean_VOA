/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.CurrentMoments
import VOA.Core.MomentQuotient
import VOA.Examples.VirasoroSimple
import VOA.Modules.CoreFixUnitary

/-!
# The Virasoro simple quotient from stress-tensor moments

The universal vacuum module is cyclic. Its moment kernel is the maximal
ideal at every charge. At charge zero this kernel contains the nonzero
universal stress tensor, and the simple quotient is the one-dimensional VOA.
-/

namespace VOA.VirasoroMoments

open VacuumMoments VirModule VirSimple QuotVOA

noncomputable section

variable (c : ℂ)

/-- The marking consists of the stress tensor alone. -/
abbrev mark {V : Type*} [AddCommGroup V] [Module ℂ V] (W : VertexOperatorAlgebra V) :
    Unit → V := fun _ => W.conformalVector

theorem cyclic : Cyclic (virasoroVOA c) (mark (virasoroVOA c)) := by
  apply eq_top_iff.mpr
  rw [← negSpanVir_eq_top c, negSpanVir]
  apply Submodule.span_mono
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons n l ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨((), -(n : ℤ) - 1) :: w, ?_⟩
    dsimp only at hw ⊢
    rw [act_cons, hw, negWordVir_cons]
    change mode (virYA c (omegaVir c)) _ _ = _
    rw [virYA_omega, mode_YomegaVir, show -(n : ℤ) - 1 - 1 = -(n : ℤ) - 2 by ring]

theorem simple_cyclic : Cyclic (virasoroSimple c) (mark (virasoroSimple c)) :=
  (cyclic c).quotient

theorem kernel :
    LinearMap.ker (probe (virasoroVOA c) (mark (virasoroVOA c)) (vacVec_ne_zero c)) =
      maxIdealVir c :=
  ker_probe_eq_maxGradedIdeal _ (cyclic c).quotient

/-- The quotient projection preserves every marked moment. -/
theorem quotient_moment (w : Word Unit) :
    moment (virasoroSimple c) (mark (virasoroSimple c)) (virasoroSimple_vacuum_ne_zero c) w =
    moment (virasoroVOA c) (mark (virasoroVOA c)) (vacVec_ne_zero c) w := by
  have h := isVOAHom_mkQ_max (virasoroVOA c)
  exact moment_map _ _ h (fun _ _ hx => h.map_grading_of_conformal rfl hx) (fun _ => rfl) w

/-- Any cyclic stress tensor of charge `c` gives the same simple quotient as
the universal vacuum module. It suffices that the quotient be cyclic. -/
theorem identify_quotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : VertexOperatorAlgebra V) (hv : W.vacuum ≠ 0) (hc : W.centralCharge = c)
    (hg : Cyclic (maxQuotientVOA W) (mark (maxQuotientVOA W))) :
    ∃! e : (VirUniv c ⧸ maxIdealVir c) ≃ₗ[ℂ] (V ⧸ maxGradedIdeal W),
      IsVOAHom (virasoroSimple c) (maxQuotientVOA W) e.toLinearMap ∧
      e (virasoroSimple c).conformalVector = (maxQuotientVOA W).conformalVector := by
  obtain ⟨e, ⟨hh, he⟩, hu⟩ :=
    reconstruct_quotients (W := virasoroVOA c) (g := mark (virasoroVOA c)) (f := mark W)
      (vacVec_ne_zero c) hv (cyclic c).quotient hg
      (stress_moments _ _ ((virasoroVOA_centralCharge c).trans hc.symm))
  exact ⟨e, ⟨hh, he ()⟩, fun e' he' => hu e' ⟨he'.1, fun _ => he'.2⟩⟩

private theorem trivial_simple : trivialVOAℂ.IsSimple :=
  ⟨top_ne_bot, fun I _ => IsSimpleOrder.eq_bot_or_eq_top I⟩

private theorem trivial_cyclic : Cyclic trivialVOAℂ (mark trivialVOAℂ) := by
  apply eq_top_iff.mpr
  intro x _
  have h : trivialVOAℂ.vacuum ∈ Submodule.span ℂ
      (Set.range fun w => act trivialVOAℂ (mark trivialVOAℂ) w trivialVOAℂ.vacuum) :=
    Submodule.subset_span ⟨[], rfl⟩
  have e := Submodule.smul_mem _ x h
  change x * 1 ∈ _ at e
  rwa [mul_one] at e

/-- Reconstruction at charge zero identifies the simple quotient with the
trivial VOA, preserving the conformal vector. -/
theorem simple_zero :
    ∃! e : (VirUniv 0 ⧸ maxIdealVir 0) ≃ₗ[ℂ] ℂ,
      IsVOAHom (virasoroSimple 0) trivialVOAℂ e.toLinearMap ∧
      e (virasoroSimple 0).conformalVector = 0 := by
  obtain ⟨e, ⟨hh, _, he⟩, hu⟩ :=
    reconstruct_conformal (simple_cyclic 0) trivial_cyclic (virasoroSimple_isSimple 0)
      trivial_simple (stress_moments _ _ rfl) () rfl rfl
  exact ⟨e, ⟨hh, he⟩, fun e' he' => hu e' ⟨he'.1, fun _ => he'.2, he'.2⟩⟩

/-- A nonzero state invisible to all probes. Simplicity in reconstruction
cannot simply be dropped. -/
theorem invisible_stress :
    omegaVir 0 ≠ 0 ∧
      probe (virasoroVOA 0) (mark (virasoroVOA 0)) (vacVec_ne_zero 0) (omegaVir 0) = 0 := by
  refine ⟨omegaVir_ne_zero 0, ?_⟩
  rw [← LinearMap.mem_ker, kernel, ← Submodule.Quotient.mk_eq_zero]
  obtain ⟨e, ⟨_, he⟩, _⟩ := simple_zero
  exact e.injective (he.trans (map_zero e).symm)

end
end VOA.VirasoroMoments
