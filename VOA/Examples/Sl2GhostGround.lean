/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GhostGround
import VOA.Examples.Sl2CosetVacuum
import VOA.Examples.Sl2SemiInfiniteGhostModes

/-! # The joint relative ground states of the three adjoint ghost pairs -/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite SympFerm Ghost
open VOA.RelativeCochain.Spectral
open Module (End)
open scoped TensorProduct
noncomputable section

abbrev bzero (a : Fin 3) : End ℂ Sl2GhostSpace := mode (sl2GhostSVA.Y (bGhost a)) 0

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem field_one (i : Fin 2) :
    bcGhostSVA.Y (stWordSF [(0,i)]) = ghField i := by
  change YGh (stWordSF [(0,i)]) = _
  rw [YGh_word, ghostWord_single_field]

theorem singleton_odd (i : Fin 2) :
    stWordSF [(0,i)] ∈ bcGhostSVA.parity 1 := by
  have h := Ghost.ghostGrading_le_evenOdd _ (Ghost.stWordSF_mem_ghostGrading [(0,i)])
  simpa only [ghNum_cons, ghNum_nil, add_zero, ghCharge_odd] using! h

theorem strip_weight (V : SuperVertexAlgebra M) (hn : DSMor.NatSupported V.grading)
    {x : M ⊗[ℂ] FockSF} (hx : x ∈ TensorVA.tenGrading V bcGhostSVA 0)
    (hb : TensorVA.tenY V bcGhostSVA (V.vacuum ⊗ₜ[ℂ] stWordSF [(0, 0)]) (-1) x = 0) :
    ∃ v ∈ V.grading 0, x = v ⊗ₜ[ℂ] vacSF := by
  rw [tenGrading_zero_eq V bcGhostSVA hn DSMor.natSupported_bcGhostSVA] at hx
  rw [tenY_right_unit_field V bcGhostSVA (singleton_odd 0), TensorVA.rgtF, field_one] at hb
  have h (g : M →ₗ[ℂ] ℂ) : left g x ∈ gradingGh 0 := by
    have ht : TensorVA.tenSub (V.grading 0) (bcGhostSVA.grading 0) ≤
        (gradingGh 0).comap (left g) := by
      intro z hz
      refine TensorVA.tenSub_induction (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
        (fun c _ => Submodule.smul_mem _ c) ?_ hz
      intro v _ y hy
      change left g (v ⊗ₜ[ℂ] y) ∈ gradingGh 0
      rw [left_pure]
      exact Submodule.smul_mem _ _ hy
    exact ht hx
  obtain ⟨v,hv⟩ := strip h (unsigned V _ hb)
  obtain ⟨ε,hε⟩ := Module.Projective.exists_dual_eq_one ℂ
    (show vacSF ≠ 0 from (one_ne_zero : (1 : FockSF) ≠ 0))
  have ht : TensorVA.tenSub (V.grading 0) (bcGhostSVA.grading 0) ≤
      (V.grading 0).comap (right ε) := by
    intro z hz
    refine TensorVA.tenSub_induction (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
      (fun c _ => Submodule.smul_mem _ c) ?_ hz
    intro v hv y _
    change right ε (v ⊗ₜ[ℂ] y) ∈ V.grading 0
    rw [right_pure]
    exact Submodule.smul_mem _ _ hv
  have hmem : right ε x ∈ V.grading 0 := ht hx
  rw [hv, right_pure, hε, one_smul] at hmem
  exact ⟨v,hmem,hv⟩

theorem cancel_vac {x : M} (h : x ⊗ₜ[ℂ] vacSF = 0) : x = 0 :=
  by
    obtain ⟨ε,hε⟩ := Module.Projective.exists_dual_eq_one ℂ
      (show vacSF ≠ 0 from (one_ne_zero : (1 : FockSF) ≠ 0))
    simpa only [right_pure, hε, one_smul, map_zero] using congrArg (right ε) h

theorem ghost_clean {x : Sl2GhostSpace} (hx : x ∈ sl2GhostSVA.grading 0)
    (hb : ∀ a, bzero a x = 0) : x ∈ Submodule.span ℂ {sl2GhostSVA.vacuum} := by
  obtain ⟨v,hv,rfl⟩ := strip_weight ghostPairSVA natSupported_ghostPairSVA hx (hb 2)
  have h₁ := hb 1
  change TensorVA.tenY ghostPairSVA bcGhostSVA
    ((bcGhostSVA.vacuum ⊗ₜ[ℂ] stWordSF [(0, 0)]) ⊗ₜ[ℂ] bcGhostSVA.vacuum)
    (-1) (v ⊗ₜ[ℂ] vacSF) = 0 at h₁
  rw [tenY_left_unit] at h₁
  obtain ⟨w,hw,rfl⟩ := strip_weight bcGhostSVA DSMor.natSupported_bcGhostSVA hv
    (cancel_vac h₁)
  have h₀ := hb 0
  change TensorVA.tenY ghostPairSVA bcGhostSVA
    ((stWordSF [(0, 0)] ⊗ₜ[ℂ] bcGhostSVA.vacuum) ⊗ₜ[ℂ] bcGhostSVA.vacuum)
    (-1) ((w ⊗ₜ[ℂ] vacSF) ⊗ₜ[ℂ] vacSF) = 0 at h₀
  rw [tenY_left_unit] at h₀
  have e : TensorVA.tenY bcGhostSVA bcGhostSVA
      (stWordSF [(0, 0)] ⊗ₜ[ℂ] bcGhostSVA.vacuum) (-1) (w ⊗ₜ[ℂ] vacSF) = 0 := cancel_vac h₀
  rw [tenY_left_unit, field_one] at e
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (one_pair hw (cancel_vac e))
  apply Submodule.mem_span_singleton.mpr
  exact ⟨a, by rw [sl2GhostSVA_vacuum, TensorProduct.smul_tmul', TensorProduct.smul_tmul', ha]⟩

/-- A uniformly normalized vacuum coordinate suffices for any ghost multiplicity. -/
def groundOfGrading (V : SuperVertexAlgebra M) (hn : DSMor.NatSupported V.grading)
    (hv : V.vacuum ≠ 0) {ι : Type*} (b : ι → End ℂ M)
    (hc : ∀ x ∈ V.grading 0, (∀ a, b a x = 0) → x ∈ Submodule.span ℂ {V.vacuum}) :
    Ground ℂ M ι := by
  let H := DSMor.wtOp V.grading V.isInternal
  have eig : ∀ w, ∀ x ∈ V.grading w, H x = w • x :=
    fun w _ hx => Module.End.mem_eigenspace_iff.mp
      (DSMor.grading_le_eigen_wtOp _ V.isInternal w hx)
  let ε := (Module.Projective.exists_dual_eq_one ℂ hv).choose
  have hε : ε V.vacuum = 1 := (Module.Projective.exists_dual_eq_one ℂ hv).choose_spec
  refine ⟨H, oscillator H eig hn, V.vacuum, ε, hε, ?_, b, ?_⟩
  · rw [eig _ _ V.vacuum_mem, zero_smul]
  · intro w hw hb
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hc w (ground_mem H eig hw) hb)
    rw [map_smul, hε, smul_eq_mul, mul_one]

def ghosts : Ground ℂ Sl2GhostSpace (Fin 3) :=
  groundOfGrading sl2GhostSVA natSupported_sl2GhostSVA sl2GhostSVA_vacuum_ne_zero
    bzero (fun _ h => ghost_clean h)
end
end VOA.RelativeEnergy
