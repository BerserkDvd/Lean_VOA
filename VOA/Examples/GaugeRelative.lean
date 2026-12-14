/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeNilpotency
import VOA.Examples.GhostNumberGrading
import VOA.Core.RelativeProducts
import VOA.Examples.RelativeEnergy
import VOA.Examples.Sl2SemiInfiniteDifferential

/-! # Absolute and relative complexes for an arbitrary gauged current algebra -/

namespace VOA.AffineGeneral
open ComplexFermion Sl2SemiInfinite
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
  {D : LieData κ ι} {F : Family ι W}
namespace Gauge
variable (A : Gauge D F)
local notation "b" => F.ψ
local notation "Y" => W.Y

open VOA.RelativeCochain

/-- The absolute differential and integral ghost-number decomposition. -/
def absolute : BRST.BRSTComplex W where
  ghost := F.grading
  ghost_isInternal := F.grading_internal
  Q := A.Q
  Q_wt := A.Q_wt
  Q_odd p x hx := by
    rw [add_comm]
    exact W.parity_mode _ A.odd _ hx 0
  Q_ghost j x hx := by
    rw [F.mem_grading] at hx ⊢
    rw [A.number_Q, hx, map_smul, Int.cast_add, Int.cast_one, add_smul, one_smul, add_comm]
  Q_sq := A.Q_sq
  Q_deriv := odd_zeroMode_deriv (zeroModeCommutator_of_translation F.translation) A.odd

/-- Both relative constraints, including the ghost term in the total current. -/
def relative : Submodule ℂ V :=
  (⨅ a, LinearMap.ker (mode (Y (b a)) 0)) ⊓
  (⨅ a, LinearMap.ker (mode (Y (A.total a)) 0))

theorem mem_relative (x : V) :
    x ∈ A.relative ↔ (∀ a, mode (Y (b a)) 0 x = 0) ∧
      (∀ a, mode (Y (A.total a)) 0 x = 0) := by
  simp only [relative, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

theorem relative_Q (x : V) (hx : x ∈ A.relative) : A.Q x ∈ A.relative := by
  rw [A.mem_relative] at hx ⊢
  constructor
  · intro i
    have e := LinearMap.congr_fun (A.cartan i 0) x
    rwa [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      hx.1, map_zero, add_zero, hx.2] at e
  · intro i
    have e := LinearMap.congr_fun (A.total_comm i 0) x
    rwa [Module.End.mul_apply, Module.End.mul_apply, hx.2, map_zero] at e

theorem relative_mode (x : V) (hx : x ∈ A.relative)
    (y : V) (hy : y ∈ A.relative) (m : ℤ) : mode (Y x) m y ∈ A.relative := by
  rw [A.mem_relative] at hx hy ⊢
  constructor
  · intro i
    rw [odd_zeroMode_deriv (zeroModeCommutator_of_translation F.translation) (F.odd i 0),
      hx.1, hy.1, map_zero, mode_zero, LinearMap.zero_apply, map_zero, add_zero]
  · intro i
    rw [even_zeroMode_deriv (zeroModeCommutator_of_translation F.translation) (A.total_even i),
      hx.2, hy.2, map_zero, mode_zero, LinearMap.zero_apply, map_zero, add_zero]

theorem stable : RelativeProducts.Stable A.absolute A.relative where
  differential := A.relative_Q
  parity x hx := by
    rw [A.mem_relative] at hx ⊢
    exact ⟨fun i => RelativeProducts.sign_kernel (F.odd i 0) 0 (hx.1 i),
      fun i => RelativeProducts.sign_kernel (A.total_even i) 0 (hx.2 i)⟩
  product := A.relative_mode

/-- The relative cochain complex, with the same differential as the
relative quotient carrying all vertex products. -/
abbrev rel : ZGradedComplex ℂ where
  carrier := A.relative
  degSub j := (F.grading j).comap A.relative.subtype
  d := A.stable.d
  d_sq := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (A.absolute.Q_apply_Q x.val)
  d_deg j := by
    rintro _ ⟨x,hx,rfl⟩
    exact A.absolute.Q_ghost j x.val hx

theorem internal : DirectSum.IsInternal A.rel.degSub := by
  let := F.grading_internal.chooseDecomposition _
  apply isInternal_comap F.grading A.relative
  intro j x hx
  rw [A.mem_relative] at hx ⊢
  constructor
  · intro i
    let e : ℤ ≃ ℤ := (BRST.shiftOne ℤ).symm
    refine BRST.homogProj_mem_ker F.grading (f := mode (Y (b i)) 0) (e := e) ?_ j (hx.1 i)
    intro g y hy
    have he : e g = g - 1 := by
      apply (BRST.shiftOne ℤ).injective
      exact ((BRST.shiftOne ℤ).apply_symm_apply g).trans (sub_add_cancel g 1).symm
    rw [F.mem_grading] at hy ⊢
    rw [F.number_derivation (F.odd i 0), F.number_ψ, map_neg, mode_neg,
      LinearMap.neg_apply, hy, map_smul, he, Int.cast_sub, Int.cast_one]
    module
  · intro i
    refine BRST.homogProj_mem_ker F.grading (f := mode (Y (A.total i)) 0)
      (e := Equiv.refl ℤ) ?_ j (hx.2 i)
    intro g y hy
    rw [F.mem_grading] at hy ⊢
    rw [F.number_derivation (A.total_even i), A.total_neutral, map_zero, mode_zero,
      LinearMap.zero_apply, zero_add, hy, map_smul, Equiv.refl_apply]

theorem vacuum_mem : W.vacuum ∈ A.relative :=
  (A.mem_relative _).mpr ⟨fun _ => (W.creation _).2 0 le_rfl,
    fun _ => (W.creation _).2 0 le_rfl⟩

end Gauge
end
end VOA.AffineGeneral
