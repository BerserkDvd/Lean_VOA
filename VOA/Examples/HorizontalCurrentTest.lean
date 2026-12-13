/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.HorizontalLowWeights

/-!
# Testing a horizontal invariant with two current modes

When the first mode applied to a singlet is killed by all positive currents,
its Sugawara weight is forced by the adjoint Casimir. This gives a small
test for vanishing, useful in particular at weight three.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite DiagonalProjection
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} (D : LieData κ ι)

variable (V : VertexOperatorAlgebra M) (A : VacuumCurrents κ k V.vacuum)
local notation "G" => V.toPreVertexAlgebra.toSuper.grading

theorem one_intertwines {n : ℕ} {x : M} (hx : x ∈ horizontal V A n) (a b : 𝔤) :
    A.op 0 a (A.op 1 b x) = A.op 1 ⁅a, b⁆ x := by
  have h : A.op 0 a x = 0 := (Submodule.mem_iInf _).mp hx.2 a
  simp [A.comm 0 1, h]

variable (hr : Realized V.toPreVertexAlgebra.toSuper A) (h1 : WeightOne V A)
  (hω : V.conformalVector = sugawara D A) (hd : D.h ≠ 0) (hk : k + D.h ≠ 0)

include hr h1 hω hd hk in
/-- A primary first-mode image transforms in the adjoint representation.
Its weight is forced, unless it vanishes. -/
theorem one_eq_zero_of_primary {n : ℕ} (hne : 2 * (k + D.h) * ((n : ℂ) - 1) ≠ 2 * D.h)
    {x : M} (hx : x ∈ horizontal V A n) (a : 𝔤)
    (h : ∀ b, A.op 1 b (A.op 1 a x) = 0) : A.op 1 a x = 0 := by
  have hp := A.positive_of_one D hd h
  have he := sugawara_primary D V.toPreVertexAlgebra.toSuper (voaTranslation V)
    (DSMor.mem_parity_zero_toSuper _) A hr hp
  have hg : A.op 1 a x ∈ G ((n : ℂ) - 1) := by
    have t := current_shift V A hr h1 1 a n x hx.1
    rwa [Int.cast_one] at t
  have hw := voa_L0_complex_grading V _ _ hg
  erw [← hω] at he
  have e := congrArg (fun y => (2 * (k + D.h)) • y) (hw.symm.trans he)
  have hc : ∑ i, ⁅D.dual i, ⁅D.basis i, a⁆⁆ = (2 * D.h) • a := by
    rw [← D.casimir, InvariantCubic.dual_exchange D (fun b c => ⁅b, ⁅c, a⁆⁆)]
    · intro c; constructor <;> intros <;> simp
    · intro b; constructor <;> intros <;> simp
  let f := (A.op 1).flip x
  have ef := congrArg f hc
  rw [map_sum, map_smul] at ef
  rw [smul_inv_smul₀ (mul_ne_zero two_ne_zero hk), ← mul_smul] at e
  simp only [one_intertwines V A hx] at e
  have e' : (2 * (k + D.h) * ((n : ℂ) - 1) - 2 * D.h) • (A.op 1 a x) = 0 := by
    rw [sub_smul, e]
    exact sub_eq_zero.mpr ef
  exact (smul_eq_zero.mp e').resolve_left (sub_ne_zero.mpr hne)

include hr hω hd in
theorem eq_zero_of_one [LieAlgebra.IsSimple ℂ 𝔤] {n : ℕ} (hn : n ≠ 0)
    {x : M} (hx : x ∈ horizontal V A n) {a : 𝔤} (ha : a ≠ 0)
    (h : A.op 1 a x = 0) : x = 0 := by
  let I : LieIdeal ℂ 𝔤 :=
    { LinearMap.ker ((A.op 1).flip x) with
      lie_mem := by
        intro b c hc
        change A.op 1 c x = 0 at hc
        change A.op 1 ⁅b, c⁆ x = 0
        rw [← one_intertwines V A hx, hc, map_zero] }
  have hI : I = ⊤ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with e | e
    · have ha' : a ∈ I := h
      rw [e] at ha'
      exact (ha ((LieSubmodule.mem_bot a).mp ha')).elim
    · exact e
  have hz : x ∈ A.invariants := by
    rw [mem_iff A D hd]
    refine ⟨fun b => (Submodule.mem_iInf _).mp hx.2 b, fun b => ?_⟩
    change b ∈ I
    rw [hI]
    exact LieSubmodule.mem_top b
  have he := sugawara_zero D V.toPreVertexAlgebra.toSuper (voaTranslation V)
    (DSMor.mem_parity_zero_toSuper _) A hr hz 1 (by decide)
  erw [← hω] at he
  have hw := voa_L0_complex_grading V n x hx.1
  exact (smul_eq_zero.mp (hw.symm.trans he)).resolve_left (by exact_mod_cast hn)

end
end VOA.AffineGeneral.VacuumCurrents
