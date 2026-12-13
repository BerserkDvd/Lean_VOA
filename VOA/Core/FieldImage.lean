/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.TensorVOA

/-!
# The span of the coefficient images of a field

A field local with a given field preserves the span of its coefficient
images. After projecting to the quotient by this span, one ordering of
the two fields vanishes identically. The opposite ordering is lower
truncated in the inner variable, so the locality factor cancels.
-/

namespace VOA.FieldImage

open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

def span (B : FormalDist (End ℂ M)) : Submodule ℂ M :=
  ⨆ n : ℤ, LinearMap.range (B n)

theorem mem (B : FormalDist (End ℂ M)) (n : ℤ) (x : M) : B n x ∈ span B :=
  Submodule.mem_iSup_of_mem n ⟨x,rfl⟩

theorem stable {A B : FormalDist (End ℂ M)} {ε : ℂ} (h : Localε ε A B)
    (hb : IsField B) (m : ℤ) {z : M} (hz : z ∈ span B) : A m z ∈ span B := by
  obtain ⟨N, hN⟩ := h
  let q := (span B).mkQ
  suffices span B ≤ (span B).comap (A m) from this hz
  apply iSup_le
  rintro n _ ⟨x, rfl⟩
  let F : End ℂ M →ₗ[ℂ] (M ⧸ span B) := q.comp (LinearMap.applyₗ x)
  let G : FormalDist₂ (M ⧸ span B) := fun i j => q (A i (B j x))
  have he : G = fun i j => F (bracketDistε ε A B i j) := by
    funext i j
    change _ = q ((A i * B j - ε • (B j * A i)) x)
    have hz' : q (B j (A i x)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem B _ _)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.mul_apply, map_sub, map_smul, hz', smul_zero, sub_zero]
  have hkill : mulBySubPow N G = 0 := by
    rw [he, TensorVA.mulBySubPow_congrMap, hN]
    funext i j
    exact F.map_zero
  obtain ⟨b, hB⟩ := hb x
  have hbb : IsBddBelow₂ G := by
    refine ⟨b, fun i j hj => ?_⟩
    change q (A i (B j x)) = 0
    rw [hB _ hj, map_zero, map_zero]
  have e := eq_zero_of_mulBySubPow_of_bddBelow N G hkill hbb
  exact (Submodule.Quotient.mk_eq_zero (span B)).mp (congrFun (congrFun e m) n)

end VOA.FieldImage
