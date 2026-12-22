/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.BRSTCohomology
import VOA.Core.SuperZeroModes

/-!
# The BRST complex of an odd weight-one current

A BRST charge is usually given as the zero mode `Q = J₍₀₎` of an odd state `J` of weight one, the
BRST current.  By `Core.SuperZeroModes` such an operator is automatically an odd derivation of all
products that preserves the weight, and `Q² = 0` follows from `J₍₀₎ J` being a derivative.  So a
current and a compatible ghost-number grading determine a `BRSTComplex`.  If `J` is a Virasoro
primary, the conformal vector is `Q`-closed.

## Main declarations

* `BRST.ofCurrent` — **the BRST complex of an odd weight-one current.**
* `BRST.ofCurrent_conformalVector` — for a primary current the conformal vector is closed.
-/

namespace VOA.BRST

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- **The BRST complex of an odd weight-one current** `J`: the differential is the zero mode of `J`.
The data are an internal ghost-number grading which that zero mode raises by one, and a state whose
derivative is `J₍₀₎ J`. -/
noncomputable def ofCurrent (V : SuperNearVOA 𝒱) (ghost : ℤ → Submodule ℂ 𝒱)
    (ghost_isInternal : DirectSum.IsInternal ghost) (J : 𝒱) (hwt : J ∈ V.grading 1)
    (hodd : J ∈ V.parity 1) (hghost : ∀ g, ∀ v ∈ ghost g, V.smul J 0 v ∈ ghost (g + 1))
    (hsq : ∃ x, V.smul J 0 J = V.L (-1) x) : BRSTComplex V.toSuperVertexAlgebra where
  ghost := ghost
  ghost_isInternal := ghost_isInternal
  Q := mode (V.Y J) 0
  Q_wt h v hv := by
    have hm := V.smul_mem_grading hwt hv 0
    rwa [show (1 : ℂ) + h - (0 : ℤ) - 1 = h by push_cast; ring] at hm
  Q_odd p v hv := by
    have hm := V.smul_mem_parity hodd hv 0
    rwa [add_comm] at hm
  Q_ghost := hghost
  Q_sq := by
    obtain ⟨x, hx⟩ := hsq
    refine LinearMap.ext fun y => ?_
    have h := V.smul_zero_smul_homog hodd hodd 0 y
    rw [hx, V.smul_L_neg_one_zero, zero_add, koszul_one_one, neg_one_smul] at h
    have h2 : (2 : ℂ) • V.smul J 0 (V.smul J 0 y) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  Q_deriv u v n := by
    have h := V.smul_zero_smul hodd u n v
    rwa [show V.toParityGrading.koszulOp 1 u = sgn V.toSuperVertexAlgebra u by
      simp [ParityGrading.koszulOp, sgn, parGrading, SuperVertexAlgebra.toParityGrading]] at h

@[simp] theorem ofCurrent_Q (V : SuperNearVOA 𝒱) (ghost : ℤ → Submodule ℂ 𝒱)
    (ghost_isInternal : DirectSum.IsInternal ghost) (J : 𝒱) (hwt : J ∈ V.grading 1)
    (hodd : J ∈ V.parity 1) (hghost : ∀ g, ∀ v ∈ ghost g, V.smul J 0 v ∈ ghost (g + 1))
    (hsq : ∃ x, V.smul J 0 J = V.L (-1) x) :
    (ofCurrent V ghost ghost_isInternal J hwt hodd hghost hsq).Q = mode (V.Y J) 0 := rfl

/-- If the current is a Virasoro primary, the conformal vector is closed. -/
theorem ofCurrent_conformalVector (V : SuperNearVOA 𝒱) (ghost : ℤ → Submodule ℂ 𝒱)
    (ghost_isInternal : DirectSum.IsInternal ghost) (J : 𝒱) (hwt : J ∈ V.grading 1)
    (hodd : J ∈ V.parity 1) (hghost : ∀ g, ∀ v ∈ ghost g, V.smul J 0 v ∈ ghost (g + 1))
    (hsq : ∃ x, V.smul J 0 J = V.L (-1) x) (hprim : ∀ k : ℕ, 1 ≤ k → V.L (k : ℤ) J = 0) :
    (ofCurrent V ghost ghost_isInternal J hwt hodd hghost hsq).Q V.conformalVector = 0 := by
  have h := V.smul_zero_conformalVector hodd hwt hprim
  rwa [sub_self, zero_smul] at h

end VOA.BRST
