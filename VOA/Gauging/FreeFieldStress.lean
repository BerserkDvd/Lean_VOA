/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Gauging.FreeFieldWeights
import VOA.Gauging.StressTensor

/-!
# The stress tensor of free fields of weight one half

`S = -(ε / 2) ∑ᵢ :q(bⁱ)' q(bᵢ):`, with `ω(bⁱ, bⱼ) = δᵢⱼ` and `ε = (-1)^p`. For one symplectic pair
with `ω(β, γ) = 1` this is `(1/2) (:β γ': - :β' γ:)`.

## Main definitions and results

* `FreeFields.stress`: the state, and `FreeFields.stress_eq`, its expression in any basis.
* `FreeFields.primary`: the fields are primary of weight one half.
* `FreeFields.stressTensor`: if the fields generate, `S` is a stress tensor of central charge
  `-(ε / 2) dim E`.
* `FreeFields.stress_quadratic`, `FreeFields.quadratic_primary`: the second product of `S` with a
  quadratic current vanishes, so the current is primary of weight one if the fields generate.
* `FreeFields.stress_weight_one`: in that case the second product with every state of weight one
  vanishes.
-/

namespace VOA.AffineGeneral.Gauging.FreeFields

open Sl2SemiInfinite
open Module (End finrank)

noncomputable section

variable {E M : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]
  {p : ZMod 2} {U : Space M} {ω : LinearMap.BilinForm ℂ E} (X : FreeFields p U.va ω)

local notation "ε" => koszul p p

/-- The product `:q(u)' q(v):`. -/
private def derivNormal : E →ₗ[ℂ] E →ₗ[ℂ] M :=
  LinearMap.mk₂ ℂ (fun u v => mode (U.va.Y (X.q u)) (-2) (X.q v))
    (fun _ _ _ => by rw [map_add, map_add, mode_add, LinearMap.add_apply])
    (fun _ _ _ => by rw [map_smul, map_smul, mode_smul, LinearMap.smul_apply])
    (fun _ _ _ => by rw [map_add, map_add])
    (fun _ _ _ => by rw [map_smul, map_smul])

private theorem derivNormal_apply (u v : E) :
    X.derivNormal u v = mode (U.va.Y (X.q u)) (-2) (X.q v) := rfl

private theorem field_derivNormal (u v w : E) (n : ℤ) (hn : 0 ≤ n) :
    mode (U.va.Y (X.q u)) n (X.derivNormal v w) =
      if n = 0 then (ε * ω u w) • U.cov.T (X.q v) else if n = 1 then ω u v • X.q w else 0 := by
  rw [derivNormal_apply, X.field_comm, X.product u w n hn]
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left rfl, map_smul,
      ← translation_apply U.cov, smul_smul, add_zero]
  · rw [ite_eq_right h0, ite_eq_right h0, map_zero, smul_zero, zero_add]
    exact if_congr (by omega) rfl rfl

variable [FiniteDimensional ℂ E] (hω : ω.Nondegenerate)

/-- The stress tensor. -/
def stress : M := -(ε / 2) • DualPair.contract hω (Module.finBasis ℂ E) X.derivNormal

/-- The stress tensor in an arbitrary basis. -/
theorem stress_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ E) :
    X.stress hω = -(ε / 2) • ∑ i, mode (U.va.Y (X.q (ω.dualBasis hω b i))) (-2) (X.q (b i)) :=
  congrArg _ (DualPair.contract_eq hω _ b _)

theorem stress_even : X.stress hω ∈ U.va.parity 0 := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  have h := U.va.parity_mode _ (X.parity (ω.dualBasis hω (Module.finBasis ℂ E) i)) _
    (X.parity (Module.finBasis ℂ E i)) (-2)
  rwa [CharTwo.add_self_eq_zero] at h

theorem stress_weight : X.stress hω ∈ U.va.grading 2 := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  have h := U.va.grading_mode _ (X.weight (ω.dualBasis hω (Module.finBasis ℂ E) i)) _
    (X.weight (Module.finBasis ℂ E i)) (-2)
  rwa [show (1 / 2 : ℂ) + 1 / 2 - ((-2 : ℤ) : ℂ) - 1 = 2 by push_cast; ring] at h

/-- Contraction of a field with the stress tensor. -/
theorem field_stress (u : E) (n : ℤ) (hn : 0 ≤ n) :
    mode (U.va.Y (X.q u)) n (X.stress hω) =
      if n = 0 then (1 / 2 - 1 : ℂ) • U.cov.T (X.q u)
      else if n = 1 then (1 / 2 : ℂ) • X.q u else 0 := by
  have hε := koszul_mul_self p p
  rw [stress, map_smul, DualPair.contract, map_sum]
  simp only [X.field_derivNormal _ _ _ n hn]
  split
  · have h : ∑ i, (ε * ω u (Module.finBasis ℂ E i)) •
        U.cov.T (X.q (ω.dualBasis hω (Module.finBasis ℂ E) i)) = ε • U.cov.T (X.q u) := by
      conv_rhs => rw [← DualPair.expand_right hω (Module.finBasis ℂ E) u]
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [h, smul_smul]
    congr 1
    linear_combination (-(1 / 2) : ℂ) * hε
  · split
    · have h : ∑ i, ω u (ω.dualBasis hω (Module.finBasis ℂ E) i) •
          X.q (Module.finBasis ℂ E i) = -ε • X.q u := by
        conv_rhs => rw [← DualPair.expand_left hω (Module.finBasis ℂ E) u]
        simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, X.symm u]
      rw [h, smul_smul]
      congr 1
      linear_combination (1 / 2 : ℂ) * hε
    · rw [Finset.sum_const_zero, smul_zero]

/-- **The fields are primary of weight one half.** -/
theorem primary (u : E) : Primary U (X.stress hω) (1 / 2) (X.q u) :=
  .of_reverse (X.stress_even hω) (X.parity u)
    (by rw [X.field_stress hω u 0 le_rfl, ite_eq_left rfl])
    (by rw [X.field_stress hω u 1 zero_le_one, ite_eq_right one_ne_zero, ite_eq_left rfl])
    fun n hn => by
      rw [X.field_stress hω u n (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The contraction of `:q(u) q(v):` with the inverse form vanishes. -/
theorem contract_normal : DualPair.contract hω (Module.finBasis ℂ E) X.normal = 0 := by
  have hε := koszul_mul_self p p
  have h1 := DualPair.contract_flip hω (Module.finBasis ℂ E) (s := -ε) X.symm X.normal
  have h2 : X.normal.flip = ε • X.normal := LinearMap.ext₂ fun u v => X.normal_comm v u
  have h3 : DualPair.contract hω (Module.finBasis ℂ E) (ε • X.normal) =
      ε • DualPair.contract hω (Module.finBasis ℂ E) X.normal := by
    simp only [DualPair.contract, LinearMap.smul_apply, Finset.smul_sum]
  rw [h2, h3, neg_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_smul] at h1
  refine (smul_eq_zero.mp h1).resolve_left fun h => ?_
  have : ε = 0 := by linear_combination (1 / 2 : ℂ) * h
  rw [this, zero_mul] at hε
  exact zero_ne_one hε

/-- The second product of the stress tensor with `:q(u) q(v):` vanishes. -/
theorem stress_normal (u v : E) : mode (U.va.Y (X.stress hω)) 2 (X.normal u v) = 0 := by
  rw [X.normal_apply, (X.primary hω u).comm (X.stress_even hω) (X.parity u),
    (X.primary hω v).high 2 le_rfl, map_zero, zero_add]
  convert zero_smul ℂ _ using 2
  norm_num

/-- The second product of the stress tensor with a quadratic current vanishes. -/
theorem stress_quadratic (A : End ℂ E) :
    mode (U.va.Y (X.stress hω)) 2 (X.quadratic hω A) = 0 := by
  rw [X.quadratic_eq hω (Module.finBasis ℂ E), map_smul, map_sum]
  exact (congrArg _ (Finset.sum_eq_zero fun i _ => X.stress_normal hω _ _)).trans (smul_zero _)

/-- The second product of the stress tensor with every state of weight one vanishes. -/
theorem stress_weight_one (generated : X.Generates) {x : M} (hx : x ∈ U.va.grading 1) :
    mode (U.va.Y (X.stress hω)) 2 x = 0 := by
  refine (generated.weight_one.trans (Submodule.span_le
    (p := LinearMap.ker (mode (U.va.Y (X.stress hω)) 2)).mpr ?_)) hx
  rintro _ ⟨v, rfl⟩
  exact X.stress_normal hω v.1 v.2

/-- **The stress tensor of an algebra generated by free fields.** -/
def stressTensor (generated : X.Generates) :
    StressTensor U (-(ε / 2) * finrank ℂ E) :=
  .ofPrimary X.q (fun _ => 1 / 2) (fun _ => p) X.parity X.weight generated (X.stress hω)
    (X.stress_even hω) (X.stress_weight hω) (X.primary hω)
    (by
      change mode (U.va.Y (X.stress hω)) 2 (-(ε / 2) • ∑ i, X.derivNormal
        (ω.dualBasis hω (Module.finBasis ℂ E) i) (Module.finBasis ℂ E i)) = 0
      rw [map_smul, map_sum]
      refine (congrArg _ ((Finset.sum_congr rfl fun i _ => ?_).trans (X.contract_normal hω))).trans
        (smul_zero _)
      refine ((X.primary hω _).two_bilinear (X.primary hω _) (X.stress_even hω)
        (X.parity _)).trans ?_
      rw [mul_one_div_cancel two_ne_zero, one_smul]
      rfl)
    (by
      have h (i) : mode (U.va.Y (X.stress hω)) 3
          (X.derivNormal (ω.dualBasis hω (Module.finBasis ℂ E) i) (Module.finBasis ℂ E i)) =
            (1 / 2 : ℂ) • U.va.vacuum := by
        refine ((X.primary hω _).three_bilinear (X.primary hω _) (X.stress_even hω)
          (X.parity _)).trans ?_
        rw [X.product _ _ 0 le_rfl, ite_eq_left rfl, LinearMap.BilinForm.apply_dualBasis_left,
          ite_eq_left rfl, one_smul]
        congr 1
        norm_num
      change mode (U.va.Y (X.stress hω)) 3 (-(ε / 2) • ∑ i, X.derivNormal
        (ω.dualBasis hω (Module.finBasis ℂ E) i) (Module.finBasis ℂ E i)) = _
      rw [map_smul, map_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
      congr 1
      ring)

@[simp] theorem stressTensor_vector (generated : X.Generates) :
    (X.stressTensor hω generated).vector = X.stress hω := rfl

/-- **Quadratic currents are primary of weight one.** -/
theorem quadratic_primary (generated : X.Generates) (A : End ℂ E) :
    Primary U (X.stress hω) 1 (X.quadratic hω A) :=
  (X.stressTensor hω generated).primary_of_weight_one (X.quadratic_weight hω A)
    (X.stress_quadratic hω A)

end
end VOA.AffineGeneral.Gauging.FreeFields
