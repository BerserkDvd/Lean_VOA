/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import VOA.SphereCorrelators.ConformalWard
import VOA.SphereCorrelators.Evaluation

/-!
# Möbius covariance

The conformal Ward identities integrate to the transformation law of correlation functions under
Möbius transformations.  For quasi-primary insertions `v_i` of weights `h_i ∈ ½ℤ`,

  `⟨v₀(w₀) v₁(w₁) ⋯⟩ = ∏_i (c z_i + d)^(2 h_i) ⟨v₀(z₀) v₁(z₁) ⋯⟩`,
  `w_i = (a z_i + b) / (c z_i + d)`,  `a d - b c = 1`,

at all configurations `z` such that no `w_i` is infinite.

The Ward identities say that the quotient of the two sides is constant along a path of matrices.
The straight path from the identity matrix to `(a, b; c, d)` has a complex parameter, and the
transformation is defined at all but finitely many of its values.  The complement of a finite set in
`ℂ` is connected.

## Main declarations

* `MvRat.hasDerivAt_eval` — the chain rule for the value of a rational function along a curve of
  configurations.
* `MvRat.eval_mobius` — the transformation law for any element of `ConfRing n` that satisfies the
  three Ward identities.
* `sphereCorr_mobius` — **Möbius covariance of correlation functions.**

## References

* A. Belavin, A. Polyakov, A. Zamolodchikov, *Infinite conformal symmetry in two-dimensional
  quantum field theory*, Nucl. Phys. B241 (1984).
-/

namespace VOA.SphereCorrelators

open Filter Topology

variable {n : ℕ}

/-! ## The chain rule -/

/-- **The chain rule** for the value of a rational function along a curve of configurations. -/
theorem MvRat.hasDerivAt_eval {F : MvRat n} (hF : F ∈ ConfRing n) {w : ℂ → Fin n → ℂ}
    {w' : Fin n → ℂ} {t : ℂ} (hw : ∀ i, HasDerivAt (fun s => w s i) (w' i) t)
    (ht : Function.Injective (w t)) :
    HasDerivAt (fun s => MvRat.eval (w s) F) (∑ i, w' i * MvRat.eval (w t) (pderivRat i F)) t := by
  -- The points remain distinct near `t`.
  have hd : ∀ᶠ s in 𝓝 t, Function.Injective (w s) := by
    have h : ∀ᶠ s in 𝓝 t, ∀ i j, i ≠ j → w s i ≠ w s j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun s h => absurd hij h
      · exact (((hw i).sub (hw j)).continuousAt.eventually_ne
          (sub_ne_zero.mpr fun h => hij (ht h))).mono fun s hs _ => sub_ne_zero.mp hs
    exact h.mono fun s hs i j => not_imp_not.mp (hs i j)
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · refine ((hw i).congr_of_eventuallyEq
        (.of_forall fun s => MvRat.eval_zVar (w s) i)).congr_deriv ?_
      have hk (k) : MvRat.eval (w t) (pderivRat k (zVar n i)) = if i = k then 1 else 0 := by
        rw [← MvRat.eval_algebraMap (w t) (if i = k then 1 else 0), pderivRat_zVar,
          apply_ite (algebraMap ℂ _), map_one, map_zero]
      simp only [hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · have h0 : w t i - w t j ≠ 0 := sub_ne_zero.mpr fun h => hij (ht h)
      have he (s) (hs : Function.Injective (w s)) :
          MvRat.eval (w s) (zDiff n i j)⁻¹ = (w s i - w s j)⁻¹ := by
        simpa [zPole] using MvRat.eval_zPole (z := w s) (fun h => hij (hs h)) 0
      refine ((((hw i).sub (hw j)).inv h0).congr_of_eventuallyEq
        (hd.mono fun s hs => he s hs)).congr_deriv ?_
      have hk (k) : MvRat.eval (w t) (pderivRat k (zDiff n i j)⁻¹) =
          ((if j = k then 1 else 0) - if i = k then 1 else 0) * (w t i - w t j)⁻¹ ^ 2 := by
        have h : pderivRat k (zDiff n i j)⁻¹ = algebraMap ℂ (MvRat n)
            ((if j = k then 1 else 0) - if i = k then 1 else 0) * zPole n i j 1 := by
          rw [Derivation.leibniz_inv, pderivRat_zDiff, zPole, map_sub, apply_ite (algebraMap ℂ _),
            apply_ite (algebraMap ℂ _), map_one, map_zero, smul_eq_mul]
          ring
        rw [h, MvRat.eval_mul ht (Subalgebra.algebraMap_mem _ _) (zPole_mem_confRing hij 1),
          MvRat.eval_algebraMap, MvRat.eval_zPole (sub_ne_zero.mp h0)]
      change -(w' i - w' j) / (w t i - w t j) ^ 2 = _
      simp only [hk, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [div_eq_mul_inv, ← inv_pow]
      ring
  | algebraMap c =>
    refine ((hasDerivAt_const t c).congr_of_eventuallyEq
      (.of_forall fun s => MvRat.eval_algebraMap (w s) c)).congr_deriv
        (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [Derivation.map_algebraMap, ← map_zero (algebraMap ℂ (MvRat n)), MvRat.eval_algebraMap,
      mul_zero]
  | add F G hF hG iF iG =>
    refine ((iF.add iG).congr_of_eventuallyEq
      (hd.mono fun s hs => MvRat.eval_add hs hF hG)).congr_deriv ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, MvRat.eval_add ht (pderivRat_mem_confRing i hF) (pderivRat_mem_confRing i hG),
      mul_add]
  | mul F G hF hG iF iG =>
    refine ((iF.mul iG).congr_of_eventuallyEq
      (hd.mono fun s hs => MvRat.eval_mul hs hF hG)).congr_deriv ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := pderivRat_mem_confRing i hF
    have h2 := pderivRat_mem_confRing i hG
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      MvRat.eval_add ht (Subalgebra.mul_mem _ hF h2) (Subalgebra.mul_mem _ hG h1),
      MvRat.eval_mul ht hF h2, MvRat.eval_mul ht hG h1]
    ring

/-- The logarithmic derivative of a power. -/
private theorem hasDerivAt_zpow_log {f : ℂ → ℂ} {r t : ℂ} (hf : HasDerivAt f (r * f t) t)
    (h0 : f t ≠ 0) (k : ℤ) : HasDerivAt (fun s => f s ^ k) (k * r * f t ^ k) t := by
  refine ((hasDerivAt_zpow k (f t) (.inl h0)).comp t hf).congr_deriv ?_
  rw [zpow_sub_one₀ h0]
  field_simp

/-- The logarithmic derivative of a product. -/
private theorem hasDerivAt_prod_log {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {r : ι → ℂ} {t : ℂ}
    (hf : ∀ i, HasDerivAt (f i) (r i * f i t) t) :
    HasDerivAt (fun u => ∏ i ∈ s, f i u) ((∑ i ∈ s, r i) * ∏ i ∈ s, f i t) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ((hf i).mul ih).congr_deriv (by ring)

/-! ## Integration of the Ward identities -/

private theorem finite_zeros (α β : ℂ) : {t : ℂ | 1 + α * t + β * t ^ 2 = 0}.Finite := by
  have hp : (1 + .C α * .X + .C β * .X ^ 2 : Polynomial ℂ) ≠ 0 := fun h => by
    simpa using congrArg (Polynomial.eval 0) h
  exact (Polynomial.finite_setOfPred_isRoot hp).subset fun t ht => by
    simpa [Polynomial.IsRoot] using ht

/-- The values of the three Ward identities at a configuration of points. -/
private theorem ward_eval {F : MvRat n} (hF : F ∈ ConfRing n) {h : Fin n → ℂ}
    (h0 : ∑ i, pderivRat i F = 0) (h1 : ∑ i, (zVar n i * pderivRat i F + h i • F) = 0)
    (h2 : ∑ i, (zVar n i ^ 2 * pderivRat i F + (2 * h i) • (zVar n i * F)) = 0)
    {x : Fin n → ℂ} (hx : Function.Injective x) :
    ∑ i, MvRat.eval x (pderivRat i F) = 0 ∧
      ∑ i, x i * MvRat.eval x (pderivRat i F) = -((∑ i, h i) * MvRat.eval x F) ∧
      ∑ i, x i ^ 2 * MvRat.eval x (pderivRat i F) =
        -((∑ i, 2 * h i * x i) * MvRat.eval x F) := by
  have hd (i) := pderivRat_mem_confRing i hF
  have hv (i) := zVar_mem_confRing n i
  have hv2 (i) := Subalgebra.pow_mem _ (hv i) 2
  have ev0 : MvRat.eval x (0 : MvRat n) = 0 := by simpa using MvRat.eval_algebraMap x 0
  have e1 (i) : MvRat.eval x (zVar n i * pderivRat i F + h i • F) =
      x i * MvRat.eval x (pderivRat i F) + h i * MvRat.eval x F := by
    rw [MvRat.eval_add hx (Subalgebra.mul_mem _ (hv i) (hd i)) (Subalgebra.smul_mem _ hF (h i)),
      MvRat.eval_mul hx (hv i) (hd i), MvRat.eval_smul hx (h i) hF, MvRat.eval_zVar]
  have e2 (i) : MvRat.eval x (zVar n i ^ 2 * pderivRat i F + (2 * h i) • (zVar n i * F)) =
      x i ^ 2 * MvRat.eval x (pderivRat i F) + 2 * h i * x i * MvRat.eval x F := by
    rw [MvRat.eval_add hx (Subalgebra.mul_mem _ (hv2 i) (hd i))
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (hv i) hF) _), MvRat.eval_mul hx (hv2 i) (hd i),
      MvRat.eval_smul hx _ (Subalgebra.mul_mem _ (hv i) hF), MvRat.eval_mul hx (hv i) hF,
      MvRat.eval_zVar_pow, MvRat.eval_zVar, mul_assoc (2 * h i)]
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (MvRat.eval x) h0
    rwa [MvRat.eval_sum _ hx hd, ev0] at this
  · have := congrArg (MvRat.eval x) h1
    rw [MvRat.eval_sum _ hx fun i => Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hv i) (hd i))
      (Subalgebra.smul_mem _ hF _), ev0, Finset.sum_congr rfl fun i _ => e1 i,
      Finset.sum_add_distrib, ← Finset.sum_mul] at this
    linear_combination this
  · have := congrArg (MvRat.eval x) h2
    rw [MvRat.eval_sum _ hx fun i => Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hv2 i) (hd i))
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (hv i) hF) _), ev0,
      Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_add_distrib, ← Finset.sum_mul] at this
    linear_combination this

/-- **Integration of the conformal Ward identities**: a function that satisfies the Ward identities
of `L₋₁`, `L₀` and `L₁` with the weights `h_i ∈ ½ℤ`, `∑ h_i ∈ ℤ`, transforms under Möbius
transformations with the factors `(c z_i + d)^(2 h_i)`. -/
theorem MvRat.eval_mobius {F : MvRat n} (hF : F ∈ ConfRing n) {h : Fin n → ℂ} {m : Fin n → ℤ}
    (hm : ∀ i, 2 * h i = m i) {e : ℤ} (he : ∑ i, h i = e) (h0 : ∑ i, pderivRat i F = 0)
    (h1 : ∑ i, (zVar n i * pderivRat i F + h i • F) = 0)
    (h2 : ∑ i, (zVar n i ^ 2 * pderivRat i F + (2 * h i) • (zVar n i * F)) = 0)
    {a b c d : ℂ} (hdet : a * d - b * c = 1) {z : Fin n → ℂ} (hz : Function.Injective z)
    (hcz : ∀ i, c * z i + d ≠ 0) :
    MvRat.eval (fun i => (a * z i + b) / (c * z i + d)) F =
      (∏ i, (c * z i + d) ^ m i) * MvRat.eval z F := by
  -- The straight path from the identity matrix to `(a, b; c, d)`, with the determinant `δ`.
  let A : ℂ → ℂ := fun t => 1 + t * (a - 1)
  let B : ℂ → ℂ := fun t => t * b
  let C : ℂ → ℂ := fun t => t * c
  let D : ℂ → ℂ := fun t => 1 + t * (d - 1)
  let δ : ℂ → ℂ := fun t => A t * D t - B t * C t
  let q : Fin n → ℂ → ℂ := fun i t => C t * z i + D t
  let w : ℂ → Fin n → ℂ := fun t i => (A t * z i + B t) / q i t
  have hA (t) : HasDerivAt A (a - 1) t :=
    (((hasDerivAt_id t).mul_const (a - 1)).const_add 1).congr_deriv (one_mul _)
  have hB (t) : HasDerivAt B b t := ((hasDerivAt_id t).mul_const b).congr_deriv (one_mul _)
  have hC (t) : HasDerivAt C c t := ((hasDerivAt_id t).mul_const c).congr_deriv (one_mul _)
  have hD (t) : HasDerivAt D (d - 1) t :=
    (((hasDerivAt_id t).mul_const (d - 1)).const_add 1).congr_deriv (one_mul _)
  -- The transformation is defined at all points outside a finite set of parameters.
  let S : Set ℂ := {t | δ t ≠ 0 ∧ ∀ i, q i t ≠ 0}
  have hS : Sᶜ.Finite := by
    refine ((finite_zeros (a - 1 + (d - 1)) ((a - 1) * (d - 1) - b * c)).union
      (Set.finite_iUnion fun i => finite_zeros (c * z i + (d - 1)) 0)).subset fun t ht => ?_
    by_contra h
    rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h
    exact ht ⟨fun h0 => h.1 (.trans (by simp only [δ, A, B, C, D]; ring) h0),
      fun i h0 => h.2 i (.trans (by simp only [q, C, D]; ring) h0)⟩
  -- By the Ward identities, this function has the derivative zero.
  let G : ℂ → ℂ := fun t => δ t ^ e * (∏ i, q i t ^ (-m i)) * MvRat.eval (w t) F
  have hG {t} (ht : t ∈ S) : HasDerivAt G 0 t := by
    obtain ⟨hδ, hq⟩ := ht
    -- The logarithmic derivative `(α, β; γ, ε)` of the path.
    obtain ⟨α, β, γ, ε, ra, rb, rc, rd⟩ : ∃ α β γ ε : ℂ, a - 1 = α * A t + β * C t ∧
        b = α * B t + β * D t ∧ c = γ * A t + ε * C t ∧ d - 1 = γ * B t + ε * D t := by
      refine ⟨((a - 1) * D t - b * C t) / δ t, (b * A t - (a - 1) * B t) / δ t,
        (c * D t - (d - 1) * C t) / δ t, ((d - 1) * A t - c * B t) / δ t, ?_, ?_, ?_, ?_⟩ <;>
      · field_simp
        simp only [δ]
        ring
    have hw (i) : w t i * q i t = A t * z i + B t := div_mul_cancel₀ _ (hq i)
    have hδ' : HasDerivAt δ ((α + ε) * δ t) t :=
      (((hA t).mul (hD t)).sub ((hB t).mul (hC t))).congr_deriv <| by
        linear_combination D t * ra - C t * rb - B t * rc + A t * rd
    have hq' (i) : HasDerivAt (q i) ((γ * w t i + ε) * q i t) t :=
      (((hC t).mul_const (z i)).add (hD t)).congr_deriv <| by
        linear_combination z i * rc + rd - γ * hw i
    have hw' (i) : HasDerivAt (fun s => w s i) (β + (α - ε) * w t i - γ * w t i ^ 2) t :=
      ((((hA t).mul_const (z i)).add (hB t)).div (hq' i) (hq i)).congr_deriv <| by
        rw [div_eq_iff (pow_ne_zero 2 (hq i)), Pi.add_apply]
        linear_combination q i t * (z i * ra + rb) + (γ * w t i + ε - α) * q i t * hw i
    have hinj : Function.Injective (w t) := fun i j hij => by
      have h : (A t * z i + B t) * q j t = (A t * z j + B t) * q i t :=
        (div_eq_div_iff (hq i) (hq j)).mp hij
      have : δ t * (z i - z j) = 0 := by linear_combination h
      exact hz (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hδ))
    obtain ⟨e0, e1, e2⟩ := ward_eval hF h0 h1 h2 hinj
    have s1 : ∑ i, (β + (α - ε) * w t i - γ * w t i ^ 2) * MvRat.eval (w t) (pderivRat i F) =
        (γ * (∑ i, 2 * h i * w t i) - (α - ε) * e) * MvRat.eval (w t) F := by
      rw [Finset.sum_congr rfl fun i _ => show _ = β * MvRat.eval (w t) (pderivRat i F) +
          (α - ε) * (w t i * MvRat.eval (w t) (pderivRat i F)) -
          γ * (w t i ^ 2 * MvRat.eval (w t) (pderivRat i F)) by ring,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, e0, e1, e2, he]
      ring
    have s2 : ∑ i, ((-m i : ℤ) : ℂ) * (γ * w t i + ε) =
        -(γ * ∑ i, 2 * h i * w t i) - 2 * ε * e := by
      rw [← he, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_neg, ← hm]
      ring
    refine (((hasDerivAt_zpow_log hδ' hδ e).mul (hasDerivAt_prod_log Finset.univ fun i =>
      hasDerivAt_zpow_log (hq' i) (hq i) (-m i))).mul
        (MvRat.hasDerivAt_eval hF hw' hinj)).congr_deriv ?_
    rw [s1, s2, Pi.mul_apply]
    ring
  -- Hence it has the same value at the two ends of the path.
  have mem_zero : (0 : ℂ) ∈ S := by simp [S, δ, q, A, B, C, D]
  have mem_one : (1 : ℂ) ∈ S := by simp [S, δ, q, A, B, C, D, hdet, hcz]
  have key : G 0 = G 1 := by
    refine IsOpen.is_const_of_deriv_eq_zero (s := S) ?_ ?_
      (fun t ht => (hG ht).differentiableAt.differentiableWithinAt) (fun t ht => (hG ht).deriv)
      mem_zero mem_one
    · exact compl_compl S ▸ hS.isClosed.isOpen_compl
    · exact compl_compl S ▸ (hS.countable.isPathConnected_compl_of_one_lt_rank
        (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isConnected.isPreconnected
  have g0 : G 0 = MvRat.eval z F := by simp [G, δ, q, w, A, B, C, D]
  have g1 : G 1 = (∏ i, (c * z i + d) ^ (-m i)) *
      MvRat.eval (fun i => (a * z i + b) / (c * z i + d)) F := by
    simp [G, δ, q, w, A, B, C, D, hdet]
  rw [← g0, key, g1, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  exact fun i _ => by rw [← zpow_add₀ (hcz i), add_neg_cancel, zpow_zero]

/-! ## Correlation functions -/

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱}

/-- **Möbius covariance of correlation functions** of quasi-primary states `v_i` of weights
`h_i ∈ ½ℤ`: under `z ↦ (a z + b) / (c z + d)` with `a d - b c = 1` they transform with the factors
`(c z_i + d)^(2 h_i)`. -/
theorem sphereCorr_mobius (ω : MobiusVacuumFunctional V) {h : Fin n → ℂ} {m : Fin n → ℤ}
    (hm : ∀ i, 2 * h i = m i) {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ V.grading (h i))
    (hqp : ∀ i, V.L 1 (v i) = 0) {a b c d : ℂ} (hdet : a * d - b * c = 1) {z : Fin n → ℂ}
    (hz : Function.Injective z) (hcz : ∀ i, c * z i + d ≠ 0) :
    MvRat.eval (fun i => (a * z i + b) / (c * z i + d)) (sphereCorr ω.toVacuumFunctional n v) =
      (∏ i, (c * z i + d) ^ m i) * MvRat.eval z (sphereCorr ω.toVacuumFunctional n v) := by
  by_cases h0 : sphereCorr ω.toVacuumFunctional n v = 0
  · have ev0 (x : Fin n → ℂ) : MvRat.eval x (0 : MvRat n) = 0 := by
      simpa using MvRat.eval_algebraMap x 0
    rw [h0, ev0, ev0, mul_zero]
  · obtain ⟨e, he⟩ := exists_int_of_sphereCorr_ne_zero _ ω.map_of_mem_ne hv h0
    exact MvRat.eval_mobius (sphereCorr_mem_confRing _ n v) hm he (sphereCorr_sum_pderiv _ v)
      (sphereCorr_dilation_homog _ ω.map_of_mem_ne hv)
      (sphereCorr_specialConformal_quasiPrimary ω hv hqp) hdet hz hcz

end VOA.SphereCorrelators
