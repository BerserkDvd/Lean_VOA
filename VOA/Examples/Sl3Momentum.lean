/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3LevelOneCartan

/-!
# Momentum sectors at level one

Cartan primaries have energy given by the norm of their momentum.
At that energy the appropriate root modes are mutually inverse.
-/

namespace VOA.Sl3CubicCoset
open AffineGeneral AffineGeneral.VacuumCurrents AffineSl3
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  (V : VertexOperatorAlgebra M) (B : VacuumCurrents form 1 V.vacuum)

/-- Integral Cartan weights in simple-root coordinates. -/
def sectorSpace (a b d : ℤ) : Submodule ℂ M where
  carrier := {v | v ∈ V.grading d ∧ B.op 0 h1 v = (2 * (a : ℂ) - b) • v ∧
    B.op 0 h2 v = (2 * (b : ℂ) - a) • v}
  zero_mem' := ⟨(V.grading _).zero_mem, by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, h, k⟩ ⟨hv, p, q⟩
    exact ⟨Submodule.add_mem _ hu hv, by rw [map_add, h, p, smul_add],
      by rw [map_add, k, q, smul_add]⟩
  smul_mem' := by
    rintro c v ⟨hv, h, k⟩
    exact ⟨Submodule.smul_mem _ _ hv, by rw [map_smul, h, smul_comm],
      by rw [map_smul, k, smul_comm]⟩

instance sector_finite (a b d : ℤ) : FiniteDimensional ℂ (sectorSpace V B a b d) := by
  have : FiniteDimensional ℂ (V.grading d) := by
    rw [← V.toPreVertexAlgebra.gradingC_intCast]
    exact V.toPreVertexAlgebra.toSuper.finrank d
  exact Submodule.finiteDimensional_of_le (show sectorSpace V B a b d ≤ V.grading d
    from fun _ h => h.1)

structure CartanModel : Prop where
  real : Realized V.toPreVertexAlgebra.toSuper B
  one : WeightOne V B
  stress : V.conformalVector = cartanState B
  nonzero : V.vacuum ≠ 0

namespace CartanModel

variable {V B} (C : CartanModel V B) {a b d : ℤ} {v : M}
include C

theorem shift (x : Sl3) (n : ℤ) (h : v ∈ V.grading d) :
    B.op n x v ∈ V.grading (d - n) := by
  rw [← V.toPreVertexAlgebra.gradingC_intCast, Int.cast_sub]
  rw [← V.toPreVertexAlgebra.gradingC_intCast] at h
  exact current_shift V B C.real C.one n x d v h

theorem root_shift (x : Sl3) (n u w : ℤ)
    (hx : ⁅h1, x⁆ = (2 * (u : ℂ) - w) • x) (hy : ⁅h2, x⁆ = (2 * (w : ℂ) - u) • x)
    (h : v ∈ sectorSpace V B a b d) :
    B.op n x v ∈ sectorSpace V B (a+u) (b+w) (d-n) := by
  refine ⟨C.shift x n h.1, ?_, ?_⟩
  · rw [B.comm, h.2.1, hx]
    simp only [Int.cast_zero, zero_mul, ite_self, zero_smul, add_zero, zero_add,
      map_smul, LinearMap.smul_apply, Int.cast_add]
    module
  · rw [B.comm, h.2.2, hy]
    simp only [Int.cast_zero, zero_mul, ite_self, zero_smul, add_zero, zero_add,
      map_smul, LinearMap.smul_apply, Int.cast_add]
    module

theorem neutral_shift (x : Sl3) (n : ℤ) (hx : ⁅h1, x⁆ = 0) (hy : ⁅h2, x⁆ = 0)
    (h : v ∈ sectorSpace V B a b d) :
    B.op n x v ∈ sectorSpace V B a b (d-n) := by
  simpa only [add_zero] using C.root_shift x n 0 0 (by simp [hx]) (by simp [hy]) h

omit C in
theorem h12 : ⁅h1,h2⁆ = 0 := by simpa [generator, weight1] using h1_generator 7

omit C in
theorem h21 : ⁅h2,h1⁆ = 0 := by rw [← lie_skew, h12, neg_zero]

theorem below {d : ℤ} {v : M} (h : v ∈ sectorSpace V B a b d) (lt : d < energy a b) : v = 0 := by
  by_cases hd : d < 0
  · have hv := h.1
    rwa [V.positivity d hd, Submodule.mem_bot] at hv
  by_contra hv
  have ann : ∀ (x : Sl3), ⁅h1, x⁆ = 0 → ⁅h2, x⁆ = 0 → ∀ n : ℤ, 0 < n → B.op n x v = 0 := by
    intro x hx hy n hn
    exact below (C.neutral_shift x n hx hy h) (by omega)
  exact lt.ne (energy_of_primary V B C.real C.stress h.1 h.2.1 h.2.2
    (ann h1 (lie_self _) h21) (ann h2 h12 (lie_self _)) hv)
termination_by (d+1).toNat
decreasing_by omega


/-- Translate the ground space by one root. The two unwanted terms
in the affine commutator land two grades below the energy bound. -/
theorem ground_step (a b u w : ℤ) (x y : Sl3) (hq : energy u w = 1)
    (hx : ⁅h1, x⁆ = (2 * (u : ℂ) - w) • x) (hx' : ⁅h2, x⁆ = (2 * (w : ℂ) - u) • x)
    (hy : ⁅h1, y⁆ = (2 * (↑(-u : ℤ) : ℂ) - (↑(-w : ℤ) : ℂ)) • y)
    (hy' : ⁅h2, y⁆ = (2 * (↑(-w : ℤ) : ℂ) - (↑(-u : ℤ) : ℂ)) • y)
    (hxy : ⁅x, y⁆ = (u : ℂ) • h1 + (w : ℂ) • h2) (hp : form x y = 1) :
    Module.finrank ℂ (sectorSpace V B (a+u) (b+w) (energy (a+u) (b+w))) =
      Module.finrank ℂ (sectorSpace V B a b (energy a b)) := by
  let m := energy a b - energy (a+u) (b+w)
  let S := sectorSpace V B a b (energy a b)
  let T := sectorSpace V B (a+u) (b+w) (energy (a+u) (b+w))
  have fx (v : M) (h : v ∈ S) : B.op m x v ∈ T := by
    have e := C.root_shift x m u w hx hx' h
    rwa [show energy a b - m = energy (a+u) (b+w) by unfold m; omega] at e
  have fy (v : M) (h : v ∈ T) : B.op (-m) y v ∈ S := by
    have e := C.root_shift y (-m) (-u) (-w) hy hy' h
    rwa [add_neg_cancel_right, add_neg_cancel_right,
      show energy (a+u) (b+w) - -m = energy a b by unfold m; omega] at e
  have hc (z t l : ℤ) (v : M) (h : v ∈ sectorSpace V B z t l) :
      B.op m x (B.op (-m) y v) = B.op (-m) y (B.op m x v) +
        (↑(u * (2*z-t) + w * (2*t-z) + m) : ℂ) • v := by
    rw [B.comm, add_neg_cancel, hxy, hp, ite_eq_left rfl, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h.2.1, h.2.2]
    push_cast
    module
  let f : S →ₗ[ℂ] T := (B.op m x).restrict fx
  let g : T →ₗ[ℂ] S := (B.op (-m) y).restrict fy
  refine (LinearEquiv.ofLinearMap f g ?_ ?_).finrank_eq.symm
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change B.op m x (B.op (-m) y v.val) = v.val
    have hz := C.below (C.root_shift x m u w hx hx' v.property) (by
      dsimp [m, energy] at hq ⊢
      linarith only [hq])
    rw [hc _ _ _ _ v.property, hz, map_zero, zero_add,
      show u * (2*(a+u)-(b+w)) + w * (2*(b+w)-(a+u)) + m = 1 by
        dsimp [m, energy] at hq ⊢; linarith only [hq], Int.cast_one, one_smul]
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change B.op (-m) y (B.op m x v.val) = v.val
    have hz := C.below (C.root_shift y (-m) (-u) (-w) hy hy' v.property) (by
      dsimp [m, energy] at hq ⊢
      linarith only [hq])
    have e := hc _ _ _ _ v.property
    rw [hz, map_zero, show u * (2*a-b) + w * (2*b-a) + m = -1 by
        dsimp [m, energy] at hq ⊢; linarith only [hq], Int.cast_neg, Int.cast_one, neg_smul,
        one_smul, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e.symm


omit C in
private theorem period_one (f : ℤ → ℕ) (h : ∀ t, f (t + 1) = f t) (z : ℤ) : f z = f 0 := by
  induction z using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (h _).trans ih
  | pred i ih => rw [← h (-↑i - 1), sub_add_cancel, ih]

/-- Each ground space has the same dimension as the vacuum line. -/
theorem ground (a b : ℤ) :
    Module.finrank ℂ (sectorSpace V B a b (energy a b)) = 1 := by
  let f (r t : ℤ) := Module.finrank ℂ (sectorSpace V B r t (energy r t))
  have e (r t : ℤ) : f (r+1) t = f r t := by
    have h : f (r+1) (t+0) = f r t := C.ground_step r t 1 0 e1 f1 (by decide)
      (by simpa [weight1, generator] using h1_generator 0)
      (by simpa [weight2, generator] using h2_generator 0)
      (by simpa [weight1, generator] using h1_generator 3)
      (by simpa [weight2, generator] using h2_generator 3)
      (by simp [e1_f1]) root_pairings.1
    rwa [add_zero] at h
  have e' (r t : ℤ) : f r (t + 1) = f r t := by
    have h : f (r+0) (t + 1) = f r t := C.ground_step r t 0 1 e2 f2 (by decide)
      (by simpa [weight1, generator] using h1_generator 1)
      (by simpa [weight2, generator] using h2_generator 1)
      (by simpa [weight1, generator] using h1_generator 4)
      (by simpa [weight2, generator] using h2_generator 4)
      (by simp [e2_f2]) root_pairings.2.1
    rwa [add_zero] at h
  have h : sectorSpace V B 0 0 (energy 0 0) = ℂ ∙ V.vacuum := by
    apply le_antisymm
    · intro v hv
      rw [← V.vacuum_grade]
      exact hv.1
    · refine Submodule.span_le.mpr ?_
      rintro _ (rfl : _ = V.vacuum)
      refine ⟨?_, by simp [B.vacuum 0 le_rfl], by simp [B.vacuum 0 le_rfl]⟩
      rw [show energy 0 0 = 0 by decide, V.vacuum_grade]
      exact Submodule.mem_span_singleton_self _
  change f a b = 1
  rw [period_one (fun r => f r b) (fun r => e r b) a, period_one (f 0) (e' 0) b]
  unfold f
  rw [h, finrank_span_singleton C.nonzero]

end CartanModel
end
end VOA.Sl3CubicCoset
