/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.RegularSpecialization
import VOA.Examples.ProjectedCurrents
import VOA.Examples.MatrixEndpointStress

/-!
# Specializing projected products at inverse level zero

The left VOA may vary with the level. For a homogeneous diagonal invariant,
regularity of the projected input implies regularity after insertion of a
contracted matrix coefficient. Only the degree-zero term on the left survives.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection VacuumMoments
open Module (End)
open scoped TensorProduct
noncomputable section

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "M" => Matrix ι ι ℂ
local notation "N" => (Fintype.card ι : ℂ)

variable {k : L → ℂ} (hk : ∀ p, Regular ι (k p))
local notation "t" => (fun p => (k p)⁻¹)

include hk in
omit [Nonempty ι] [DecidableEq ι] in
private theorem inverse_factors (s : ℕ) (hs : 0 < s) :
    Specializes t (fun p => ((s:ℂ)*(k p + N))⁻¹) 0 ∧
    Specializes t (fun p => ((s:ℂ)*(k p + N) - N)⁻¹) 0 := by
  have nz : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h := Specializes.affine_inverse k (fun p => regular_level (hk p)) s
  constructor
  · simpa only [mul_add] using h (s*N) nz
      (fun p => by rw [← mul_add]; exact (hk p s hs).1)
  · simpa only [mul_add, ← add_sub_assoc] using h (s*N-N) nz
      (fun p => by rw [← add_sub_assoc, ← mul_add]; exact (hk p s hs).2)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  {V : L → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  (Z : ∀ p, VertexOperatorAlgebra (V p)) (W : VertexOperatorAlgebra U)
  (hv : ∀ p, (Z p).vacuum ≠ 0)
  (A : ∀ p, VacuumCurrents (form ι) (k p) (Z p).vacuum)
  {l : ℂ} (B : VacuumCurrents (form ι) l W.vacuum)
  (hr : ∀ p, Realized (Z p).toPreVertexAlgebra.toSuper (A p))
  (ho : ∀ p, WeightOne (Z p) (A p))
  (x : ∀ p, V p ⊗[ℂ] U) {d : ℕ} (hx : ∀ p, x p ∈ ((A p).tensor B).invariants)
  (hd : ∀ p, x p ∈ ((Z p).tensor W).grading d) (y : U)
  (hy : ∀ f : U →ₗ[ℂ] ℂ,
    Specializes (fun p => (k p)⁻¹) (fun p => f (project (bra (Z p) (hv p)) (x p))) (f y))

include hk hr ho hx hd hy

/-- Positive left degrees contribute only terms divisible by inverse level. -/
theorem sample_lift (b : U) (m : ℤ) (Q : End ℂ U) (f : U →ₗ[ℂ] ℂ) (s : ℕ) (X : M) :
    Specializes t
      (fun p => f (sample (Z p) W (hv p) (x p) b m Q (lift (A p) s X)))
      (if s = 0 then Matrix.trace X * f (W.smul b m (Q y)) else 0) := by
  induction s using Nat.strong_induction_on generalizing m Q X with
  | h s ih =>
  cases s with
  | zero =>
    simp only [lift_zero, map_smul, sample_vacuum, smul_eq_mul, ite_true]
    exact (Specializes.const _ _).mul (hy (f ∘ₗ mode (W.Y b) m ∘ₗ Q))
  | succ s =>
    let R (p : L) := ∑ r ∈ Finset.range (s+1), step (A p) (r+1) (lift (A p) (s-r))
    let g (p : L) := f ∘ₗ sample (Z p) W (hv p) (x p) b m Q
    have aux (Y : M) : ∃ c, Specializes t (fun p => g p (R p Y)) c := by
      simp only [g, R, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, step_apply]
      apply Specializes.sum_exists
      intro r _
      apply Specializes.sum_exists
      intro q _
      simp_rw [fun p => sample_creation (Z p) W (hv p) (x p) b m Q (A p) B (hr p) (ho p)
        (hx p) (hd p) (proj (unit q)) (by omega : -((r+1:ℕ):ℤ) < 0)]
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Specializes.sum_exists
      intro i _
      exact ⟨_, (Specializes.const _ _).mul ((Specializes.const _ _).mul
        (ih (s-r) (by omega) _ _ _))⟩
    obtain ⟨a,ha⟩ := aux X
    obtain ⟨c,hc⟩ := aux 1
    obtain ⟨hz,hn⟩ := inverse_factors hk (s+1) (by omega)
    have h := (hn.mul (ha.sub ((hz.mul (Specializes.const _ (Matrix.trace X))).mul hc))).neg
    simp only [zero_mul, sub_zero, neg_zero] at h
    let z (p : L) := ((s+1:ℕ):ℂ) * (k p + N)
    have eq (p : L) : lift (A p) (s+1) X =
        -(R p ((z p-N)⁻¹ • (X - ((z p)⁻¹ * Matrix.trace X) • (1:M)))) := by
      rw [lift]
      rfl
    simp only [eq, Nat.succ_ne_zero, ite_false, map_neg, map_smul, map_sub, smul_eq_mul]
    exact h

/-- The limit rule holds for all modes and any fixed right matrix family. -/
theorem coefficient_specializes (F : ℕ → M →ₗ[ℂ] U) (s : ℕ) (m : ℤ) (f : U →ₗ[ℂ] ℂ) :
    Specializes t (fun p => f (project (bra (Z p) (hv p))
      (((Z p).tensor W).smul (coefficient (A p) F s) m (x p))))
      (f (W.smul (N⁻¹ • F s 1) m y)) := by
  let g (p : L) : V p ⊗[ℂ] U →ₗ[ℂ] ℂ :=
    { toFun := fun v => f (project (bra (Z p) (hv p)) (((Z p).tensor W).smul v m (x p)))
      map_add' := by intros; rw [PreVertexAlgebra.smul_add_left, map_add, map_add]
      map_smul' := by intros; rw [PreVertexAlgebra.smul_smul_left, map_smul, map_smul,
        RingHom.id_apply] }
  let H : U →ₗ[ℂ] ℂ :=
    { toFun := fun u => f (W.smul u m y)
      map_add' := by intros; rw [PreVertexAlgebra.smul_add_left, map_add]
      map_smul' := by intros; rw [PreVertexAlgebra.smul_smul_left, map_smul, RingHom.id_apply] }
  let v (r : ℕ) (q : ι × ι) :=
    if r = 0 then Matrix.trace (unit q) * H (F (s-r) (unit q.swap)) else 0
  have lim (r : ℕ) (q : ι × ι) : Specializes t
      (fun p => g p (lift (A p) r (unit q) ⊗ₜ[ℂ] F (s-r) (unit q.swap))) (v r q) := by
    have e := sample_lift hk Z W hv A B hr ho x hx hd y hy (F (s-r) (unit q.swap))
      m LinearMap.id f r (unit q)
    simp only [sample, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_id,
      LinearMap.id_apply] at e
    exact e
  have hsum : (∑ r ∈ Finset.range (s+1), ∑ q, v r q) = H (F s 1) := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ s))]
    · have e := congrArg (H ∘ₗ F s) (expand_dual (1:M))
      simpa only [v, ite_true, Nat.sub_zero, LinearMap.comp_apply, map_sum, map_smul,
        smul_eq_mul, one_mul] using e
    · intro r _ hr'
      simp [v, hr']
  change Specializes t (fun p => g p (coefficient (A p) F s)) (H (N⁻¹ • F s 1))
  simp only [coefficient, pair, map_smul, map_sum, smul_eq_mul]
  rw [← hsum]
  exact (Specializes.const _ _).mul (Specializes.sum _ fun r _ =>
    Specializes.sum _ fun q _ => lim r q)


end
end VOA.AffineGeneral.MatrixCurrent
