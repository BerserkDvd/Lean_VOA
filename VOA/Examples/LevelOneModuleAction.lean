/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LevelOneExtremal
import VOA.Examples.LevelOneModules
import VOA.Examples.MatrixHighest

/-!
# Polynomials in the relative bosons on a level-one module

Let `W` be a vertex operator algebra with currents of `𝔰𝔩_N` at level one (`CartanModel`), let `M_w`
be the spectral flow of `W` by a weight `w` (`Examples.LevelOneModules`), and let `v` be an extremal
vector of `W` of weight `u`; as a vector of `M_w` it has the weight `u + w`
(`Extremal.flow_axis_zero`).  This file prepares the comparison of the action of the polynomials in
the relative bosons on the vacuum, in the bosons tensored with the extension `W ⋉ M_w`, on the
polynomials in the relative bosons on `1 ⊗ v` with a Fock module of `W_N`
(`Examples.LevelOneFockAction`).

* The pairs of states with the same modes, on a module and in a vertex algebra, are closed under the
  products `u₍₋ⱼ₋₁₎v` (`WeakModule.IntertwinedBy.creation`), so that it is enough to compare the
  currents (`MatrixCurrent.fock_mode_of_currents`).
* The polynomials in the relative bosons are the same on `M_w` and on `W` (`relOp_flowCur`), and the
  zero modes of the diagonal Cartan currents are shifted (`dgOp_flowCur`).

## Main declarations

* `WeakModule.IntertwinedBy`, `IntertwinedBy.normal`, `IntertwinedBy.T`,
  **`IntertwinedBy.creation`**.
* **`MatrixCurrent.fock_mode_of_currents`**.
* `MatrixCurrent.relOp_flowCur`, `dgOp_flowCur`, `extVac`, `extVec`.
-/

namespace VOA

open Module (End)
open Finset (range)
open scoped TensorProduct

universe u v

/-! ## §1  Pairs of states with the same modes -/

namespace WeakModule

open Sl2SemiInfinite

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}
  {M : Type v} [AddCommGroup M] [Module ℂ M] {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- A state `u` acting on a module and a state `a` of a super vertex algebra **have the same modes**
along a linear map `g`. -/
def IntertwinedBy (A : WeakModule W M) (U : SuperVertexAlgebra X) (g : M →ₗ[ℂ] X) (u : 𝒱) (a : X) :
    Prop :=
  ∀ (m : ℤ) (x : M), g (mode (A.YM u) m x) = mode (U.Y a) m (g x)

variable {A : WeakModule W M} {U : SuperVertexAlgebra X} {g : M →ₗ[ℂ] X} {u v : 𝒱} {a b : X}

/-- The normally ordered products of two pairs with the same modes have the same modes. -/
theorem IntertwinedBy.normal (H : TranslationCovariant U) (he : ∀ x, x ∈ U.parity 0)
    (h : IntertwinedBy A U g u a) (h' : IntertwinedBy A U g v b) :
    IntertwinedBy A U g (mode (W.Y u) (-1) v) (mode (U.Y a) (-1) b) := by
  intro m x
  obtain ⟨P, hP⟩ := A.exists_nat_bound u x
  obtain ⟨Q, hQ⟩ := A.exists_nat_bound v x
  set K : ℕ := P + Q + m.natAbs with hK
  rw [A.product_mode_of_bound u v x (-1) m K (fun i hi => hQ _ (by omega))
      (fun i hi => hP _ (by omega)),
    NPCalc.nprod_apply H (he a) (he b) m (g x) K K
      (fun j hj => by rw [← h', hQ _ (by omega), map_zero])
      (fun j hj => by rw [← h, hP _ (by omega), map_zero]), map_sum, koszul_zero_left, one_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h9 : (-1 : ℂ) ^ i * cbz (-1) i = 1 := by
    have h3 := LiOp.cbz_neg_succ 0 i
    rw [Nat.cast_zero, neg_zero, zero_sub, add_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one] at h3
    rw [h3, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h10 : negOnePow (-1) = -1 := by
    rw [show (-1 : ℤ) = 0 - 1 by ring, negOnePow_pred, show negOnePow 0 = 1 by simp [negOnePow]]
  rw [h9, one_smul, h10, neg_one_smul, sub_neg_eq_add, map_add, h, h', h', h,
    show (-1 : ℤ) + m - i = m - 1 - i by ring]

/-- The translates of a pair with the same modes have the same modes. -/
theorem IntertwinedBy.T (H : TranslationCovariant U) (h : IntertwinedBy A U g u a) :
    IntertwinedBy A U g (W.L (-1) u) (H.T a) := by
  intro m x
  rw [A.mode_T, map_smul, h, NPCalc.mode_Y_T, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg]

theorem IntertwinedBy.smul (c : ℂ) (h : IntertwinedBy A U g u a) :
    IntertwinedBy A U g (c • u) (c • a) := by
  intro m x
  rw [map_smul, mode_smul, LinearMap.smul_apply, map_smul, h, map_smul, mode_smul,
    LinearMap.smul_apply]

/-- **The products `u₍₋ⱼ₋₁₎v` of two pairs with the same modes have the same modes.** -/
theorem IntertwinedBy.creation (H : TranslationCovariant U) (he : ∀ x, x ∈ U.parity 0)
    (h' : IntertwinedBy A U g v b) : ∀ (j : ℕ) {u : 𝒱} {a : X}, IntertwinedBy A U g u a →
      IntertwinedBy A U g (mode (W.Y u) (-(j : ℤ) - 1) v) (mode (U.Y a) (-(j : ℤ) - 1) b)
  | 0, u, a, h => by
    rw [Nat.cast_zero, neg_zero, zero_sub]
    exact h.normal H he h'
  | j + 1, u, a, h => by
    have h1 := IntertwinedBy.creation H he h' j (h.T H)
    have hj : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    have e1 : mode (W.Y (W.L (-1) u)) (-(j : ℤ) - 1) v =
        ((j : ℂ) + 1) • mode (W.Y u) (-((j + 1 : ℕ) : ℤ) - 1) v := by
      have h2 := (adjointWeakModule W).mode_T u (-(j : ℤ) - 1) v
      change mode (W.Y (W.L (-1) u)) (-(j : ℤ) - 1) v = _ • mode (W.Y u) (-(j : ℤ) - 1 - 1) v at h2
      rw [h2, show -(j : ℤ) - 1 - 1 = -((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
      congr 1
      push_cast
      ring
    have e2 : mode (U.Y (H.T a)) (-(j : ℤ) - 1) b =
        ((j : ℂ) + 1) • mode (U.Y a) (-((j + 1 : ℕ) : ℤ) - 1) b := by
      rw [NPCalc.mode_Y_T, ← Int.cast_smul_eq_zsmul ℂ,
        show -(j : ℤ) - 1 - 1 = -((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
      congr 1
      push_cast
      ring
    have h3 := h1.smul ((j : ℂ) + 1)⁻¹
    rwa [e1, e2, smul_smul, smul_smul, inv_mul_cancel₀ hj, one_smul, one_smul] at h3

end WeakModule

/-! ## §2  The comparison of the currents is enough -/

namespace AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl HeisenbergN MvPolynomial Miura DSSln
open Sl2SemiInfinite WeakModule

noncomputable section

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- **An action of the bosons without their mean is determined by the currents**: let `φ` map the
polynomials to an even vertex algebra `U`, compatibly with the vacuum and with the creation modes of
the currents orthogonal to the sum of the bosons, and let `g` intertwine the modes of these currents
on a Fock module with those of their images.  Then `g` intertwines the modes of all polynomials in
the bosons minus their mean. -/
theorem fock_mode_of_currents {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {U : SuperVertexAlgebra Z}
    (H : TranslationCovariant U) (he : ∀ x, x ∈ U.parity 0) {α : ℂ} (hα : α + 1 ≠ 0)
    (p : Fin n → ℂ) (φ g : FockN n →ₗ[ℂ] Z) (h1 : φ 1 = U.vacuum)
    (hcur : ∀ θ : Fin n → ℂ, ∑ a, θ a = 0 → IntertwinedBy (fock α hα p) U g (linX θ 0)
      (φ (linX θ 0)))
    (hprod : ∀ θ : Fin n → ℂ, ∑ a, θ a = 0 → ∀ (j : ℕ) (P : FockN n),
      φ (mode ((Miura.ambient α hα n).Y (linX θ 0)) (-(j : ℤ) - 1) (cen P)) =
        mode (U.Y (φ (linX θ 0))) (-(j : ℤ) - 1) (φ (cen P))) (P : FockN n) :
    IntertwinedBy (fock α hα p) U g (cen P) (φ (cen P)) := by
  have hvac : IntertwinedBy (fock α hα p) U g (1 : FockN n) (φ 1) := by
    intro m x
    have h := (fock α hα p).act_vacuum m x
    rw [act_def] at h
    rw [h1, show (1 : FockN n) = (Miura.ambient α hα n).vacuum from rfl, h, NPCalc.vacuum_mode]
    split_ifs
    · rfl
    · rw [map_zero]
  induction P using MvPolynomial.induction_on with
  | C c =>
    have e : cen (MvPolynomial.C c : FockN n) = c • (1 : FockN n) := by
      rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.smul_eq_C_mul, mul_one]
    rw [e, map_smul]
    exact hvac.smul c
  | add P Q hP hQ =>
    intro m x
    simp only [map_add, mode_add, LinearMap.add_apply, hP m x, hQ m x]
  | mul_X P p' hP =>
    have hsum : ∑ a, theta (Fin.rev p'.2) a = 0 := sum_theta_snd _
    have e : cen (P * X p') = mode ((Miura.ambient α hα n).Y (linX (theta (Fin.rev p'.2)) 0))
        (-(p'.1 : ℤ) - 1) (cen P) := by
      change _ = mode ((FV α hα n).Y (bpoly (theta (Fin.rev p'.2)) 0)) (-(p'.1 : ℤ) - 1) (cen P)
      rw [map_mul, cen_X, mul_comm, FV_mode_bpoly, oscθ_creation]
      rfl
    rw [e, hprod _ hsum]
    exact hP.creation H he p'.1 (hcur _ hsum)

/-! ## §3  The polynomials in the relative bosons on a level-one module -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
  (C : CartanModel W B) (hi : (matrixAction B).Integral) (w : Fin n → ℤ) (κ : ℂ)

theorem rel_flowCur (p : ℕ × Fin n) : rel κ (flowCur C hi w) p = rel κ B p := by
  have h : cre (flowCur C hi w) p = cre B p := by
    refine LinearMap.ext fun x => ?_
    change (flowCur C hi w).op (-(p.1 : ℤ) - 1) (axis (Fin.rev p.2)) x =
      B.op (-(p.1 : ℤ) - 1) (axis (Fin.rev p.2)) x
    rw [flowCur_axis, ite_eq_right (by omega), add_zero]
  rw [rel, rel, h]

/-- The polynomials in the relative bosons are the same on `M_w` and on `W`. -/
theorem relOp_flowCur (P : FockN n) : relOp κ (flowCur C hi w) P = relOp κ B P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [relOp_C, relOp_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P p hP => rw [map_mul, map_mul, hP, relOp_X, relOp_X, rel_flowCur]

/-- The diagonal Cartan currents on `M_w`. -/
theorem dgOp_flowCur (t : Fin n) (m : ℤ) (z : FockN n ⊗[ℂ] V) :
    dgOp κ (flowCur C hi w) t m z = dgOp κ B t m z +
      if m = 0 then ((w t : ℂ) - mean w) • z else 0 := by
  induction z with
  | add z z' h h' =>
    rw [map_add, map_add, h, h']
    split_ifs
    · rw [smul_add]; abel
    · abel
  | tmul P x =>
    rw [dgOp_tmul, dgOp_tmul, flowCur_axis, TensorProduct.tmul_add, add_assoc]
    congr 2
    rw [mean]
    split_ifs
    · rw [TensorProduct.tmul_smul]
    · rw [TensorProduct.tmul_zero]

/-- An extremal vector of `W` of weight `u` has the weight `u + w` in `M_w`. -/
theorem Extremal.flow_axis_zero {u : Fin n → ℤ} {v : V} (hv : Extremal W B u v) (t : Fin n) :
    (flowCur C hi w).op 0 (axis t) v = (((u + w) t : ℤ) - mean w : ℂ) • v := by
  rw [flowCur_axis, hv.axis_zero, ite_eq_left rfl, ← add_smul, mean, Pi.add_apply]
  push_cast
  congr 1
  ring

theorem Extremal.flow_axis_pos {u : Fin n → ℤ} {v : V} (hv : Extremal W B u v) {m : ℤ} (hm : 0 < m)
    (t : Fin n) : (flowCur C hi w).op m (axis t) v = 0 := by
  rw [flowCur_axis, hv.axis_pos C hm, ite_eq_right hm.ne', add_zero]

/-- The value of a polynomial at the relative bosons on the vacuum, in the bosons tensored with the
extension. -/
def extVac (κ : ℂ) (B : VacuumCurrents (form (Fin n)) 1 W.vacuum) :
    FockN n →ₗ[ℂ] FockN n ⊗[ℂ] (V × V) :=
  (LinearMap.inl ℂ V V).lTensor (FockN n) ∘ₗ relVacL B κ

/-- The value of a polynomial at the relative bosons on `1 ⊗ v`, `v` a vector of `M_w`, in the
bosons tensored with the extension. -/
def extVec (κ : ℂ) (B : VacuumCurrents (form (Fin n)) 1 W.vacuum) (v : V) :
    FockN n →ₗ[ℂ] FockN n ⊗[ℂ] (V × V) :=
  (LinearMap.inr ℂ V V).lTensor (FockN n) ∘ₗ (relOp κ B).toLinearMap.flip (1 ⊗ₜ[ℂ] v)

theorem extVac_apply (P : FockN n) : extVac κ B P =
    (LinearMap.inl ℂ V V).lTensor (FockN n) (relOp κ B P (1 ⊗ₜ[ℂ] W.vacuum)) := rfl

theorem extVec_apply (v : V) (P : FockN n) : extVec κ B v P =
    (LinearMap.inr ℂ V V).lTensor (FockN n) (relOp κ B P (1 ⊗ₜ[ℂ] v)) := rfl

end

end AffineGeneral.MatrixCurrent

end VOA
