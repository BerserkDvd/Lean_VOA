/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.LevelOneRelativeScreening
import VOA.Examples.DSSlnMiuraProducts
import VOA.Examples.DSSlnTensorKoszul

/-!
# The polynomials in the relative bosons: the products

Let `W` be a vertex operator algebra with currents `B` of `𝔰𝔩_N` at level one whose conformal
vector is the Sugawara vector of the Cartan currents, and `κ ≠ 0, −1`.  The relative bosons of
`Examples.LevelOneRelative`, in the bosons at level `κ` tensored with `W`, have level
`κ / (κ + 1)`.  So the map

  `P ↦ P(φ')(1 ⊗ 𝟙)`

from the bosons at level `α + 1 = κ / (κ + 1)` preserves the products of the polynomials
without the sum of the bosons with any polynomial (`relOp_mode`).

The proof: the boson with coefficients `θ` adding up to zero is intertwined on all the
polynomials, in the sense of `Examples.IntertwinedOnSubspaces` (`linX_mem_int`): its modes go to
the modes of the relative boson (`relMode`), which have the same commutators with the creation
operators and kill the vacuum (`relOp_oscθ`).  Hence so are the polynomials in these bosons
(`cen_mem_int`).  A polynomial without the sum of the bosons is one of them: it is fixed by the
substitution of the bosons minus their mean (`cen_eq_self`), because the action of the
polynomials through the relative bosons does not see the mean and is faithful.

## Main declarations

* `MatrixCurrent.cartanElt`, `relMode`, `relOp_linX`, `relMode_rel`, `relOp_oscθ`.
* `MatrixCurrent.cen`, `relOp_cen`, `cen_eq_self`.
* `MatrixCurrent.relOp_mode` — **the products.**
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl HeisenbergN MvPolynomial Miura DSSln
open Sl2SemiInfinite GradedIntertwined
open scoped TensorProduct
open Module (End)

noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ## §1  The modes of the relative bosons -/

section Modes

variable {v₀ : V} (κ : ℂ) (B : VacuumCurrents (form (Fin n)) 1 v₀)

/-- The Cartan element with coefficients `θ`. -/
def cartanElt (θ : Fin n → ℂ) : sl (Fin n) ℂ := ∑ a, θ a • axis (Fin.rev a)

theorem cartanElt_lie (θ : Fin n → ℂ) (t : Fin n) : ⁅cartanElt θ, axis t⁆ = 0 := by
  rw [cartanElt, sum_lie]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [smul_lie, axis_comm, smul_zero]

theorem form_cartanElt {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) (a : Fin n) :
    form (Fin n) (cartanElt θ) (axis (Fin.rev a)) = θ a := by
  rw [cartanElt, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, axis_pair, Fintype.card_fin, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Fin.rev_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, hθ, zero_mul, sub_zero]

omit [NeZero n] in
theorem sum_smul_linX_theta [NeZero n] {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) (j : ℕ) :
    ∑ a, θ a • linX (theta (Fin.rev a)) j = linX θ j := by
  simp only [linX, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := sum_theta_rev_mul hθ b
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [theta, theta, Fin.rev_rev, Fin.rev_rev]
  by_cases hab : a = b
  · subst hab
    ring
  · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
    ring

omit [NeZero n] in
theorem sumDerivN_linX {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) (j l : ℕ) :
    sumDerivN n l (linX θ j) = 0 := by
  rw [linX, map_sum]
  simp only [Derivation.map_smul, sumDerivN_X]
  rw [← Finset.sum_smul, hθ, zero_smul]

/-- The modes of the relative boson with coefficients `θ`. -/
def relMode (θ : Fin n → ℂ) (m : ℤ) : End ℂ (FockN n ⊗[ℂ] V) :=
  (κ + 1)⁻¹ • ((oscθ κ θ m).rTensor V - κ • (B.op m (cartanElt θ)).lTensor (FockN n))

theorem relMode_tmul (θ : Fin n → ℂ) (m : ℤ) (P : FockN n) (v : V) :
    relMode κ B θ m (P ⊗ₜ[ℂ] v) =
      (κ + 1)⁻¹ • (oscθ κ θ m P ⊗ₜ[ℂ] v - κ • P ⊗ₜ[ℂ] B.op m (cartanElt θ) v) := rfl

/-- **The creation modes of a relative boson** are the action of the linear polynomials. -/
theorem relOp_linX {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) (j : ℕ) :
    relOp κ B (linX θ j) = relMode κ B θ (-(j : ℤ) - 1) := by
  apply TensorProduct.ext'
  intro P v
  have e1 : oscθ κ θ (-(j : ℤ) - 1) P = ∑ a, θ a • (linX (theta (Fin.rev a)) j * P) := by
    rw [oscθ_creation, show bpoly θ j = linX θ j from rfl, ← sum_smul_linX_theta hθ j,
      Finset.sum_mul]
    simp only [smul_mul_assoc]
  have e2 : B.op (-(j : ℤ) - 1) (cartanElt θ) v = ∑ a, θ a • cre B (j, a) v := by
    rw [cartanElt, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
    rfl
  rw [relMode_tmul, e1, e2, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  conv_lhs => rw [linX, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, relOp_X, rel_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  module

/-- **The commutator of a mode of a relative boson with a relative creation operator** is that
of the boson at level `α + 1 = κ / (κ + 1)` with the variable. -/
theorem relMode_rel {α : ℂ} (hrel : (α + 1) * (κ + 1) = κ) (hκ' : κ + 1 ≠ 0) {θ : Fin n → ℂ}
    (hθ : ∑ a, θ a = 0) (m : ℤ) (p : ℕ × Fin n) (z : FockN n ⊗[ℂ] V) :
    relMode κ B θ m (rel κ B p z) = rel κ B p (relMode κ B θ m z) +
      (if m + (-(p.1 : ℤ) - 1) = 0 then (m : ℂ) * (α + 1) * θ p.2 else 0) • z := by
  induction z with
  | add z z' h h' =>
    rw [map_add, map_add, h, h', map_add, map_add, smul_add]
    abel
  | tmul P v =>
    obtain ⟨j, a⟩ := p
    have hx := oscθ_comm κ θ (theta (Fin.rev a)) m (-(j : ℤ) - 1) P
    have hsum : ∑ c, θ c * theta (Fin.rev a) c = θ a :=
      (Finset.sum_congr rfl fun c _ => mul_comm _ _).trans (sum_theta_rev_mul hθ a)
    rw [hsum] at hx
    have hy := B.comm m (-(j : ℤ) - 1) (cartanElt θ) (axis (Fin.rev a)) v
    rw [cartanElt_lie, map_zero, LinearMap.zero_apply, add_zero, form_cartanElt hθ] at hy
    have e1 : linX (theta (Fin.rev a)) j * P = oscθ κ (theta (Fin.rev a)) (-(j : ℤ) - 1) P :=
      (oscθ_creation κ _ j P).symm
    have e2 : linX (theta (Fin.rev a)) j * oscθ κ θ m P =
        oscθ κ (theta (Fin.rev a)) (-(j : ℤ) - 1) (oscθ κ θ m P) :=
      (oscθ_creation κ _ j _).symm
    have hα : α + 1 = κ / (κ + 1) := by
      field_simp
      exact hrel
    rw [rel_tmul, map_smul, map_sub, map_smul, relMode_tmul, relMode_tmul, relMode_tmul,
      map_smul, map_sub, map_smul, rel_tmul, rel_tmul]
    change (κ + 1)⁻¹ • ((κ + 1)⁻¹ • (oscθ κ θ m (linX (theta (Fin.rev a)) j * P) ⊗ₜ[ℂ] v -
          κ • (linX (theta (Fin.rev a)) j * P) ⊗ₜ[ℂ] B.op m (cartanElt θ) v) -
        κ • (κ + 1)⁻¹ • (oscθ κ θ m P ⊗ₜ[ℂ] B.op (-(j : ℤ) - 1) (axis (Fin.rev a)) v -
          κ • P ⊗ₜ[ℂ] B.op m (cartanElt θ) (B.op (-(j : ℤ) - 1) (axis (Fin.rev a)) v))) =
      (κ + 1)⁻¹ • ((κ + 1)⁻¹ • ((linX (theta (Fin.rev a)) j * oscθ κ θ m P) ⊗ₜ[ℂ] v -
          κ • oscθ κ θ m P ⊗ₜ[ℂ] B.op (-(j : ℤ) - 1) (axis (Fin.rev a)) v) -
        κ • (κ + 1)⁻¹ • ((linX (theta (Fin.rev a)) j * P) ⊗ₜ[ℂ] B.op m (cartanElt θ) v -
          κ • P ⊗ₜ[ℂ] B.op (-(j : ℤ) - 1) (axis (Fin.rev a)) (B.op m (cartanElt θ) v))) +
      (if m + (-(j : ℤ) - 1) = 0 then (m : ℂ) * (α + 1) * θ a else 0) • P ⊗ₜ[ℂ] v
    rw [e1, e2, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    by_cases hm : m + (-(j : ℤ) - 1) = 0
    · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_left hm]
      have hc : (κ + 1)⁻¹ * (κ + 1)⁻¹ * ((m : ℂ) * κ * θ a) +
          κ * (κ + 1)⁻¹ * (κ * ((m : ℂ) * 1 * θ a)) * (κ + 1)⁻¹ = (m : ℂ) * (α + 1) * θ a := by
        rw [hα]
        field_simp
        ring
      rw [← hc]
      module
    · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right hm]
      module

theorem relMode_vac (θ : Fin n → ℂ) {m : ℤ} (hm : 0 ≤ m) :
    relMode κ B θ m (1 ⊗ₜ[ℂ] v₀) = 0 := by
  rw [relMode_tmul, oscθ_vacuum κ θ hm, B.vacuum m hm, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, smul_zero, sub_zero, smul_zero]

omit [NeZero n] in
theorem bpoly_single (a : Fin n) (l : ℕ) : bpoly (Pi.single a (1 : ℂ)) l = X (l, a) := by
  rw [bpoly, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_smul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

omit [NeZero n] in
/-- The commutator of a mode of a boson with a variable. -/
theorem oscθ_X_mul (k : ℂ) (θ : Fin n → ℂ) (m : ℤ) (p : ℕ × Fin n) (x : FockN n) :
    oscθ k θ m (X p * x) = X p * oscθ k θ m x +
      (if m + (-(p.1 : ℤ) - 1) = 0 then (m : ℂ) * k * θ p.2 else 0) • x := by
  obtain ⟨l, a⟩ := p
  have h := oscθ_comm k θ (Pi.single a (1 : ℂ)) m (-(l : ℤ) - 1) x
  rw [oscθ_creation, oscθ_creation, bpoly_single] at h
  have hs : ∑ c, θ c * (Pi.single a (1 : ℂ) : Fin n → ℂ) c = θ a := by
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same, mul_one]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ a) h'
  rw [hs] at h
  exact h

/-- **The modes of a boson at level `α + 1 = κ / (κ + 1)` go to the modes of the relative
boson**, on the polynomials in the relative bosons on the vacuum. -/
theorem relOp_oscθ {α : ℂ} (hrel : (α + 1) * (κ + 1) = κ) (hκ' : κ + 1 ≠ 0) {θ : Fin n → ℂ}
    (hθ : ∑ a, θ a = 0) (m : ℤ) (x : FockN n) :
    relOp κ B (oscθ (α + 1) θ m x) (1 ⊗ₜ[ℂ] v₀) =
      relMode κ B θ m (relOp κ B x (1 ⊗ₜ[ℂ] v₀)) := by
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(j : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rw [oscθ_creation, show bpoly θ j = linX θ j from rfl, map_mul, Module.End.mul_apply,
      relOp_linX κ B hθ]
  · induction x using MvPolynomial.induction_on with
    | C c =>
      have e : oscθ (α + 1) θ m (MvPolynomial.C c) = 0 := by
        rw [show (MvPolynomial.C c : FockN n) = c • (1 : FockN n) by
          rw [MvPolynomial.smul_eq_C_mul, mul_one], map_smul, oscθ_vacuum _ θ hm, smul_zero]
      rw [e, map_zero, LinearMap.zero_apply, relOp_C, LinearMap.smul_apply,
        Module.End.one_apply, map_smul, relMode_vac κ B θ hm, smul_zero]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
    | mul_X x p hx =>
      rw [mul_comm x (X p), oscθ_X_mul, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, relOp_X_mul, hx, relOp_X_mul,
        relMode_rel κ B hrel hκ' hθ m p]

end Modes

/-! ## §2  The substitution of the bosons minus their mean -/

section Cen

variable {v₀ : V} (κ : ℂ) (B : VacuumCurrents (form (Fin n)) 1 v₀)

/-- The substitution of the bosons minus their mean. -/
def cen : FockN n →ₐ[ℂ] FockN n := aeval fun p => linX (theta (Fin.rev p.2)) p.1

omit [NeZero n] in
theorem cen_X (p : ℕ × Fin n) : cen (X p) = linX (theta (Fin.rev p.2)) p.1 := aeval_X _ _

omit [NeZero n] in
theorem sumDerivN_cen (l : ℕ) (P : FockN n) : sumDerivN n l (cen P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      Derivation.map_algebraMap]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
  | mul_X P p hP =>
    rw [map_mul, cen_X, Derivation.leibniz, hP, sumDerivN_linX (sum_theta_snd _), smul_zero,
      smul_zero, add_zero]

/-- The relative creation operators of an order add up to zero. -/
theorem sum_rel (j : ℕ) (z : FockN n ⊗[ℂ] V) : ∑ b, rel κ B (j, b) z = 0 := by
  induction z with
  | add z z' h h' =>
    simp only [map_add, Finset.sum_add_distrib, h, h', add_zero]
  | tmul P v =>
    have e1 : ∑ b : Fin n, linX (theta (Fin.rev b)) j = 0 := by
      simp only [linX]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_smul, sum_theta_rev, zero_smul]
    have e2 : ∑ b : Fin n, cre B (j, b) v = 0 := by
      have h : ∑ b : Fin n, cre B (j, b) v =
          B.op (-(j : ℤ) - 1) (∑ b : Fin n, axis (Fin.rev b)) v := by
        rw [map_sum, LinearMap.sum_apply]
        rfl
      have h' : ∑ b : Fin n, (axis (Fin.rev b) : sl (Fin n) ℂ) = ∑ b : Fin n, axis b :=
        Equiv.sum_comp Fin.revPerm (fun b => (axis b : sl (Fin n) ℂ))
      rw [h, h', axis_sum, map_zero, LinearMap.zero_apply]
    simp only [rel_tmul]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← TensorProduct.sum_tmul, ← Finset.sum_mul,
      e1, zero_mul, TensorProduct.zero_tmul, ← Finset.smul_sum, ← TensorProduct.tmul_sum, e2,
      TensorProduct.tmul_zero, smul_zero, sub_zero, smul_zero]

/-- **The action through the relative bosons does not see the mean of the bosons.** -/
theorem relOp_cen (P : FockN n) : relOp κ B (cen P) = relOp κ B P := by
  have h : (relOp κ B).comp cen = relOp κ B := by
    refine MvPolynomial.algHom_ext fun p => ?_
    obtain ⟨j, a⟩ := p
    rw [AlgHom.comp_apply, cen_X, relOp_X, linX, map_sum]
    refine LinearMap.ext fun z => ?_
    rw [LinearMap.sum_apply]
    have e : ∀ b : Fin n, (relOp κ B) (theta (Fin.rev a) b • X (j, b)) z =
        (if b = a then rel κ B (j, b) z else 0) - (1 / (n : ℂ)) • rel κ B (j, b) z := by
      intro b
      rw [map_smul, LinearMap.smul_apply, relOp_X, theta, Fin.rev_rev, sub_smul, ite_smul,
        one_smul, zero_smul]
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ a), ← Finset.smul_sum, sum_rel, smul_zero, sub_zero]
  exact congrArg (fun f : FockN n →ₐ[ℂ] End ℂ (FockN n ⊗[ℂ] V) => f P) h

include B in
/-- **A polynomial without the sum of the bosons is fixed by the substitution.** -/
theorem cen_eq_self (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0) (hv : v₀ ≠ 0) {P : FockN n}
    (hP : ∀ l, sumDerivN n l P = 0) : cen P = P :=
  sub_eq_zero.mp (eq_zero_of_relOp κ B hκ hκ' hv (fun l i => B.vacuum _ (by omega) _)
    (fun m => by rw [map_sub, sumDerivN_cen, hP m, sub_zero])
    (by rw [map_sub, LinearMap.sub_apply, relOp_cen, sub_self]))

end Cen

/-! ## §3  The products -/

section Hom

variable {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
  (C : CartanModel W B) (κ : ℂ) (hκ1 : κ - 1 + 1 ≠ 0)
  (hFV : TensorVA.ParityCompatible (FV (κ - 1) hκ1 n))
  (hU : TensorVA.ParityCompatible W.toPreVertexAlgebra.toSuper)
  (hgF : TensorVA.TensorGradingHyp (FV (κ - 1) hκ1 n) W.toPreVertexAlgebra.toSuper)

local notation "U" => W.toPreVertexAlgebra.toSuper

variable (B) in
/-- The value of a polynomial at the relative bosons on the vacuum, as a linear map. -/
def relVacL : FockN n →ₗ[ℂ] FockN n ⊗[ℂ] V :=
  (relOp κ B).toLinearMap.flip (1 ⊗ₜ[ℂ] W.vacuum)

theorem relVacL_apply (P : FockN n) :
    relVacL B κ P = relOp κ B P (1 ⊗ₜ[ℂ] W.vacuum) := rfl

omit [NeZero n] in
/-- All the vectors of the bosons tensored with `W` are even. -/
theorem tf_even (z : FockN n ⊗[ℂ] V) :
    z ∈ (TensorVA.tensorSVA (FV (κ - 1) hκ1 n) U hFV hU hgF).parity 0 := by
  induction z with
  | add z z' h h' => exact Submodule.add_mem _ h h'
  | tmul P v =>
    exact TensorVA.tmul_mem_tenParity _ _ (FV_even _ hκ1 P)
      (by rw [sub_zero]; exact DSMor.mem_parity_zero_toSuper _ v)

include C in
/-- The modes of the image of a boson with coefficients adding up to zero are the modes of the
relative boson. -/
theorem mode_relVacL_linX {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) (m : ℤ) :
    mode ((TensorVA.tensorSVA (FV (κ - 1) hκ1 n) U hFV hU hgF).Y (relVacL B κ (linX θ 0))) m =
      relMode κ B θ m := by
  have h0 : relVacL B κ (linX θ 0) = (κ + 1)⁻¹ •
      (bpoly θ 0 ⊗ₜ[ℂ] (U).vacuum -
        κ • (FV (κ - 1) hκ1 n).vacuum ⊗ₜ[ℂ] B.op (-1) (cartanElt θ) W.vacuum) := by
    rw [relVacL_apply, relOp_linX κ B hθ, relMode_tmul,
      show (-((0 : ℕ) : ℤ) - 1) = -1 by norm_num,
      show oscθ κ θ (-1) (1 : FockN n) = bpoly θ 0 by
        rw [show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num, oscθ_creation, mul_one]]
    rfl
  have hr : ∀ v : V, mode ((U).Y (B.op (-1) (cartanElt θ) W.vacuum)) m v =
      B.op m (cartanElt θ) v := fun v => congrArg (fun f : End ℂ V => f v) (C.real m _)
  apply TensorProduct.ext'
  intro P v
  rw [h0, map_smul, mode_smul, LinearMap.smul_apply, map_sub, mode_sub, LinearMap.sub_apply,
    map_smul, mode_smul, LinearMap.smul_apply, TensorVA.mode_left_tmul,
    DSSln.mode_right_tmul_even' _ _ hFV hU hgF (DSMor.mem_parity_zero_toSuper _ _), hr,
    FV_mode_bpoly, sub_add_cancel, relMode_tmul]

include C in
/-- **A boson with coefficients adding up to zero is intertwined on all the polynomials.** -/
theorem linX_mem_int {α : ℂ} (hα : α + 1 ≠ 0) (hrel : (α + 1) * (κ + 1) = κ)
    (hκ' : κ + 1 ≠ 0) {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) :
    linX θ 0 ∈ intertwinedOn (FV α hα n) (TensorVA.tensorSVA (FV (κ - 1) hκ1 n) U hFV hU hgF)
      (relVacL B κ) (fun _ => ⊤) 0 := by
  intro m k x _
  refine ⟨Submodule.mem_top, ?_⟩
  rw [mode_relVacL_linX C κ hκ1 hFV hU hgF hθ, show linX θ 0 = bpoly θ 0 from rfl,
    FV_mode_bpoly, relVacL_apply, relVacL_apply, relOp_oscθ κ B hrel hκ' hθ]

include C in
/-- **The polynomials in the bosons minus their mean are intertwined on all the
polynomials.** -/
theorem cen_mem_int {α : ℂ} (hα : α + 1 ≠ 0) (hrel : (α + 1) * (κ + 1) = κ) (hκ' : κ + 1 ≠ 0)
    (x : FockN n) :
    cen x ∈ intertwinedOn (FV α hα n) (TensorVA.tensorSVA (FV (κ - 1) hκ1 n) U hFV hU hgF)
      (relVacL B κ) (fun _ => ⊤) 0 := by
  have hvac : relVacL B κ (FV α hα n).vacuum =
      (TensorVA.tensorSVA (FV (κ - 1) hκ1 n) U hFV hU hgF).vacuum := by
    rw [relVacL_apply, FV_vacuum, map_one, Module.End.one_apply]
    rfl
  induction x using MvPolynomial.induction_on with
  | C c =>
    have e : cen (MvPolynomial.C c : FockN n) = c • (FV α hα n).vacuum := by
      rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, FV_vacuum,
        MvPolynomial.smul_eq_C_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ c (vacuum_mem hvac)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | mul_X x p hx =>
    have e : cen (x * X p) = mode ((FV α hα n).Y (linX (theta (Fin.rev p.2)) 0))
        (-(p.1 : ℤ) - 1) (cen x) := by
      rw [map_mul, cen_X, mul_comm, show linX (theta (Fin.rev p.2)) 0 =
        bpoly (theta (Fin.rev p.2)) 0 from rfl, FV_mode_bpoly, oscθ_creation]
      rfl
    rw [e]
    have h := neg_mode_mem (FT α hα n)
      (translationCovariant_tensorSVA (FT (κ - 1) hκ1 n) (Sl2CosetConcrete.voaTranslation W)
        hFV hU hgF) (k₀ := 0) (B := fun _ => ⊤) (Submodule.mem_top) hvac hx
      (FV_even α hα (cen x)) (tf_even κ hκ1 hFV hU hgF _) p.1
      (linX_mem_int C κ hκ1 hFV hU hgF hα hrel hκ' (sum_theta_snd (Fin.rev p.2)))
      (FV_even α hα _) (tf_even κ hκ1 hFV hU hgF _)
    exact h

include C in
/-- **The polynomials in the relative bosons, on the vacuum: the products.**  For a polynomial
`P` without the sum of the bosons and any polynomial `Q`, the image of a product of `P` and `Q`
in the bosons at level `α + 1 = κ / (κ + 1)` is the product of the images in the bosons at level
`κ` tensored with `W`. -/
theorem relOp_mode {α : ℂ} (hα : α + 1 ≠ 0) (hrel : (α + 1) * (κ + 1) = κ) (hκ : κ ≠ 0)
    (hκ' : κ + 1 ≠ 0) {P : FockN n} (hP : ∀ l, sumDerivN n l P = 0) (m : ℤ) (Q : FockN n) :
    relOp κ B (mode ((FV α hα n).Y P) m Q) (1 ⊗ₜ[ℂ] W.vacuum) =
      mode ((TensorVA.tensorSVA (FV (κ - 1) hκ1 n) U hFV hU hgF).Y
          (relOp κ B P (1 ⊗ₜ[ℂ] W.vacuum))) m (relOp κ B Q (1 ⊗ₜ[ℂ] W.vacuum)) := by
  have h := cen_mem_int C κ hκ1 hFV hU hgF hα hrel hκ' P m 0 Q Submodule.mem_top
  rw [cen_eq_self κ B hκ hκ' C.nonzero hP] at h
  exact h.2

end Hom

end

end VOA.AffineGeneral.MatrixCurrent
