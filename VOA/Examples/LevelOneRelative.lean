/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.LevelOneScreening
import VOA.Examples.ScreeningKernelGeneric
import VOA.Examples.DSSlnMiuraCommutant
import VOA.Core.ScreeningKernel

/-!
# The relative bosons of free bosons and Cartan currents at level one

Let `B` be currents of `𝔰𝔩_N` at level one on a space `V`, and consider the tensor product of
the polynomials in `N` bosons at a level `κ` with `V`.  The diagonal Cartan currents act on it
by the modes `θ_t₍ₘ₎ ⊗ 1 + 1 ⊗ (E_tt)₍ₘ₎` (`dgOp`), `θ_t` the boson with coefficients
`theta t`.  The *relative bosons* are the combinations

  `φ'_a = (θ_{N−1−a} ⊗ 1 − κ · 1 ⊗ E_{N−1−a,N−1−a}) / (κ + 1)`,

whose creation modes (`rel`) commute with one another and with all the modes of the diagonal
Cartan currents (`dgOp_rel`).  The polynomials act through them (`relOp`), `P ↦ P(φ')`, and the
vectors `P(φ')(1 ⊗ 𝟙)` are killed by the nonnegative modes of the diagonal Cartan currents and
by the derivatives along the sum of the bosons.

The converse holds for `κ ≠ 0, −1` when `V` is the simple affine vertex algebra at level one, or
any vertex operator algebra with currents at level one whose conformal vector is the Sugawara
vector of the Cartan currents (`CartanModel`): **a vector killed by the derivatives along the sum
of the bosons and by the nonnegative modes of the diagonal Cartan currents is `P(φ')(1 ⊗ 𝟙)`**
for a polynomial `P` without the sum of the bosons (`exists_relOp_of_killed`), and `P` is unique
(`eq_zero_of_relOp`).  The proof:

* on such a vector the derivative in a variable of the first factor is a multiple of an
  annihilation mode of the Cartan currents of the second (`mem_derAnn_of_killed`), so the vector
  is determined by its constant coefficient in the first factor (`eq_zero_of_derAnn`);
* the constant coefficient is killed by the zero modes of the Cartan currents; such vectors are
  the polynomials in the creation modes of the Cartan currents on the vacuum
  (`exists_creOp_of_zero_weight`): the map from the polynomials is injective, and in each
  conformal weight the polynomials without the sum of the bosons are at least as many as the
  monomials of that weight in `N − 1` bosons (`card_parts_le_finrank`, by the monomials in the
  differences of the bosons), which is the dimension of the space of these vectors;
* the constant coefficient of `P(φ')(1 ⊗ 𝟙)` is `P`, with the variables rescaled, in the
  creation modes of the Cartan currents on the vacuum (`cf_zero_relOp`).

## Main declarations

* `MatrixCurrent.rel`, `relOp`, `relOp_X`, `commute_relOp` — the action of the polynomials.
* `MatrixCurrent.dgOp`, `dgOp_rel`, `dgOp_relOp_vac`, `sumDeriv_relOp_tmul`.
* `MatrixCurrent.cf`, `eq_zero_of_cf`, `derAnn`, `mem_derAnn_of_killed`, `eq_zero_of_derAnn`.
* `MatrixCurrent.scl`, `cf_zero_relOp`, **`eq_zero_of_relOp`**.
* `MatrixCurrent.diffMon`, `linearIndependent_diffMon`, `card_parts_le_finrank`.
* `MatrixCurrent.exists_creOp_of_sector`, `exists_creOp_of_zero_weight`,
  **`exists_relOp_of_killed`**.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents HeisenbergN MvPolynomial Miura DSSln
open Sl2SemiInfinite
open scoped TensorProduct
open Module (End)

noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ## §1  The relative creation operators -/

section Rel

variable {v₀ : V} (κ : ℂ) (B : VacuumCurrents (form (Fin n)) 1 v₀)

/-- The creation mode of the relative boson of the variable `X (m, a)`. -/
def rel (p : ℕ × Fin n) : End ℂ (FockN n ⊗[ℂ] V) :=
  (κ + 1)⁻¹ • ((oscθ κ (theta (Fin.rev p.2)) (-(p.1 : ℤ) - 1)).rTensor V -
    κ • (cre B p).lTensor (FockN n))

theorem rel_tmul (p : ℕ × Fin n) (P : FockN n) (v : V) :
    rel κ B p (P ⊗ₜ[ℂ] v) = (κ + 1)⁻¹ •
      ((linX (theta (Fin.rev p.2)) p.1 * P) ⊗ₜ[ℂ] v - κ • P ⊗ₜ[ℂ] cre B p v) := by
  rw [rel, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, oscθ_creation]
  rfl

omit [NeZero n] in
private theorem commute_rTensor_lTensor (A : End ℂ (FockN n)) (A' : End ℂ V) :
    Commute (A.rTensor V) (A'.lTensor (FockN n)) := by
  change A.rTensor V ∘ₗ A'.lTensor (FockN n) = A'.lTensor (FockN n) ∘ₗ A.rTensor V
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

omit [NeZero n] in
theorem commute_oscθ_creation (θ θ' : Fin n → ℂ) (j j' : ℕ) :
    Commute (oscθ κ θ (-(j : ℤ) - 1)) (oscθ κ θ' (-(j' : ℤ) - 1)) := by
  have h := oscθ_comm' κ θ θ' (-(j : ℤ) - 1) (-(j' : ℤ) - 1)
  rw [ite_eq_right (by omega), zero_smul] at h
  exact sub_eq_zero.mp h

theorem rel_comm (p p' : ℕ × Fin n) : Commute (rel κ B p) (rel κ B p') := by
  unfold rel
  refine (Commute.smul_right ?_ _).smul_left _
  refine Commute.sub_left (Commute.sub_right ?_ (Commute.smul_right ?_ _))
    (Commute.smul_left (Commute.sub_right ?_ (Commute.smul_right ?_ _)) _)
  · change (oscθ κ _ _).rTensor V * (oscθ κ _ _).rTensor V =
      (oscθ κ _ _).rTensor V * (oscθ κ _ _).rTensor V
    rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul,
      (commute_oscθ_creation κ _ _ p.1 p'.1).eq]
  · exact commute_rTensor_lTensor _ _
  · exact (commute_rTensor_lTensor _ _).symm
  · change (cre B p).lTensor (FockN n) * (cre B p').lTensor (FockN n) =
      (cre B p').lTensor (FockN n) * (cre B p).lTensor (FockN n)
    rw [← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, cre_comm]

/-- The algebra generated by the relative creation operators. -/
abbrev relAlg : Subalgebra ℂ (End ℂ (FockN n ⊗[ℂ] V)) :=
  Algebra.adjoin ℂ (Set.range (rel κ B))

instance relAlg_isMulCommutative : IsMulCommutative (relAlg κ B) :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ _
    exact rel_comm κ B p p')

open scoped IsMulCommutative in
/-- The evaluation of the polynomials at the relative creation operators, with values in the
algebra that they generate. -/
def relHom : FockN n →ₐ[ℂ] relAlg κ B :=
  aeval fun p => (⟨rel κ B p, Algebra.subset_adjoin ⟨p, rfl⟩⟩ : relAlg κ B)

/-- **The action of the polynomials through the relative bosons.** -/
def relOp : FockN n →ₐ[ℂ] End ℂ (FockN n ⊗[ℂ] V) := (relAlg κ B).val.comp (relHom κ B)

open scoped IsMulCommutative in
theorem relOp_X (p : ℕ × Fin n) : relOp κ B (X p) = rel κ B p := by
  rw [relOp, AlgHom.comp_apply, relHom, aeval_X]
  rfl

theorem relOp_C (c : ℂ) : relOp κ B (MvPolynomial.C c) = c • (1 : End ℂ (FockN n ⊗[ℂ] V)) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

theorem relOp_X_mul (p : ℕ × Fin n) (P : FockN n) (z : FockN n ⊗[ℂ] V) :
    relOp κ B (X p * P) z = rel κ B p (relOp κ B P z) := by
  rw [map_mul, relOp_X, Module.End.mul_apply]

theorem relOp_mul_X (p : ℕ × Fin n) (P : FockN n) (z : FockN n ⊗[ℂ] V) :
    relOp κ B (P * X p) z = relOp κ B P (rel κ B p z) := by
  rw [map_mul, relOp_X, Module.End.mul_apply]

/-- An operator that commutes with the relative creation operators commutes with the action of
the polynomials. -/
theorem commute_relOp {A : End ℂ (FockN n ⊗[ℂ] V)}
    (hA : ∀ p z, A (rel κ B p z) = rel κ B p (A z)) (P : FockN n) (z : FockN n ⊗[ℂ] V) :
    A (relOp κ B P z) = relOp κ B P (A z) := by
  induction P using MvPolynomial.induction_on generalizing z with
  | C c =>
    rw [relOp_C, LinearMap.smul_apply, Module.End.one_apply, map_smul, LinearMap.smul_apply,
      Module.End.one_apply]
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply, map_add, hP, hQ, LinearMap.add_apply]
  | mul_X P p hP => rw [relOp_mul_X, hP, hA, relOp_mul_X]

/-! ## §2  The diagonal Cartan currents -/

/-- The modes of the diagonal Cartan currents: those of the bosons plus those of the Cartan
currents of the second factor. -/
def dgOp (t : Fin n) (m : ℤ) : End ℂ (FockN n ⊗[ℂ] V) :=
  (oscθ κ (theta t) m).rTensor V + (B.op m (axis t)).lTensor (FockN n)

theorem dgOp_tmul (t : Fin n) (m : ℤ) (P : FockN n) (v : V) :
    dgOp κ B t m (P ⊗ₜ[ℂ] v) =
      oscθ κ (theta t) m P ⊗ₜ[ℂ] v + P ⊗ₜ[ℂ] B.op m (axis t) v := rfl

/-- **The relative creation operators commute with the modes of the diagonal Cartan
currents.** -/
theorem dgOp_rel (t : Fin n) (m : ℤ) (p : ℕ × Fin n) (z : FockN n ⊗[ℂ] V) :
    dgOp κ B t m (rel κ B p z) = rel κ B p (dgOp κ B t m z) := by
  induction z with
  | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul P v =>
    obtain ⟨j, a⟩ := p
    have hx := oscθ_comm κ (theta t) (theta (Fin.rev a)) m (-(j : ℤ) - 1) P
    have hy := B.comm m (-(j : ℤ) - 1) (axis t) (axis (Fin.rev a)) v
    rw [axis_comm, map_zero, LinearMap.zero_apply, add_zero, axis_pair, Fintype.card_fin] at hy
    rw [sum_theta_mul] at hx
    have hkd : kd n t t (Fin.rev a) (Fin.rev a) =
        (if Fin.rev a = t then (1 : ℂ) else 0) - (n : ℂ)⁻¹ := by
      rw [kd]
      by_cases h : Fin.rev a = t
      · rw [ite_eq_left ⟨h.symm, h⟩, ite_eq_left h, ite_eq_left ⟨rfl, rfl⟩]
      · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h, ite_eq_left ⟨rfl, rfl⟩]
    rw [hkd] at hx
    have e1 : linX (theta (Fin.rev a)) j * P = oscθ κ (theta (Fin.rev a)) (-(j : ℤ) - 1) P :=
      (oscθ_creation κ _ j P).symm
    have e2 : linX (theta (Fin.rev a)) j * oscθ κ (theta t) m P =
        oscθ κ (theta (Fin.rev a)) (-(j : ℤ) - 1) (oscθ κ (theta t) m P) :=
      (oscθ_creation κ _ j _).symm
    rw [rel_tmul, dgOp_tmul, map_smul, map_sub, map_smul, dgOp_tmul, dgOp_tmul, map_add,
      rel_tmul, rel_tmul]
    change (κ + 1)⁻¹ • (oscθ κ (theta t) m (linX (theta (Fin.rev a)) j * P) ⊗ₜ[ℂ] v +
        (linX (theta (Fin.rev a)) j * P) ⊗ₜ[ℂ] B.op m (axis t) v -
        κ • (oscθ κ (theta t) m P ⊗ₜ[ℂ] B.op (-(j : ℤ) - 1) (axis (Fin.rev a)) v +
          P ⊗ₜ[ℂ] B.op m (axis t) (B.op (-(j : ℤ) - 1) (axis (Fin.rev a)) v))) =
      (κ + 1)⁻¹ • ((linX (theta (Fin.rev a)) j * oscθ κ (theta t) m P) ⊗ₜ[ℂ] v -
        κ • oscθ κ (theta t) m P ⊗ₜ[ℂ] B.op (-(j : ℤ) - 1) (axis (Fin.rev a)) v) +
      (κ + 1)⁻¹ • ((linX (theta (Fin.rev a)) j * P) ⊗ₜ[ℂ] B.op m (axis t) v -
        κ • P ⊗ₜ[ℂ] B.op (-(j : ℤ) - 1) (axis (Fin.rev a)) (B.op m (axis t) v))
    rw [e1, e2, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    by_cases hm : m + (-(j : ℤ) - 1) = 0
    · rw [ite_eq_left hm, ite_eq_left hm]
      module
    · rw [ite_eq_right hm, ite_eq_right hm]
      module

/-- **The polynomials in the relative bosons, on a vector killed by the nonnegative modes of
the Cartan currents, are killed by the nonnegative modes of the diagonal Cartan currents.** -/
theorem dgOp_relOp_tmul (t : Fin n) {m : ℤ} (hm : 0 ≤ m) (P : FockN n) {w : V}
    (hw : B.op m (axis t) w = 0) : dgOp κ B t m (relOp κ B P (1 ⊗ₜ[ℂ] w)) = 0 := by
  rw [commute_relOp κ B (dgOp_rel κ B t m), dgOp_tmul, oscθ_vacuum κ _ hm, hw,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]

theorem dgOp_relOp_vac (t : Fin n) {m : ℤ} (hm : 0 ≤ m) (P : FockN n) :
    dgOp κ B t m (relOp κ B P (1 ⊗ₜ[ℂ] v₀)) = 0 :=
  dgOp_relOp_tmul κ B t hm P (B.vacuum m hm _)

/-- The derivatives along the sum of the bosons commute with the relative creation
operators. -/
theorem sumDeriv_rel (l : ℕ) (p : ℕ × Fin n) (z : FockN n ⊗[ℂ] V) :
    (sumDerivN n l : FockN n →ₗ[ℂ] FockN n).rTensor V (rel κ B p z) =
      rel κ B p ((sumDerivN n l : FockN n →ₗ[ℂ] FockN n).rTensor V z) := by
  induction z with
  | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul P v =>
    have h0 : sumDerivN n l (linX (theta (Fin.rev p.2)) p.1) = 0 := by
      rw [linX, map_sum]
      simp only [Derivation.map_smul, sumDerivN_X]
      rw [← Finset.sum_smul, sum_theta_snd, zero_smul]
    have e : sumDerivN n l (linX (theta (Fin.rev p.2)) p.1 * P) =
        linX (theta (Fin.rev p.2)) p.1 * sumDerivN n l P := by
      rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
    rw [rel_tmul, map_smul, map_sub, map_smul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, rel_tmul]
    change (κ + 1)⁻¹ • (sumDerivN n l (linX (theta (Fin.rev p.2)) p.1 * P) ⊗ₜ[ℂ] v -
      κ • sumDerivN n l P ⊗ₜ[ℂ] cre B p v) = _
    rw [e]
    rfl

/-- The polynomials in the relative bosons, on a vector `1 ⊗ w`, are killed by the derivatives
along the sum of the bosons. -/
theorem sumDeriv_relOp_tmul (l : ℕ) (P : FockN n) (w : V) :
    (sumDerivN n l : FockN n →ₗ[ℂ] FockN n).rTensor V (relOp κ B P (1 ⊗ₜ[ℂ] w)) = 0 := by
  rw [commute_relOp κ B (sumDeriv_rel κ B l), LinearMap.rTensor_tmul]
  change relOp κ B P (sumDerivN n l 1 ⊗ₜ[ℂ] w) = 0
  rw [Derivation.map_one_eq_zero, TensorProduct.zero_tmul, map_zero]

end Rel

/-! ## §3  The coefficients in the first factor -/

section Coeff

omit [NeZero n] in
/-- The derivative in a variable, as a linear map. -/
def pdL (x : ℕ × Fin n) : FockN n →ₗ[ℂ] FockN n :=
  (pderiv x : Derivation ℂ (FockN n) (FockN n))

omit [NeZero n] in
theorem pdL_apply (x : ℕ × Fin n) (P : FockN n) : pdL x P = pderiv x P := rfl

variable (V) in
/-- The coefficient of a monomial of the first factor. -/
def cf (s : (ℕ × Fin n) →₀ ℕ) : FockN n ⊗[ℂ] V →ₗ[ℂ] V :=
  TensorProduct.lid ℂ V ∘ₗ ((basisMonomials (ℕ × Fin n) ℂ).coord s).rTensor V

omit [NeZero n] in
theorem cf_tmul (s : (ℕ × Fin n) →₀ ℕ) (P : FockN n) (v : V) :
    cf V s (P ⊗ₜ[ℂ] v) = P.coeff s • v := by
  rw [cf, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul]
  rfl

omit [NeZero n] in
/-- A vector all of whose coefficients vanish is zero. -/
theorem eq_zero_of_cf {z : FockN n ⊗[ℂ] V} (h : ∀ s, cf V s z = 0) : z = 0 := by
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := V)
    (basisMonomials (ℕ × Fin n) ℂ)).injective
  rw [map_zero]
  ext s
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h s

omit [NeZero n] in
theorem cf_lTensor (s : (ℕ × Fin n) →₀ ℕ) (A : End ℂ V) (z : FockN n ⊗[ℂ] V) :
    cf V s (A.lTensor (FockN n) z) = A (cf V s z) := by
  induction z with
  | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul P v => rw [LinearMap.lTensor_tmul, cf_tmul, cf_tmul, map_smul]

omit [NeZero n] in
theorem cf_pderiv (s : (ℕ × Fin n) →₀ ℕ) (x : ℕ × Fin n) (z : FockN n ⊗[ℂ] V) :
    cf V s ((pdL x).rTensor V z) =
      ((s x : ℂ) + 1) • cf V (s + Finsupp.single x 1) z := by
  induction z with
  | add z z' h h' => rw [map_add, map_add, h, h', map_add, smul_add]
  | tmul P v =>
    rw [LinearMap.rTensor_tmul, cf_tmul, cf_tmul, smul_smul]
    congr 1
    exact (coeff_pderiv P s).trans (mul_comm _ _)

end Coeff

/-! ## §4  Derivatives in the first factor and annihilation modes in the second -/

section DerAnn

variable {v₀ : V} (κ : ℂ) (B : VacuumCurrents (form (Fin n)) 1 v₀)

/-- The vectors on which the derivative in a variable of the first factor is a multiple of the
corresponding annihilation mode of the Cartan currents of the second factor. -/
def derAnn : Submodule ℂ (FockN n ⊗[ℂ] V) where
  carrier := {z | ∀ (l : ℕ) (a : Fin n),
    (pdL (l, a)).rTensor V z =
      (-(κ * ((l : ℂ) + 1))⁻¹) • (B.op ((l : ℤ) + 1) (axis (Fin.rev a))).lTensor (FockN n) z}
  add_mem' := by
    intro z z' h h' l a
    rw [map_add, map_add, h l a, h' l a, smul_add]
  zero_mem' := by
    intro l a
    rw [map_zero, map_zero, smul_zero]
  smul_mem' := by
    intro c z h l a
    rw [map_smul, map_smul, h l a, smul_comm]

omit [NeZero n] in
theorem oscθ_pos (t : Fin n) (l : ℕ) (P : FockN n) :
    oscθ κ (theta t) ((l : ℤ) + 1) P =
      (κ * ((l : ℂ) + 1)) • (pderiv (l, Fin.rev t) P - (n : ℂ)⁻¹ • sumDerivN n l P) := by
  have hl : (0 : ℤ) < (l : ℤ) + 1 := by omega
  have e : (((l : ℤ) + 1 - 1).toNat) = l := by omega
  have h1 : ∀ b : Fin n,
      oscN n κ b ((l : ℤ) + 1) P = (κ * ((l : ℂ) + 1)) • pderiv (l, b) P := by
    intro b
    rw [oscN_apply_pos n κ b hl, e, smul_smul]
    congr 1
    push_cast
    ring
  have h2 : ∑ b : Fin n, (1 / (n : ℂ)) • (κ * ((l : ℂ) + 1)) • pderiv (l, b) P =
      (κ * ((l : ℂ) + 1)) • (n : ℂ)⁻¹ • sumDerivN n l P := by
    rw [sumDerivN_apply, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have h3 : ∀ b : Fin n, (theta t b • oscN n κ b ((l : ℤ) + 1)) P =
      (if b = Fin.rev t then (κ * ((l : ℂ) + 1)) • pderiv (l, b) P else 0) -
        (1 / (n : ℂ)) • (κ * ((l : ℂ) + 1)) • pderiv (l, b) P := by
    intro b
    rw [LinearMap.smul_apply, h1, theta, sub_smul, ite_smul, one_smul, zero_smul]
  rw [oscθ, LinearMap.sum_apply, Finset.sum_congr rfl fun b _ => h3 b, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), h2, smul_sub]

/-- **A vector killed by the derivatives along the sum of the bosons and by the positive modes
of the diagonal Cartan currents**: its derivatives in the first factor are annihilation modes
of the second. -/
theorem mem_derAnn_of_killed (hκ : κ ≠ 0) {z : FockN n ⊗[ℂ] V}
    (hc : ∀ l, (sumDerivN n l : FockN n →ₗ[ℂ] FockN n).rTensor V z = 0)
    (hd : ∀ (t : Fin n) (m : ℤ), 0 < m → dgOp κ B t m z = 0) : z ∈ derAnn κ B := by
  intro l a
  have key : ∀ z : FockN n ⊗[ℂ] V, (oscθ κ (theta (Fin.rev a)) ((l : ℤ) + 1)).rTensor V z =
      (κ * ((l : ℂ) + 1)) • ((pdL (l, a)).rTensor V z -
        (n : ℂ)⁻¹ • (sumDerivN n l : FockN n →ₗ[ℂ] FockN n).rTensor V z) := by
    intro z
    induction z with
    | add z z' h h' =>
      rw [map_add, h, h', map_add, map_add, ← smul_add]
      congr 1
      rw [smul_add]
      abel
    | tmul P v =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, oscθ_pos,
        Fin.rev_rev, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul,
        ← TensorProduct.smul_tmul']
      rfl
  have h := hd (Fin.rev a) ((l : ℤ) + 1) (by omega)
  rw [dgOp, LinearMap.add_apply, key, hc l, smul_zero, sub_zero] at h
  have hne : κ * ((l : ℂ) + 1) ≠ 0 := mul_ne_zero hκ (Nat.cast_add_one_ne_zero l)
  rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h, inv_smul_smul₀ hne]

/-- The annihilation modes of the Cartan currents of the second factor preserve `derAnn`. -/
theorem lTensor_mem_derAnn {z : FockN n ⊗[ℂ] V} (hz : z ∈ derAnn κ B) (t : Fin n) (m : ℕ) :
    (B.op ((m : ℤ) + 1) (axis t)).lTensor (FockN n) z ∈ derAnn κ B := by
  intro l a
  have hc : Commute (B.op ((m : ℤ) + 1) (axis t)) (B.op ((l : ℤ) + 1) (axis (Fin.rev a))) := by
    refine LinearMap.ext fun u => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, B.comm, axis_comm, map_zero,
      LinearMap.zero_apply, add_zero, ite_eq_right (by omega), zero_smul, add_zero]
  have h1 := LinearMap.congr_fun
    (commute_rTensor_lTensor (V := V) (pdL (l, a))
      (B.op ((m : ℤ) + 1) (axis t))).eq z
  have h2 : (B.op ((m : ℤ) + 1) (axis t)).lTensor (FockN n)
      ((B.op ((l : ℤ) + 1) (axis (Fin.rev a))).lTensor (FockN n) z) =
      (B.op ((l : ℤ) + 1) (axis (Fin.rev a))).lTensor (FockN n)
        ((B.op ((m : ℤ) + 1) (axis t)).lTensor (FockN n) z) := by
    have h3 := congrArg (fun f : End ℂ V => f.lTensor (FockN n) z) hc.eq
    simpa only [LinearMap.lTensor_mul, Module.End.mul_apply] using h3
  rw [Module.End.mul_apply, Module.End.mul_apply] at h1
  rw [h1, hz l a, map_smul, h2]

/-- **A vector of `derAnn` whose constant coefficient vanishes is zero.** -/
theorem eq_zero_of_derAnn {z : FockN n ⊗[ℂ] V} (hz : z ∈ derAnn κ B) (h0 : cf V 0 z = 0) :
    z = 0 := by
  refine eq_zero_of_cf fun s => ?_
  have key : ∀ (d : ℕ) (s : (ℕ × Fin n) →₀ ℕ), Finsupp.degree s = d →
      ∀ z ∈ derAnn κ B, cf V 0 z = 0 → cf V s z = 0 := by
    intro d
    induction d with
    | zero =>
      intro s hs z _ h0
      rw [(Finsupp.degree_eq_zero_iff s).mp hs]
      exact h0
    | succ d ih =>
      intro s hs z hz h0
      have hne : s ≠ 0 := fun h => by
        rw [h, map_zero] at hs
        omega
      obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
      rw [Finsupp.zero_apply] at hx
      have hs' : s - Finsupp.single x 1 + Finsupp.single x 1 = s :=
        Finsupp.sub_add_single_one_cancel hx
      have hdeg : Finsupp.degree (s - Finsupp.single x 1) = d := by
        have h := congrArg Finsupp.degree hs'
        rw [map_add, Finsupp.degree_single, hs] at h
        omega
      have h1 := cf_pderiv (V := V) (s - Finsupp.single x 1) x z
      rw [hs', hz x.1 x.2, map_smul, ih _ hdeg _ (lTensor_mem_derAnn κ B hz _ _)
        (by rw [cf_lTensor, h0, map_zero]), smul_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (Nat.cast_add_one_ne_zero _)
  exact key _ s rfl z hz h0

end DerAnn

/-! ## §5  The constant coefficient of a polynomial in the relative bosons -/

section Scale

omit [NeZero n]

/-- The rescaling of the variables. -/
def scl (c : ℂ) : FockN n →ₐ[ℂ] FockN n := aeval fun p => MvPolynomial.C c * X p

theorem scl_X (c : ℂ) (p : ℕ × Fin n) : scl c (X p) = MvPolynomial.C c * X p := aeval_X _ _

theorem scl_C (c a : ℂ) : scl (n := n) c (MvPolynomial.C a) = MvPolynomial.C a := by
  rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]

theorem scl_scl (c c' : ℂ) (P : FockN n) : scl c (scl c' P) = scl (c' * c) P := by
  have h : (scl c).comp (scl c') = scl (n := n) (c' * c) := by
    refine MvPolynomial.algHom_ext fun p => ?_
    rw [AlgHom.comp_apply, scl_X, map_mul, scl_C, scl_X, scl_X, ← mul_assoc, ← C_mul]
  exact congrArg (fun f : FockN n →ₐ[ℂ] FockN n => f P) h

theorem scl_one (P : FockN n) : scl 1 P = P := by
  have h : scl (n := n) 1 = AlgHom.id ℂ (FockN n) := by
    refine MvPolynomial.algHom_ext fun p => ?_
    rw [scl_X, C_1, one_mul, AlgHom.id_apply]
  rw [h, AlgHom.id_apply]

/-- The rescaling of the variables commutes with the derivatives along the sum of the bosons,
up to the scalar. -/
theorem sumDerivN_scl (c : ℂ) (l : ℕ) (P : FockN n) :
    sumDerivN n l (scl c P) = c • scl c (sumDerivN n l P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [scl_C, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero, smul_zero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add, smul_add]
  | mul_X P p hP =>
    obtain ⟨j, a⟩ := p
    have e1 : sumDerivN n l (MvPolynomial.C c * X (j, a)) =
        MvPolynomial.C c * (if j = l then 1 else 0) := by
      rw [Derivation.leibniz, sumDerivN_X, ← MvPolynomial.algebraMap_eq,
        Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    have e2 : scl c (if j = l then (1 : FockN n) else 0) = if j = l then 1 else 0 := by
      by_cases h : j = l
      · rw [ite_eq_left h, map_one]
      · rw [ite_eq_right h, map_zero]
    have e3 : sumDerivN n l (P * X (j, a)) =
        P * (if j = l then 1 else 0) + X (j, a) * sumDerivN n l P := by
      rw [Derivation.leibniz, sumDerivN_X, smul_eq_mul, smul_eq_mul]
    rw [map_mul, scl_X, Derivation.leibniz, e1, hP, e3, map_add, map_mul, map_mul, e2, scl_X,
      smul_eq_mul, smul_eq_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    ring

theorem coeff_one_zero : (1 : FockN n).coeff 0 = 1 := by simp

theorem coeff_zero_linX_mul (θ : Fin n → ℂ) (j : ℕ) (P : FockN n) :
    (linX θ j * P).coeff 0 = 0 := by
  classical
  rw [linX, Finset.sum_mul, coeff_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [smul_mul_assoc, coeff_smul, coeff_X_mul', ite_eq_right (by simp), smul_zero]

end Scale

section Constant

variable {v₀ : V} (κ : ℂ) (B : VacuumCurrents (form (Fin n)) 1 v₀)

theorem cf_zero_rel (p : ℕ × Fin n) (z : FockN n ⊗[ℂ] V) :
    cf V 0 (rel κ B p z) = (-(κ + 1)⁻¹ * κ) • cre B p (cf V 0 z) := by
  induction z with
  | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add, smul_add]
  | tmul P v =>
    rw [rel_tmul, map_smul, map_sub, map_smul, cf_tmul, cf_tmul, cf_tmul, coeff_zero_linX_mul,
      map_smul]
    module

/-- **The constant coefficient of a polynomial in the relative bosons**: the polynomial, with
the variables rescaled, in the creation modes of the Cartan currents. -/
theorem cf_zero_relOp (P : FockN n) (z : FockN n ⊗[ℂ] V) :
    cf V 0 (relOp κ B P z) = creOp B (scl (-(κ + 1)⁻¹ * κ) P) (cf V 0 z) := by
  induction P using MvPolynomial.induction_on generalizing z with
  | C c =>
    rw [relOp_C, LinearMap.smul_apply, Module.End.one_apply, map_smul, scl_C, creOp_C,
      LinearMap.smul_apply, Module.End.one_apply]
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply, map_add, hP, hQ, map_add, map_add, LinearMap.add_apply]
  | mul_X P p hP =>
    rw [relOp_mul_X, hP, cf_zero_rel, map_mul, scl_X, map_mul, Module.End.mul_apply, map_mul,
      Module.End.mul_apply, creOp_C, creOp_X, LinearMap.smul_apply, Module.End.one_apply]

/-- **The action of the polynomials without the sum of the bosons is faithful** on `1 ⊗ w`, for
`κ ≠ 0, −1` and a nonzero vector `w` killed by the annihilation modes of the Cartan currents. -/
theorem eq_zero_of_relOp (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0) {w : V} (hw : w ≠ 0)
    (hann : ∀ (l : ℕ) (i : Fin n), B.op ((l : ℤ) + 1) (axis i) w = 0) {P : FockN n}
    (hc : ∀ m, sumDerivN n m P = 0) (h0 : relOp κ B P (1 ⊗ₜ[ℂ] w) = 0) : P = 0 := by
  have hc₂ : -(κ + 1)⁻¹ * κ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ')) hκ
  have h1 := cf_zero_relOp κ B P (1 ⊗ₜ[ℂ] w)
  rw [h0, map_zero, cf_tmul, coeff_one_zero, one_smul] at h1
  have h2 := eq_zero_of_creOp B hw hann _ (scl (-(κ + 1)⁻¹ * κ) P) rfl
    (fun m => by rw [sumDerivN_scl, hc m, map_zero, smul_zero]) h1.symm
  have h3 := congrArg (scl (-(κ + 1)⁻¹ * κ)⁻¹) h2
  rwa [scl_scl, mul_inv_cancel₀ hc₂, scl_one, map_zero] at h3

end Constant

/-! ## §6  The polynomials in the differences of the bosons -/

section Count

open OscillatorTowers

/-- The monomial in the differences of the bosons with the last one, for a multiset of letters:
a colour and an order. -/
def diffMon (r : ℕ) (m : Multiset (Fin r × ℕ)) : FockN (r + 1) :=
  (m.map fun a => X (a.2, a.1.castSucc) - X (a.2, Fin.last r)).prod

theorem diffMon_zero (r : ℕ) : diffMon r 0 = 1 := by
  rw [diffMon, Multiset.map_zero, Multiset.prod_zero]

theorem diffMon_cons (r : ℕ) (a : Fin r × ℕ) (m : Multiset (Fin r × ℕ)) :
    diffMon r (a ::ₘ m) = (X (a.2, a.1.castSucc) - X (a.2, Fin.last r)) * diffMon r m := by
  rw [diffMon, Multiset.map_cons, Multiset.prod_cons]
  rfl

theorem sumDerivN_diffMon (r l : ℕ) (m : Multiset (Fin r × ℕ)) :
    sumDerivN (r + 1) l (diffMon r m) = 0 := by
  induction m using Multiset.induction_on with
  | empty => rw [diffMon_zero, Derivation.map_one_eq_zero]
  | cons a m ih =>
    rw [diffMon_cons, Derivation.leibniz, ih, smul_zero, zero_add, map_sub, sumDerivN_X,
      sumDerivN_X, sub_self, smul_zero]

theorem diffMon_mem_gradingWN (r : ℕ) (m : Multiset (Fin r × ℕ)) :
    diffMon r m ∈ gradingWN (r + 1) ((m.map (OscillatorTowers.weight fun _ : Fin r => 0)).sum) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [diffMon_zero, Multiset.map_zero, Multiset.sum_zero]
    exact vacuumN_mem_gradingWN (r + 1)
  | cons a m ih =>
    rw [diffMon_cons, Multiset.map_cons, Multiset.sum_cons]
    have hX : ∀ i : Fin (r + 1), (X (a.2, i) : FockN (r + 1)) ∈
        gradingWN (r + 1) (OscillatorTowers.weight (fun _ : Fin r => 0) a) := by
      intro i
      have h := isWeightedHomogeneous_X ℂ (weightFnN (r := r + 1)) (a.2, i)
      rw [weightFnN_apply] at h
      rw [mem_gradingWN, OscillatorTowers.weight, show 0 + 1 + a.2 = a.2 + 1 by omega]
      exact h
    exact IsWeightedHomogeneous.mul
      (mem_gradingWN.mp (Submodule.sub_mem _ (hX _) (hX _))) (mem_gradingWN.mp ih)

/-- The polynomials with the last boson set to zero. -/
private def dropLast (r : ℕ) : FockN (r + 1) →ₐ[ℂ] MvPolynomial (Fin r × ℕ) ℂ :=
  aeval fun p => if h : p.2.val < r then X (⟨p.2.val, h⟩, p.1) else 0

private theorem dropLast_castSucc (r j : ℕ) (i : Fin r) :
    dropLast r (X (j, i.castSucc)) = X (i, j) := by
  rw [dropLast, aeval_X, dite_eq_left (show (i.castSucc).val < r from i.isLt)]
  rfl

private theorem dropLast_last (r j : ℕ) : dropLast r (X (j, Fin.last r)) = 0 := by
  rw [dropLast, aeval_X, dite_eq_right (by simp)]

private theorem dropLast_diffMon (r : ℕ) (m : Multiset (Fin r × ℕ)) :
    dropLast r (diffMon r m) = (m.map X).prod := by
  induction m using Multiset.induction_on with
  | empty => rw [diffMon_zero, map_one, Multiset.map_zero, Multiset.prod_zero]
  | cons a m ih =>
    rw [diffMon_cons, map_mul, ih, map_sub, dropLast_castSucc, dropLast_last, sub_zero,
      Multiset.map_cons, Multiset.prod_cons]

private theorem prod_map_X {σ : Type*} [DecidableEq σ] (m : Multiset σ) :
    (m.map (X : σ → MvPolynomial σ ℂ)).prod = monomial (Multiset.toFinsupp m) 1 := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, map_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, X, monomial_mul_monomial, one_mul,
      ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]

/-- **The monomials in the differences of the bosons are linearly independent.** -/
theorem linearIndependent_diffMon (r d : ℕ) :
    LinearIndependent ℂ fun m : Parts (fun _ : Fin r => 0) d => diffMon r m.val := by
  classical
  refine LinearIndependent.of_comp (dropLast r).toLinearMap ?_
  have h : ((dropLast r).toLinearMap ∘ fun m : Parts (fun _ : Fin r => 0) d =>
      diffMon r m.val) = (basisMonomials (Fin r × ℕ) ℂ) ∘
        fun m : Parts (fun _ : Fin r => 0) d => Multiset.toFinsupp m.val := by
    funext m
    change dropLast r (diffMon r m.val) =
      basisMonomials (Fin r × ℕ) ℂ (Multiset.toFinsupp m.val)
    rw [dropLast_diffMon, prod_map_X, coe_basisMonomials]
  rw [h]
  exact (basisMonomials (Fin r × ℕ) ℂ).linearIndependent.comp _
    (fun m m' hmm => Subtype.ext (Multiset.toFinsupp.injective hmm))

/-- **The polynomials of a weight in `r + 1` bosons without the sum of the bosons are at least
as many as the monomials of that weight in `r` bosons.** -/
theorem card_parts_le_finrank (r d : ℕ) :
    Nat.card (Parts (fun _ : Fin r => 0) d) ≤ Module.finrank ℂ (centredGrading (r + 1) d) := by
  classical
  have : Fintype (Parts (fun _ : Fin r => 0) d) := Fintype.ofFinite _
  have hmem : ∀ m : Parts (fun _ : Fin r => 0) d, diffMon r m.val ∈ centredGrading (r + 1) d :=
    fun m => mem_centredGrading.mpr ⟨by
      have h := diffMon_mem_gradingWN r m.val
      rwa [m.property] at h, fun l => sumDerivN_diffMon r l m.val⟩
  have hv : LinearIndependent ℂ (fun m : Parts (fun _ : Fin r => 0) d =>
      (⟨diffMon r m.val, hmem m⟩ : centredGrading (r + 1) d)) :=
    LinearIndependent.of_comp (centredGrading (r + 1) d).subtype (linearIndependent_diffMon r d)
  rw [Nat.card_eq_fintype_card]
  exact hv.fintype_card_le_finrank

end Count

/-! ## §7  The vectors of weight zero for the Cartan currents -/

section Model

open OscillatorTowers PowerSeries QSeries

variable {r : ℕ} {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (form (Fin (r + 1))) 1 W.vacuum} (C : CartanModel W B)

include C

theorem creOp_vac_mem_sector {d : ℕ} {P : FockN (r + 1)} (hP : P ∈ centredGrading (r + 1) d) :
    creOp B P W.vacuum ∈ sector W B 0 d := by
  rw [sector_mem]
  refine ⟨?_, fun i => ?_⟩
  · have h := creOp_mem_grading C (mem_centredGrading.mp hP).1 W.vacuum_mem
    rwa [zero_add] at h
  · rw [op_zero_axis_creOp, B.vacuum 0 le_rfl, map_zero, Pi.zero_apply, Int.cast_zero,
      zero_smul]

/-- **The vectors of a conformal weight killed by the zero modes of the Cartan currents** are
the polynomials without the sum of the bosons, in the creation modes of the Cartan currents, on
the vacuum. -/
theorem exists_creOp_of_sector {d : ℕ} {x : V} (hx : x ∈ sector W B 0 d) :
    ∃ P ∈ centredGrading (r + 1) d, creOp B P W.vacuum = x := by
  let g : centredGrading (r + 1) d →ₗ[ℂ] sector W B 0 d :=
    LinearMap.codRestrict _
      (((creOp B).toLinearMap.flip W.vacuum) ∘ₗ (centredGrading (r + 1) d).subtype)
      (fun P => creOp_vac_mem_sector C P.2)
  have hinj : Function.Injective g := by
    intro P Q h
    have h' : creOp B (P.1 - Q.1) W.vacuum = 0 := by
      have h2 : creOp B P.1 W.vacuum = creOp B Q.1 W.vacuum := congrArg Subtype.val h
      rw [map_sub, LinearMap.sub_apply, h2, sub_self]
    have hz := eq_zero_of_creOp_vac B C.nonzero _ (P.1 - Q.1) rfl
      (fun m => by rw [map_sub, (mem_centredGrading.mp P.2).2 m, (mem_centredGrading.mp Q.2).2 m,
        sub_zero]) h'
    exact Subtype.ext (sub_eq_zero.mp hz)
  have hfin : Module.finrank ℂ (sector W B 0 (d : ℤ)) =
      Nat.card (Parts (fun _ : Fin r => 0) d) := by
    have h1 := C.sector_dimension 0 (by simp) d
    have h2 := coeff_product (R := ℤ) (fun _ : Fin r => 0) d
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, tower_zero] at h2
    rw [h2, show groundEnergy (0 : Fin (r + 1) → ℤ) = 0 by simp [groundEnergy, TypeAWeyl.normSq],
      zero_add] at h1
    exact_mod_cast h1
  have heq : Module.finrank ℂ (centredGrading (r + 1) d) =
      Module.finrank ℂ (sector W B 0 (d : ℤ)) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
      (hfin ▸ card_parts_le_finrank r d)
  obtain ⟨P, hP⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
    ⟨x, hx⟩
  exact ⟨P.1, P.2, congrArg Subtype.val hP⟩

/-- **The vectors killed by the zero modes of the Cartan currents** are the polynomials without
the sum of the bosons, in the creation modes of the Cartan currents, on the vacuum. -/
theorem exists_creOp_of_zero_weight {v : V} (hv : ∀ t, B.op 0 (axis t) v = 0) :
    ∃ P : FockN (r + 1), (∀ l, sumDerivN (r + 1) l P = 0) ∧ creOp B P W.vacuum = v := by
  classical
  have key : ∀ k : ℤ, ∃ P : FockN (r + 1), (∀ l, sumDerivN (r + 1) l P = 0) ∧
      creOp B P W.vacuum = piHom W k v := by
    intro k
    have hk : piHom W k v ∈ W.grading k := piHom_mem W k v
    have h0 : ∀ t, B.op 0 (axis t) (piHom W k v) = 0 := fun t => by
      rw [Screening.piHom_comm_of_gradePreserving W (B.op 0 (axis t)) (fun j u hu => by
        have h := grade_shift W B C.real C.one (axis t) 0 hu
        rwa [sub_zero] at h) k v, hv t, map_zero]
    rcases lt_or_ge k 0 with hneg | hpos
    · refine ⟨0, fun l => map_zero _, ?_⟩
      rw [W.positivity k hneg] at hk
      rw [map_zero, LinearMap.zero_apply, (Submodule.mem_bot ℂ).mp hk]
    · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      obtain ⟨P, hP, e⟩ := exists_creOp_of_sector C (x := piHom W d v)
        ((sector_mem W B).mpr ⟨hk, fun t => by rw [h0 t, Pi.zero_apply, Int.cast_zero, zero_smul]⟩)
      exact ⟨P, (mem_centredGrading.mp hP).2, e⟩
  choose Pk hPk using key
  have e : ∑ k ∈ (DirectSum.decompose W.grading v).support, piHom W k v = v :=
    DirectSum.sum_support_decompose W.grading v
  refine ⟨∑ k ∈ (DirectSum.decompose W.grading v).support, Pk k, fun l => ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => (hPk k).1 l
  · rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun k _ => (hPk k).2, e]

/-- **The vectors without the sum of the bosons that commute with the diagonal Cartan currents
are the polynomials in the relative bosons on the vacuum**: for `κ ≠ 0, −1`, a vector of the
bosons at level `κ` tensored with the second factor, killed by the derivatives along the sum of
the bosons and by the nonnegative modes of the diagonal Cartan currents, is `P(φ')(1 ⊗ 𝟙)` for a
polynomial `P` without the sum of the bosons. -/
theorem exists_relOp_of_killed (κ : ℂ) (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0)
    {z : FockN (r + 1) ⊗[ℂ] V}
    (hc : ∀ l, (sumDerivN (r + 1) l : FockN (r + 1) →ₗ[ℂ] FockN (r + 1)).rTensor V z = 0)
    (hd : ∀ (t : Fin (r + 1)) (m : ℤ), 0 ≤ m → dgOp κ B t m z = 0) :
    ∃ P : FockN (r + 1), (∀ l, sumDerivN (r + 1) l P = 0) ∧
      relOp κ B P (1 ⊗ₜ[ℂ] W.vacuum) = z := by
  have hc₂ : -(κ + 1)⁻¹ * κ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ')) hκ
  have hz : z ∈ derAnn κ B := mem_derAnn_of_killed κ B hκ hc fun t m hm => hd t m hm.le
  have h0 : ∀ t, B.op 0 (axis t) (cf V 0 z) = 0 := by
    intro t
    have h := hd t 0 le_rfl
    have e : oscθ κ (theta t) 0 = 0 := by
      rw [oscθ]
      exact Finset.sum_eq_zero fun a _ => by rw [oscN_zero, smul_zero]
    rw [dgOp, LinearMap.add_apply, e, LinearMap.rTensor_zero, LinearMap.zero_apply,
      zero_add] at h
    rw [← cf_lTensor, h, map_zero]
  obtain ⟨P₀, hP₀, e₀⟩ := exists_creOp_of_zero_weight C h0
  refine ⟨scl (-(κ + 1)⁻¹ * κ)⁻¹ P₀,
    fun l => by rw [sumDerivN_scl, hP₀ l, map_zero, smul_zero], ?_⟩
  have hz' : relOp κ B (scl (-(κ + 1)⁻¹ * κ)⁻¹ P₀) (1 ⊗ₜ[ℂ] W.vacuum) ∈ derAnn κ B :=
    mem_derAnn_of_killed κ B hκ (fun l => sumDeriv_relOp_tmul κ B l _ _)
      (fun t m hm => dgOp_relOp_vac κ B t hm.le _)
  have hcf : cf V 0 (relOp κ B (scl (-(κ + 1)⁻¹ * κ)⁻¹ P₀) (1 ⊗ₜ[ℂ] W.vacuum)) =
      cf V 0 z := by
    rw [cf_zero_relOp, scl_scl, inv_mul_cancel₀ hc₂, scl_one, cf_tmul, coeff_one_zero,
      one_smul, e₀]
  exact sub_eq_zero.mp (eq_zero_of_derAnn κ B (Submodule.sub_mem _ hz' hz)
    (by rw [map_sub, hcf, sub_self]))

end Model

end

end VOA.AffineGeneral.MatrixCurrent
