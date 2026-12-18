/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.LevelOneRelative
import VOA.Examples.DSSlnTensorScreening
import VOA.Examples.DSSlnAffine

/-!
# The screening operators on the polynomials in the relative bosons

Let `W` be a vertex operator algebra with currents `B` of `𝔰𝔩_N` at level one whose conformal
vector is the Sugawara vector of the Cartan currents (`CartanModel`), and consider the bosons at
a level `κ` tensored with `W`, with the relative bosons `φ'` of `Examples.LevelOneRelative`.
For a root `(r, s)`, the product of the vertex operator of the bosons with the charge of
`(s, r)` at the parameter `1/κ` and of the current `E_rs` has the modes

  `S₍ⱼ₎ = ∑_m V₍ⱼ₋ₘ₋₁₎ ⊗ (E_rs)₍ₘ₎`

(`scrJ`).  On the polynomials in the relative bosons it is the vertex operator at the parameter
`1 + 1/κ`:

  `S₍ⱼ₎ (P(φ')(1 ⊗ 𝟙)) = (V₍ⱼ₎ P)(φ')(1 ⊗ (E_rs)₍₋₁₎𝟙)`

(`scrJ_relOp`).  The proof is an induction on `P`: `S₍ⱼ₎` has with the creation modes of the
relative bosons the commutators that the vertex operator has with the variables (`scrJ_rel`),
and on `1 ⊗ 𝟙` the two sides are vectors of `derAnn` with the same constant coefficient, by the
expression of the creation modes of a root current on the vacuum through the Cartan currents.

So, if the screening operator with coefficients kills `P(φ')(1 ⊗ 𝟙)` and `P` is without the sum
of the bosons, the zero mode of the vertex operator at `1 + 1/κ` kills `P`
(`vop_eq_zero_of_scrTen`).

## Main declarations

* `MatrixCurrent.scrJ`, `scrJ_tmul`, `scrTen_eq_scrJ`.
* `MatrixCurrent.scrJ_rel`, `scrJ_vac`, **`scrJ_relOp`**, **`vop_eq_zero_of_scrTen`**.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl HeisenbergN MvPolynomial Miura DSSln
open Sl2SemiInfinite
open scoped TensorProduct
open Module (End)

noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ## §1  Polynomials -/

section Poly

omit [NeZero n]

theorem sum_pairCharge (r s : Fin n) : ∑ a, pairCharge r s a = 0 := by
  simp [pairCharge, Finset.sum_sub_distrib]

theorem neg_pairCharge (r s : Fin n) : (fun a => -pairCharge s r a) = pairCharge r s := by
  funext a
  rw [pairCharge, pairCharge]
  ring

theorem sum_theta_rev_mul [NeZero n] {q : Fin n → ℂ} (hq : ∑ b, q b = 0) (a : Fin n) :
    ∑ b, theta (Fin.rev a) b * q b = q a := by
  simp only [theta, Fin.rev_rev, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, hq, mul_zero, sub_zero]

theorem coeff_zero_gam (q : Fin n → ℂ) (β : ℂ) (N : ℕ) : (gam q β (N + 1)).coeff 0 = 0 := by
  have h := congrArg (fun P : FockN n => P.coeff 0) (gam_succ q β N)
  simp only [coeff_smul, coeff_sum, coeff_zero_linX_mul, Finset.sum_const_zero, smul_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_add_one_ne_zero N)

theorem coeff_zero_gamZ (q : Fin n → ℂ) (β : ℂ) (i : ℤ) :
    (gamZ q β i).coeff 0 = if i = 0 then 1 else 0 := by
  rcases lt_trichotomy i 0 with h | h | h
  · rw [gamZ_of_neg q β h, ite_eq_right (by omega)]
    simp
  · rw [h, gamZ_zero, coeff_one_zero, ite_eq_left rfl]
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, i = ((N + 1 : ℕ) : ℤ) := ⟨(i - 1).toNat, by omega⟩
    rw [gamZ_natCast, coeff_zero_gam, ite_eq_right (by omega)]

theorem scl_linX (c : ℂ) (q : Fin n → ℂ) (l : ℕ) : scl c (linX q l) = c • linX q l := by
  rw [linX, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, scl_X, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul]
  ring

theorem scl_gam (c : ℂ) (q : Fin n → ℂ) (β : ℂ) (N : ℕ) :
    scl c (gam q β N) = gam q (c * β) N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => rw [gam_zero, gam_zero, map_one]
    | succ N =>
      have hN : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
      refine smul_right_injective (FockN n) hN ?_
      change ((N : ℂ) + 1) • scl c (gam q β (N + 1)) = ((N : ℂ) + 1) • gam q (c * β) (N + 1)
      have h1 : ((N : ℂ) + 1) • scl c (gam q β (N + 1)) =
          scl c (((N : ℂ) + 1) • gam q β (N + 1)) := (map_smul (scl c) _ _).symm
      rw [h1, gam_succ, gam_succ, map_smul, map_sum, mul_smul, smul_comm c β]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_mul, scl_linX, ih (N - l) (by omega), smul_mul_assoc]

theorem gam_neg (q : Fin n → ℂ) (β : ℂ) (N : ℕ) :
    gam q (-β) N = gam (fun a => -q a) β N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => rw [gam_zero, gam_zero]
    | succ N =>
      have hN : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
      refine smul_right_injective (FockN n) hN ?_
      change ((N : ℂ) + 1) • gam q (-β) (N + 1) = ((N : ℂ) + 1) • gam (fun a => -q a) β (N + 1)
      rw [gam_succ, gam_succ, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have e : linX (fun a => -q a) l = -linX q l := by
        simp only [linX, neg_smul, Finset.sum_neg_distrib]
      rw [e, ih (N - l) (by omega), neg_mul]

/-- The vertex operators of a charge whose entries add up to zero preserve the polynomials
without the sum of the bosons. -/
theorem sumDerivN_vop {q : Fin n → ℂ} (hq : ∑ b, q b = 0) (β : ℂ) (j : ℤ) (l : ℕ)
    {P : FockN n} (hP : sumDerivN n l P = 0) : sumDerivN n l (vop q β j P) = 0 := by
  rw [sumDerivN_apply]
  simp only [pderiv_vop, Finset.sum_add_distrib]
  rw [← map_sum, ← sumDerivN_apply, hP, map_zero, zero_add, ← Finset.sum_smul,
    ← Finset.sum_div, ← Finset.mul_sum, hq, mul_zero, zero_div, zero_smul]

private theorem finite_support_smul {ι M : Type*} [AddCommGroup M] [Module ℂ M] {f : ι → M} (c : ℂ)
    (h : (Function.support f).Finite) : (Function.support fun i => c • f i).Finite :=
  h.subset fun i hi hf => hi (show c • f i = 0 by rw [hf, smul_zero])

private theorem finite_support_map {ι M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
    [Module ℂ M'] {f : ι → M} (F : M →ₗ[ℂ] M') (h : (Function.support f).Finite) :
    (Function.support fun i => F (f i)).Finite :=
  h.subset fun i hi hf => hi (show F (f i) = 0 by rw [hf, map_zero])

end Poly

/-! ## §2  The modes of the screening current -/

section Model

variable {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
  (C : CartanModel W B)

local notation "U" => W.toPreVertexAlgebra.toSuper

include C

theorem op_eventually_zero (x : sl (Fin n) ℂ) (v : V) :
    ∃ K : ℤ, ∀ m : ℤ, K ≤ m → B.op m x v = 0 := by
  obtain ⟨K, hK⟩ := (U).regularity (B.op (-1) x W.vacuum) v
  exact ⟨K, fun m hm => by
    rw [← C.real m x]
    exact hK m hm⟩

theorem finite_support_scr (q : Fin n → ℂ) (β : ℂ) (x : sl (Fin n) ℂ) (P : FockN n) (v : V)
    (f g : ℤ → ℤ) (hf : ∀ K : ℤ, ∃ M : ℤ, ∀ m, m ≤ M → K ≤ f m)
    (hg : ∀ K : ℤ, ∃ M : ℤ, ∀ m, M ≤ m → K ≤ g m) :
    (Function.support fun m : ℤ => vop q β (f m) P ⊗ₜ[ℂ] B.op (g m) x v).Finite := by
  obtain ⟨K₁, h₁⟩ := exists_vop_eq_zero q β P
  obtain ⟨K₂, h₂⟩ := op_eventually_zero C x v
  obtain ⟨M₁, hM₁⟩ := hf K₁
  obtain ⟨M₂, hM₂⟩ := hg K₂
  refine (Set.finite_Ioo M₁ M₂).subset fun m hm => ?_
  rw [Function.mem_support] at hm
  constructor
  · by_contra h
    exact hm (by rw [h₁ _ (hM₁ m (not_lt.mp h)), TensorProduct.zero_tmul])
  · by_contra h
    exact hm (by rw [h₂ _ (hM₂ m (not_lt.mp h)), TensorProduct.tmul_zero])

theorem finite_support_scrJ (q : Fin n → ℂ) (β : ℂ) (x : sl (Fin n) ℂ) (j : ℤ) (P : FockN n)
    (v : V) :
    (Function.support fun m : ℤ => vop q β (j - m - 1) P ⊗ₜ[ℂ] B.op m x v).Finite :=
  finite_support_scr C q β x P v (fun m => j - m - 1) (fun m => m)
    (fun K => ⟨j - 1 - K, fun m hm => by omega⟩) (fun K => ⟨K, fun m hm => hm⟩)

/-- **The modes of the screening current**: `P ⊗ v ↦ ∑_m V₍ⱼ₋ₘ₋₁₎ P ⊗ x₍ₘ₎ v`. -/
def scrJ (q : Fin n → ℂ) (β : ℂ) (x : sl (Fin n) ℂ) (j : ℤ) : End ℂ (FockN n ⊗[ℂ] V) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun P v => ∑ᶠ m : ℤ, vop q β (j - m - 1) P ⊗ₜ[ℂ] B.op m x v)
    (fun P P' v => by
      rw [← finsum_add_distrib (finite_support_scrJ C q β x j P v)
        (finite_support_scrJ C q β x j P' v)]
      refine finsum_congr fun m => ?_
      rw [map_add, TensorProduct.add_tmul])
    (fun c P v => by
      rw [smul_finsum' c (finite_support_scrJ C q β x j P v)]
      refine finsum_congr fun m => ?_
      rw [map_smul, TensorProduct.smul_tmul'])
    (fun P v v' => by
      rw [← finsum_add_distrib (finite_support_scrJ C q β x j P v)
        (finite_support_scrJ C q β x j P v')]
      refine finsum_congr fun m => ?_
      rw [map_add, TensorProduct.tmul_add])
    (fun c P v => by
      rw [smul_finsum' c (finite_support_scrJ C q β x j P v)]
      refine finsum_congr fun m => ?_
      rw [map_smul, TensorProduct.tmul_smul]))

theorem scrJ_tmul (q : Fin n → ℂ) (β : ℂ) (x : sl (Fin n) ℂ) (j : ℤ) (P : FockN n) (v : V) :
    scrJ C q β x j (P ⊗ₜ[ℂ] v) = ∑ᶠ m : ℤ, vop q β (j - m - 1) P ⊗ₜ[ℂ] B.op m x v := rfl

/-- The screening operator with coefficients is the zero mode of the screening current. -/
theorem scrTen_eq_scrJ (q : Fin n → ℂ) (β : ℂ) (x : sl (Fin n) ℂ) :
    scrTen U q β (B.op (-1) x W.vacuum) = scrJ C q β x 0 := by
  apply TensorProduct.ext'
  intro P v
  rw [scrTen_tmul, scrJ_tmul]
  refine finsum_congr fun m => ?_
  have hr : mode ((U).Y (B.op (-1) x W.vacuum)) m = B.op m x := C.real m x
  rw [zero_sub, hr]

/-- The commutator of the modes of the screening current with the multiplication by a linear
polynomial. -/
theorem scrJ_linX_mul (q θ : Fin n → ℂ) (β : ℂ) (x : sl (Fin n) ℂ) (j : ℤ) (l : ℕ)
    (P : FockN n) (v : V) :
    scrJ C q β x j ((linX θ l * P) ⊗ₜ[ℂ] v) =
      (LinearMap.mulLeft ℂ (linX θ l)).rTensor V (scrJ C q β x j (P ⊗ₜ[ℂ] v)) -
        (∑ a, θ a * q a) • scrJ C q β x (j - l - 1) (P ⊗ₜ[ℂ] v) := by
  have hf := finite_support_scrJ C q β x j P v
  have hf' := finite_support_scrJ C q β x (j - l - 1) P v
  have e1 : (LinearMap.mulLeft ℂ (linX θ l)).rTensor V
      (∑ᶠ m : ℤ, vop q β (j - m - 1) P ⊗ₜ[ℂ] B.op m x v) =
      ∑ᶠ m : ℤ, (LinearMap.mulLeft ℂ (linX θ l)).rTensor V
        (vop q β (j - m - 1) P ⊗ₜ[ℂ] B.op m x v) :=
    ((LinearMap.mulLeft ℂ (linX θ l)).rTensor V).toAddMonoidHom.map_finsum hf
  rw [scrJ_tmul, scrJ_tmul, scrJ_tmul, e1, smul_finsum' _ hf',
    ← finsum_sub_distrib (finite_support_map _ hf) (finite_support_smul _ hf')]
  refine finsum_congr fun m => ?_
  rw [vop_linX_mul, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul',
    show j - m - 1 - (l : ℤ) - 1 = j - l - 1 - m - 1 by ring]
  rfl

/-- The commutator of the modes of the screening current of a root with a creation mode of the
Cartan currents. -/
theorem scrJ_cre {r s : Fin n} (hrs : r ≠ s) (q : Fin n → ℂ) (β : ℂ) (j : ℤ) (p : ℕ × Fin n)
    (P : FockN n) (v : V) :
    scrJ C q β (matrixRoot r s) j (P ⊗ₜ[ℂ] cre B p v) =
      (cre B p).lTensor (FockN n) (scrJ C q β (matrixRoot r s) j (P ⊗ₜ[ℂ] v)) -
        pairCharge r s p.2 • scrJ C q β (matrixRoot r s) (j - p.1 - 1) (P ⊗ₜ[ℂ] v) := by
  have hf := finite_support_scrJ C q β (matrixRoot r s) j P v
  have hf' : (Function.support fun m : ℤ => vop q β (j - m - 1) P ⊗ₜ[ℂ]
      B.op (m - p.1 - 1) (matrixRoot r s) v).Finite :=
    finite_support_scr C q β (matrixRoot r s) P v (fun m => j - m - 1) (fun m => m - p.1 - 1)
      (fun K => ⟨j - 1 - K, fun m hm => by omega⟩) (fun K => ⟨K + p.1 + 1, fun m hm => by omega⟩)
  have e0 : ∑ᶠ m : ℤ, vop q β (j - p.1 - 1 - m - 1) P ⊗ₜ[ℂ] B.op m (matrixRoot r s) v =
      ∑ᶠ m : ℤ, vop q β (j - m - 1) P ⊗ₜ[ℂ] B.op (m - p.1 - 1) (matrixRoot r s) v := by
    refine (finsum_comp_equiv (Equiv.subRight ((p.1 : ℤ) + 1))
      (f := fun m : ℤ => vop q β (j - p.1 - 1 - m - 1) P ⊗ₜ[ℂ]
        B.op m (matrixRoot r s) v)).symm.trans (finsum_congr fun m => ?_)
    change vop q β (j - p.1 - 1 - (m - (p.1 + 1)) - 1) P ⊗ₜ[ℂ]
      B.op (m - (p.1 + 1)) (matrixRoot r s) v = _
    rw [show j - (p.1 : ℤ) - 1 - (m - (p.1 + 1)) - 1 = j - m - 1 by ring,
      show m - ((p.1 : ℤ) + 1) = m - p.1 - 1 by ring]
  have e1 : (cre B p).lTensor (FockN n)
      (∑ᶠ m : ℤ, vop q β (j - m - 1) P ⊗ₜ[ℂ] B.op m (matrixRoot r s) v) =
      ∑ᶠ m : ℤ, (cre B p).lTensor (FockN n)
        (vop q β (j - m - 1) P ⊗ₜ[ℂ] B.op m (matrixRoot r s) v) :=
    ((cre B p).lTensor (FockN n)).toAddMonoidHom.map_finsum hf
  rw [scrJ_tmul, scrJ_tmul, scrJ_tmul, e0, e1, smul_finsum' _ hf',
    ← finsum_sub_distrib (finite_support_map _ hf) (finite_support_smul _ hf')]
  refine finsum_congr fun m => ?_
  rw [op_root_cre B hrs, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  rfl

end Model

/-! ## §3  The commutator with the relative creation operators -/

section Rel

variable {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
  (C : CartanModel W B) (κ : ℂ)

omit [NeZero n] in
theorem oscθ_creation_eq (θ : Fin n → ℂ) (l : ℕ) :
    oscθ κ θ (-(l : ℤ) - 1) = LinearMap.mulLeft ℂ (linX θ l) :=
  LinearMap.ext fun P => oscθ_creation κ θ l P

theorem rel_apply (p : ℕ × Fin n) (z : FockN n ⊗[ℂ] V) :
    rel κ B p z = (κ + 1)⁻¹ •
      ((LinearMap.mulLeft ℂ (linX (theta (Fin.rev p.2)) p.1)).rTensor V z -
        κ • (cre B p).lTensor (FockN n) z) := by
  rw [rel, oscθ_creation_eq]
  rfl

include C

/-- **The commutator of the modes of the screening current with the relative creation
operators** is that of the vertex operator with the variables. -/
theorem scrJ_rel (hκ' : κ + 1 ≠ 0) {r s : Fin n} (hrs : r ≠ s) (j : ℤ) (p : ℕ × Fin n)
    (z : FockN n ⊗[ℂ] V) :
    scrJ C (pairCharge s r) κ⁻¹ (matrixRoot r s) j (rel κ B p z) =
      rel κ B p (scrJ C (pairCharge s r) κ⁻¹ (matrixRoot r s) j z) -
        pairCharge s r p.2 • scrJ C (pairCharge s r) κ⁻¹ (matrixRoot r s) (j - p.1 - 1) z := by
  induction z with
  | add z z' h h' =>
    rw [map_add, map_add, h, h', map_add, map_add, map_add, smul_add]
    abel
  | tmul P v =>
    have hc : (κ + 1)⁻¹ * (-pairCharge s r p.2 - κ * pairCharge s r p.2) =
        -pairCharge s r p.2 := by
      field_simp
      ring
    have hpc : pairCharge r s p.2 = -pairCharge s r p.2 :=
      (congrFun (neg_pairCharge r s) p.2).symm
    rw [rel_tmul, map_smul, map_sub, map_smul, scrJ_linX_mul, scrJ_cre C hrs,
      sum_theta_rev_mul (sum_pairCharge s r), hpc, rel_apply]
    have e : ∀ (a c s' : FockN n ⊗[ℂ] V) (x : ℂ), (κ + 1)⁻¹ • (a - x • s' -
        κ • (c - -x • s')) = (κ + 1)⁻¹ • (a - κ • c) + ((κ + 1)⁻¹ * (-x - κ * x)) • s' := by
      intro a c s' x
      module
    rw [e, hc, neg_smul, ← sub_eq_add_neg]

end Rel

/-! ## §4  The vacuum -/

section Vacuum

variable {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
  (C : CartanModel W B) (κ : ℂ)

include C

omit C in
theorem op_axis_root {r s : Fin n} (h : r ≠ s) (t : Fin n) (l : ℕ) (m : ℤ) :
    B.op ((l : ℤ) + 1) (axis t) (B.op m (matrixRoot r s) W.vacuum) =
      ((root r s t : ℤ) : ℂ) • B.op (l + 1 + m) (matrixRoot r s) W.vacuum := by
  have h1 := op_axis_root_vac B h t (l + 1) m
  rw [show (((l + 1 : ℕ) : ℤ)) = (l : ℤ) + 1 by push_cast; rfl] at h1
  exact h1

/-- The modes of the screening current on the vacuum. -/
theorem scrJ_vac (q : Fin n → ℂ) (β : ℂ) (x : sl (Fin n) ℂ) (j : ℤ) :
    scrJ C q β x j (1 ⊗ₜ[ℂ] W.vacuum) =
      ∑ᶠ m : ℤ, gamZ q β (m - j) ⊗ₜ[ℂ] B.op m x W.vacuum := by
  rw [scrJ_tmul]
  refine finsum_congr fun m => ?_
  rw [vop_one, show -(j - m - 1) - 1 = m - j by ring]

/-- The constant coefficient of a mode of the screening current on the vacuum. -/
theorem cf_zero_scrJ_vac (q : Fin n → ℂ) (β : ℂ) (x : sl (Fin n) ℂ) (j : ℤ) :
    cf V 0 (scrJ C q β x j (1 ⊗ₜ[ℂ] W.vacuum)) = B.op j x W.vacuum := by
  have hf := finite_support_scrJ C q β x j 1 W.vacuum
  have e1 : cf V 0 (∑ᶠ m : ℤ, vop q β (j - m - 1) 1 ⊗ₜ[ℂ] B.op m x W.vacuum) =
      ∑ᶠ m : ℤ, cf V 0 (vop q β (j - m - 1) 1 ⊗ₜ[ℂ] B.op m x W.vacuum) :=
    (cf V 0).toAddMonoidHom.map_finsum hf
  rw [scrJ_tmul, e1, finsum_eq_single _ j]
  · rw [cf_tmul, vop_one, show -(j - j - 1) - 1 = (0 : ℤ) by ring, gamZ_zero, coeff_one_zero,
      one_smul]
  · intro m hm
    rw [cf_tmul, vop_one, coeff_zero_gamZ, ite_eq_right (by omega), zero_smul]

/-- **A mode of the screening current of a root on the vacuum is a vector of `derAnn`.** -/
theorem scrJ_vac_mem_derAnn {r s : Fin n} (hrs : r ≠ s) (j : ℤ) :
    scrJ C (pairCharge s r) κ⁻¹ (matrixRoot r s) j (1 ⊗ₜ[ℂ] W.vacuum) ∈ derAnn κ B := by
  intro l a
  have hf := finite_support_scrJ C (pairCharge s r) κ⁻¹ (matrixRoot r s) j 1 W.vacuum
  have hf' : (Function.support fun m : ℤ => vop (pairCharge s r) κ⁻¹ (j - m - 1 + l + 1) 1 ⊗ₜ[ℂ]
      B.op m (matrixRoot r s) W.vacuum).Finite :=
    finite_support_scr C _ _ _ 1 W.vacuum (fun m => j - m - 1 + l + 1) (fun m => m)
      (fun K => ⟨j + l - K, fun m hm => by omega⟩) (fun K => ⟨K, fun m hm => hm⟩)
  have e1 : (pdL (l, a)).rTensor V (∑ᶠ m : ℤ, vop (pairCharge s r) κ⁻¹ (j - m - 1) 1 ⊗ₜ[ℂ]
        B.op m (matrixRoot r s) W.vacuum) =
      ∑ᶠ m : ℤ, (pdL (l, a)).rTensor V (vop (pairCharge s r) κ⁻¹ (j - m - 1) 1 ⊗ₜ[ℂ]
        B.op m (matrixRoot r s) W.vacuum) :=
    ((pdL (l, a)).rTensor V).toAddMonoidHom.map_finsum hf
  have e2 : (B.op ((l : ℤ) + 1) (axis (Fin.rev a))).lTensor (FockN n)
      (∑ᶠ m : ℤ, vop (pairCharge s r) κ⁻¹ (j - m - 1) 1 ⊗ₜ[ℂ]
        B.op m (matrixRoot r s) W.vacuum) =
      ∑ᶠ m : ℤ, (B.op ((l : ℤ) + 1) (axis (Fin.rev a))).lTensor (FockN n)
        (vop (pairCharge s r) κ⁻¹ (j - m - 1) 1 ⊗ₜ[ℂ] B.op m (matrixRoot r s) W.vacuum) :=
    ((B.op ((l : ℤ) + 1) (axis (Fin.rev a))).lTensor (FockN n)).toAddMonoidHom.map_finsum hf
  -- the two sides, as sums over the same index
  have e3 : ∑ᶠ m : ℤ, (pdL (l, a)).rTensor V (vop (pairCharge s r) κ⁻¹ (j - m - 1) 1 ⊗ₜ[ℂ]
        B.op m (matrixRoot r s) W.vacuum) =
      (κ⁻¹ * pairCharge s r a / ((l : ℂ) + 1)) • ∑ᶠ m : ℤ,
        vop (pairCharge s r) κ⁻¹ (j - m - 1 + l + 1) 1 ⊗ₜ[ℂ]
          B.op m (matrixRoot r s) W.vacuum := by
    rw [smul_finsum' _ hf']
    refine finsum_congr fun m => ?_
    rw [LinearMap.rTensor_tmul, pdL_apply, pderiv_vop, Derivation.map_one_eq_zero, map_zero,
      zero_add, ← TensorProduct.smul_tmul']
  have e4 : ∑ᶠ m : ℤ, (B.op ((l : ℤ) + 1) (axis (Fin.rev a))).lTensor (FockN n)
        (vop (pairCharge s r) κ⁻¹ (j - m - 1) 1 ⊗ₜ[ℂ] B.op m (matrixRoot r s) W.vacuum) =
      pairCharge r s a • ∑ᶠ m : ℤ, vop (pairCharge s r) κ⁻¹ (j - m - 1 + l + 1) 1 ⊗ₜ[ℂ]
        B.op m (matrixRoot r s) W.vacuum := by
    rw [smul_finsum' _ hf']
    refine (finsum_congr fun m => ?_).trans
      (finsum_comp_equiv (Equiv.addRight ((l : ℤ) + 1))
        (f := fun m : ℤ => pairCharge r s a • (vop (pairCharge s r) κ⁻¹ (j - m - 1 + l + 1) 1 ⊗ₜ[ℂ]
          B.op m (matrixRoot r s) W.vacuum)))
    change vop (pairCharge s r) κ⁻¹ (j - m - 1) 1 ⊗ₜ[ℂ]
        B.op ((l : ℤ) + 1) (axis (Fin.rev a)) (B.op m (matrixRoot r s) W.vacuum) =
      pairCharge r s a • (vop (pairCharge s r) κ⁻¹ (j - (m + (l + 1)) - 1 + l + 1) 1 ⊗ₜ[ℂ]
        B.op (m + (l + 1)) (matrixRoot r s) W.vacuum)
    rw [op_axis_root hrs, root_rev, TensorProduct.tmul_smul,
      show j - (m + ((l : ℤ) + 1)) - 1 + l + 1 = j - m - 1 by ring,
      show (l : ℤ) + 1 + m = m + (l + 1) by ring]
  rw [scrJ_tmul, e1, e2, e3, e4, (congrFun (neg_pairCharge r s) a).symm, smul_smul]
  congr 1
  rw [mul_inv]
  ring

omit C in
/-- A polynomial in the relative bosons on `1 ⊗ (E_rs)₍₋₁₎𝟙` is a vector of `derAnn`. -/
theorem relOp_root_mem_derAnn (hκ : κ ≠ 0) {r s : Fin n} (hrs : r ≠ s) (Q : FockN n) :
    relOp κ B Q (1 ⊗ₜ[ℂ] B.op (-1) (matrixRoot r s) W.vacuum) ∈ derAnn κ B := by
  refine mem_derAnn_of_killed κ B hκ (fun l => sumDeriv_relOp_tmul κ B l _ _)
    (fun t m hm => dgOp_relOp_tmul κ B t hm.le Q ?_)
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = (l : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
  rw [op_axis_root hrs, B.vacuum _ (by omega), smul_zero]

/-- **The modes of the screening current on the vacuum** are the coefficients of the
exponential of the relative bosons on `1 ⊗ (E_rs)₍₋₁₎𝟙`. -/
theorem scrJ_vac_eq (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0) {r s : Fin n} (hrs : r ≠ s) (j : ℤ) :
    scrJ C (pairCharge s r) κ⁻¹ (matrixRoot r s) j (1 ⊗ₜ[ℂ] W.vacuum) =
      relOp κ B (gamZ (pairCharge s r) (1 + κ⁻¹) (-j - 1))
        (1 ⊗ₜ[ℂ] B.op (-1) (matrixRoot r s) W.vacuum) := by
  refine sub_eq_zero.mp (eq_zero_of_derAnn κ B (Submodule.sub_mem _
    (scrJ_vac_mem_derAnn C κ hrs j) (relOp_root_mem_derAnn κ hκ hrs _)) ?_)
  rw [map_sub, cf_zero_scrJ_vac, cf_zero_relOp, cf_tmul, coeff_one_zero, one_smul, sub_eq_zero]
  rcases lt_or_ge j 0 with hj | hj
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, j = -(N : ℤ) - 1 := ⟨(-j - 1).toNat, by omega⟩
    have hc : -(κ + 1)⁻¹ * κ * (1 + κ⁻¹) = -1 := by
      field_simp
    rw [show -(-(N : ℤ) - 1) - 1 = (N : ℤ) by ring, gamZ_natCast, scl_gam, hc, gam_neg,
      neg_pairCharge, root_vac C hrs]
  · simp only [gamZ_of_neg _ _ (show -j - 1 < 0 by omega), map_zero, LinearMap.zero_apply,
      B.vacuum j hj]

/-- **The modes of the screening current on the polynomials in the relative bosons** are those
of the vertex operator at the parameter `1 + 1/κ`. -/
theorem scrJ_relOp (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0) {r s : Fin n} (hrs : r ≠ s) (P : FockN n)
    (j : ℤ) :
    scrJ C (pairCharge s r) κ⁻¹ (matrixRoot r s) j (relOp κ B P (1 ⊗ₜ[ℂ] W.vacuum)) =
      relOp κ B (vop (pairCharge s r) (1 + κ⁻¹) j P)
        (1 ⊗ₜ[ℂ] B.op (-1) (matrixRoot r s) W.vacuum) := by
  induction P using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [relOp_C, LinearMap.smul_apply, Module.End.one_apply, map_smul, vop_C, map_smul,
      LinearMap.smul_apply, scrJ_vac_eq C κ hκ hκ' hrs]
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | mul_X P p hP =>
    obtain ⟨l, a⟩ := p
    rw [mul_comm P (X (l, a)), relOp_X_mul, scrJ_rel C κ hκ' hrs, hP, hP, vop_X_mul, map_sub,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, relOp_X_mul]

/-- The creation mode of a root current on the vacuum is not zero. -/
theorem root_vac_ne_zero {r s : Fin n} (hrs : r ≠ s) :
    B.op (-1) (matrixRoot r s) W.vacuum ≠ 0 := by
  intro h
  have h1 := B.comm 1 (-1) (matrixRoot s r) (matrixRoot r s) W.vacuum
  have : Nontrivial (Fin n) := ⟨⟨r, s, hrs⟩⟩
  have hform : form (Fin n) (matrixRoot s r) (matrixRoot r s) = 1 := by
    change form (Fin n) (proj (unit (s, r))) (proj (unit (r, s))) = 1
    rw [DSSln.form_proj_unit, kd, ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_right (fun h' => hrs h'.1.symm), sub_zero]
  rw [h, map_zero, B.vacuum 1 (by norm_num), map_zero, zero_add, B.vacuum _ (by norm_num),
    zero_add, ite_eq_left (by norm_num), hform] at h1
  simp only [Int.cast_one, mul_one, one_smul] at h1
  exact C.nonzero h1.symm

/-- **If the screening operator with coefficients kills a polynomial in the relative bosons**
without the sum of the bosons, on the vacuum, then the zero mode of the vertex operator at the
parameter `1 + 1/κ` kills the polynomial. -/
theorem vop_eq_zero_of_scrTen (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0) {r s : Fin n} (hrs : r ≠ s)
    {P : FockN n} (hP : ∀ l, sumDerivN n l P = 0)
    (h : scrTen (W.toPreVertexAlgebra.toSuper) (pairCharge s r) κ⁻¹
      (B.op (-1) (matrixRoot r s) W.vacuum) (relOp κ B P (1 ⊗ₜ[ℂ] W.vacuum)) = 0) :
    vop (pairCharge s r) (1 + κ⁻¹) 0 P = 0 := by
  rw [scrTen_eq_scrJ C, scrJ_relOp C κ hκ hκ' hrs] at h
  refine eq_zero_of_relOp κ B hκ hκ' (root_vac_ne_zero C hrs) (fun l i => ?_)
    (fun l => sumDerivN_vop (sum_pairCharge s r) _ _ l (hP l)) h
  rw [op_axis_root hrs, B.vacuum _ (by omega), smul_zero]

end Vacuum

end

end VOA.AffineGeneral.MatrixCurrent
