/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LevelOneRelativeHom
import VOA.Examples.WNDegenerate

/-!
# Extremal vectors at level one, and the relative bosons

Let `W` be a vertex operator algebra with currents `B` of `𝔰𝔩_N` at level one whose conformal vector
is the Cartan quadratic (`CartanModel`).  For an integral weight `w` with `∑_i w_i = 0` the vectors
of weight `w` have the energy at least `|w|²/2`, and the space of those with this energy has
dimension one (`CartanModel.ground`).  A nonzero vector `v` of this space is an *extremal vector*
(`Extremal`).  This file repeats for `v` what `Examples.LevelOneScreening`,
`Examples.LevelOneRelative` and `Examples.LevelOneRelativeHom` prove for the vacuum, which is the
case `w = 0`:

* `E_rs₍ⱼ₎ v = 0` for `j ≥ w_s − w_r`, and `v' = E_rs₍w_s−w_r−1₎ v` is not zero;
* the root currents act on the polynomials in the Cartan currents applied to `v` by the modes of the
  vertex operators, with the index shifted by `w_r − w_s` (`op_root_creOp_extremal`);
* every vector of weight `w` is a polynomial in the Cartan currents applied to `v`
  (`exists_creOp_of_weight`);
* a vector of the bosons at level `κ` tensored with `W` that is killed by the derivatives along the
  sum of the bosons and by the positive modes of the diagonal Cartan currents, and on which their
  zero modes are the scalars `w_t`, is a polynomial in the relative bosons applied to `1 ⊗ v`
  (`exists_relOp_of_weight`);
* the modes of the relative bosons on the polynomials in the relative bosons on `1 ⊗ v` are those of
  the bosons at level `α + 1 = κ/(κ + 1)` on the Fock module of the momentum `−(α + 1) w ∘ rev`
  (`relOp_fockCur`).

## Main declarations

* `MatrixCurrent.Extremal`, `exists_extremal`, `extremalDegree`, `Extremal.root_top`,
  `Extremal.next_ne_zero`.
* `op_root_creOp_extremal`, `exists_creOp_of_weight`.
* **`exists_relOp_of_weight`**.
* `relMomentum`, `relMode_weight`, **`relOp_fockCur`.**
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl HeisenbergN MvPolynomial Miura DSSln
open Sl2SemiInfinite WeakModule
open scoped TensorProduct
open Module (End)
open Finset (range)

noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}

/-! ## §1  Extremal vectors -/

variable (W B) in
/-- **An extremal vector** of weight `w`: a nonzero vector of weight `w` and energy `|w|²/2`. -/
structure Extremal (w : Fin n → ℤ) (v : V) : Prop where
  mem : v ∈ sector W B w (groundEnergy w)
  ne_zero : v ≠ 0

/-- Every integral weight whose entries add up to zero has an extremal vector. -/
theorem exists_extremal (C : CartanModel W B) (w : Fin n → ℤ) (hw : ∑ i, w i = 0) :
    ∃ v, Extremal W B w v := by
  have h1 := C.ground w hw
  have h2 : 0 < Module.finrank ℂ (sector W B w (groundEnergy w)) := by rw [h1]; norm_num
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h2
  exact ⟨v.1, v.2, fun h => hv (Subtype.ext h)⟩

/-- The degree of an extremal vector of `W` of weight `μ − w` in `M_w`. -/
def extremalDegree (w μ : Fin n → ℤ) : ℤ :=
  groundEnergy (μ - w) + ∑ i, w i * (μ - w) i + ∑ i, w i * w i

section Lemmas

variable (C : CartanModel W B) {w : Fin n → ℤ} {v : V} (hv : Extremal W B w v)

include hv

theorem Extremal.axis_zero (t : Fin n) : B.op 0 (axis t) v = (w t : ℂ) • v := hv.mem.2 t

include C

theorem Extremal.axis_pos {m : ℤ} (hm : 0 < m) (t : Fin n) : B.op m (axis t) v = 0 :=
  C.below (C.neutral_shift (axis t) m (fun i => axis_comm i t) hv.mem) (by omega)

/-- The large modes of the root currents kill an extremal vector. -/
theorem Extremal.root_top {r s : Fin n} (hrs : r ≠ s) {m : ℤ} (hm : w s - w r ≤ m) :
    B.op m (matrixRoot r s) v = 0 :=
  C.below (C.root_shift r s m hv.mem) (by
    rw [groundEnergy_step w r s hrs]
    omega)

/-- The top nonzero mode of a root current on an extremal vector. -/
theorem Extremal.next_ne_zero {r s : Fin n} (hrs : r ≠ s) :
    B.op (w s - w r - 1) (matrixRoot r s) v ≠ 0 := by
  intro h
  have h1 := B.comm (-(w s - w r - 1)) (w s - w r - 1) (matrixRoot s r) (matrixRoot r s) v
  rw [h, map_zero, hv.root_top C hrs.symm (by omega), map_zero, zero_add, neg_add_cancel,
    ite_eq_left rfl, matrixRoot_lie, ite_eq_left rfl, ite_eq_left rfl, map_sub, LinearMap.sub_apply,
    root_pair hrs.symm] at h1
  have h2 : ∀ k, B.op 0 (matrixRoot k k) v = (w k : ℂ) • v := hv.mem.2
  rw [h2, h2, ← sub_smul, ← add_smul] at h1
  have h3 : (w s : ℂ) - w r + ((-(w s - w r - 1) : ℤ) : ℂ) * 1 * 1 = 1 := by
    push_cast
    ring
  rw [h3, one_smul] at h1
  exact hv.ne_zero h1.symm

/-- **The translation recursion** on the modes of a root current applied to an extremal vector. -/
theorem Extremal.stress {r s : Fin n} (hrs : r ≠ s) (m : ℕ) :
    ((m : ℂ) + 1) • B.op (w s - w r - 1 - (m + 1 : ℕ)) (matrixRoot r s) v =
      ∑ l ∈ range (m + 1), B.op (-(l : ℤ) - 1) (axis r - axis s)
        (B.op (w s - w r - 1 - (m - l : ℕ)) (matrixRoot r s) v) := by
  set h := (axis r - axis s : sl (Fin n) ℂ) with hh
  set e := B.op (-1) (matrixRoot r s) W.vacuum with he
  -- the translate of the state of the root current is a normal ordered product
  have h1 : B.op (-2) (matrixRoot r s) W.vacuum =
      mode (W.Y (B.op (-1) h W.vacuum)) (-1) e := by
    have h2 := stress_root C hrs 0
    rw [Nat.cast_zero, zero_add, one_smul, Finset.sum_range_one] at h2
    rw [show mode (W.Y (B.op (-1) h W.vacuum)) (-1) = B.op (-1) h from C.real (-1) h]
    exact h2
  have h3 : (Sl2CosetConcrete.voaTranslation W).T e = B.op (-2) (matrixRoot r s) W.vacuum := by
    have h4 := T_op_vac _ (Sl2CosetConcrete.voaTranslation W) B C.real (matrixRoot r s) 0
    simpa using h4
  -- its mode of index `k = w_s − w_r − 1 − m` on the extremal vector, in two ways
  set k : ℤ := w s - w r - 1 - m with hk
  have h4 : mode (W.Y (B.op (-2) (matrixRoot r s) W.vacuum)) k v =
      (-(k : ℂ)) • B.op (k - 1) (matrixRoot r s) v := by
    have h5 := act_T_covariance (adjointWeakModule W) e k v
    have h6 : W.L (-1) e = B.op (-2) (matrixRoot r s) W.vacuum := h3
    rw [h6] at h5
    refine h5.trans ?_
    congr 1
    exact LinearMap.congr_fun (C.real (k - 1) (matrixRoot r s)) v
  have hreal : ∀ (x : sl (Fin n) ℂ) (j : ℤ), mode (W.Y (B.op (-1) x W.vacuum)) j = B.op j x :=
    fun x j => C.real j x
  have haxis : ∀ i : ℕ, B.op i h v = if i = 0 then ((w r : ℂ) - w s) • v else 0 := by
    intro i
    rw [hh, map_sub, LinearMap.sub_apply]
    by_cases hi : i = 0
    · subst hi
      rw [Nat.cast_zero, hv.axis_zero, hv.axis_zero, ite_eq_left rfl, sub_smul]
    · rw [hv.axis_pos C (by omega), hv.axis_pos C (by omega), sub_zero, ite_eq_right hi]
  have h7 := product_mode_of_bound (adjointWeakModule W) (B.op (-1) h W.vacuum) e v (-1) k (m + 1)
    (fun i hi => by
      change mode (W.Y e) (k + i) v = 0
      rw [hreal]
      exact hv.root_top C hrs (by omega))
    (fun i hi => by
      change mode (W.Y (B.op (-1) h W.vacuum)) i v = 0
      rw [hreal, haxis, ite_eq_right (by omega)])
  change mode (W.Y (mode (W.Y (B.op (-1) h W.vacuum)) (-1) e)) k v = _ at h7
  rw [← h1, h4] at h7
  have h8 : ∀ i ∈ range (m + 1), ((-1 : ℂ) ^ i * cbz (-1) i) •
      (mode ((adjointWeakModule W).YM (B.op (-1) h W.vacuum)) (-1 - i)
          (mode ((adjointWeakModule W).YM e) (k + i) v) -
        negOnePow (-1) • mode ((adjointWeakModule W).YM e) (-1 + k - i)
          (mode ((adjointWeakModule W).YM (B.op (-1) h W.vacuum)) i v)) =
      B.op (-(i : ℤ) - 1) h (B.op (w s - w r - 1 - (m - i : ℕ)) (matrixRoot r s) v) +
        if i = 0 then ((w r : ℂ) - w s) • B.op (k - 1) (matrixRoot r s) v else 0 := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h9 : (-1 : ℂ) ^ i * cbz (-1) i = 1 := by
      have h3 := LiOp.cbz_neg_succ 0 i
      rw [Nat.cast_zero, neg_zero, zero_sub, add_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one] at h3
      rw [h3, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h10 : negOnePow (-1) = -1 := by
      rw [show (-1 : ℤ) = 0 - 1 by ring, negOnePow_pred, show negOnePow 0 = 1 by simp [negOnePow]]
    change _ • (mode (W.Y (B.op (-1) h W.vacuum)) (-1 - i) (mode (W.Y e) (k + i) v) -
      _ • mode (W.Y e) (-1 + k - i) (mode (W.Y (B.op (-1) h W.vacuum)) i v)) = _
    rw [hreal, hreal, hreal, hreal, haxis, h9, one_smul, h10, neg_one_smul, sub_neg_eq_add,
      show (-1 : ℤ) - i = -(i : ℤ) - 1 by ring,
      show k + (i : ℤ) = w s - w r - 1 - (m - i : ℕ) by push_cast [Nat.cast_sub hi']; omega]
    congr 1
    split_ifs with h0
    · subst h0
      rw [map_smul, show (-1 : ℤ) + k - ((0 : ℕ) : ℤ) = k - 1 by push_cast; ring]
    · rw [map_zero]
  rw [Finset.sum_congr rfl h8, Finset.sum_add_distrib, Finset.sum_ite_eq' (range (m + 1)) 0,
    ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos m))] at h7
  rw [← sub_eq_iff_eq_add.mpr h7, show w s - w r - 1 - ((m + 1 : ℕ) : ℤ) = k - 1 by
    push_cast; ring, ← sub_smul]
  congr 1
  rw [hk]
  push_cast
  ring

/-- **The modes of a root current on an extremal vector** are the coefficients of the exponential of
the Cartan currents on the top one. -/
theorem Extremal.root_vec {r s : Fin n} (hrs : r ≠ s) (m : ℕ) :
    creOp B (gam (pairCharge r s) 1 m) (B.op (w s - w r - 1) (matrixRoot r s) v) =
      B.op (w s - w r - 1 - m) (matrixRoot r s) v := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      rw [gam_zero, map_one, Module.End.one_apply, Nat.cast_zero, sub_zero]
    | succ m =>
      have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      refine smul_right_injective V hm ?_
      change ((m : ℂ) + 1) • _ = ((m : ℂ) + 1) • _
      rw [← LinearMap.smul_apply, ← map_smul, gam_succ, one_smul, map_sum, LinearMap.sum_apply,
        hv.stress C hrs]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      rw [map_mul, Module.End.mul_apply, ih (m - l) (by omega), creOp_linX, sum_pairCharge_axis]

/-- **The root currents on the polynomials in the Cartan currents applied to an extremal vector**:
the modes of the vertex operator at `β = 1`, with the index shifted by `w_r − w_s`. -/
theorem op_root_creOp_extremal {r s : Fin n} (hrs : r ≠ s) (P : FockN n) (j : ℤ) :
    B.op j (matrixRoot r s) (creOp B P v) =
      creOp B (vop (pairCharge r s) 1 (j + (w r - w s)) P)
        (B.op (w s - w r - 1) (matrixRoot r s) v) := by
  induction P using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [creOp_C, LinearMap.smul_apply, Module.End.one_apply, map_smul, vop_C, map_smul,
      LinearMap.smul_apply]
    congr 1
    rcases lt_or_ge j (w s - w r) with hj | hj
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = w s - w r - 1 - m := ⟨(w s - w r - 1 - j).toNat, by omega⟩
      subst hm
      rw [show -(w s - w r - 1 - (m : ℤ) + (w r - w s)) - 1 = (m : ℤ) by ring, gamZ_natCast,
        hv.root_vec C hrs]
    · rw [hv.root_top C hrs hj, gamZ_of_neg _ _ (by omega), map_zero, LinearMap.zero_apply]
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | mul_X P p hP =>
    obtain ⟨l, a⟩ := p
    rw [mul_comm P (X (l, a)), creOp_X_mul, op_root_cre B hrs, hP, hP, vop_X_mul, map_sub,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, creOp_X_mul,
      show j - (l : ℤ) - 1 + (w r - w s) = j + (w r - w s) - l - 1 by ring]

/-- The positive modes of the Cartan currents kill the top mode of a root current on an extremal
vector. -/
theorem Extremal.next_axis_pos {r s : Fin n} (hrs : r ≠ s) (l : ℕ) (t : Fin n) :
    B.op ((l : ℤ) + 1) (axis t) (B.op (w s - w r - 1) (matrixRoot r s) v) = 0 := by
  rw [B.comm, hv.axis_pos C (by omega), map_zero, zero_add, axis_root, map_smul,
    LinearMap.smul_apply, form_axis_root hrs, mul_zero, ite_self, zero_smul, add_zero,
    hv.root_top C hrs (by omega), smul_zero]

omit C in
/-- The entries of the weight of an extremal vector add up to zero. -/
theorem Extremal.sum_eq_zero : ∑ i, w i = 0 := by
  have h1 : B.op 0 (∑ t, axis t) v = ((∑ t, w t : ℤ) : ℂ) • v := by
    rw [map_sum, LinearMap.sum_apply, Int.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun t _ => hv.axis_zero t
  rw [axis_sum, map_zero, LinearMap.zero_apply] at h1
  exact_mod_cast (smul_eq_zero.mp h1.symm).resolve_right hv.ne_zero

end Lemmas

/-! ## §2  The vectors of a weight -/

section Weight

open OscillatorTowers PowerSeries QSeries

variable {r : ℕ} {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (form (Fin (r + 1))) 1 W.vacuum} (C : CartanModel W B)
  {w : Fin (r + 1) → ℤ} {v : V} (hv : Extremal W B w v)

include C hv

theorem creOp_extremal_mem_sector {d : ℕ} {P : FockN (r + 1)}
    (hP : P ∈ centredGrading (r + 1) d) : creOp B P v ∈ sector W B w (groundEnergy w + d) := by
  rw [sector_mem]
  refine ⟨creOp_mem_grading C (mem_centredGrading.mp hP).1 hv.mem.1, fun i => ?_⟩
  rw [op_zero_axis_creOp, hv.axis_zero, map_smul]

/-- **The vectors of a weight and an energy** are the polynomials without the sum of the bosons, in
the creation modes of the Cartan currents, on the extremal vector. -/
theorem exists_creOp_of_sector_weight {d : ℕ} {x : V}
    (hx : x ∈ sector W B w (groundEnergy w + d)) :
    ∃ P ∈ centredGrading (r + 1) d, creOp B P v = x := by
  let g : centredGrading (r + 1) d →ₗ[ℂ] sector W B w (groundEnergy w + d) :=
    LinearMap.codRestrict _
      (((creOp B).toLinearMap.flip v) ∘ₗ (centredGrading (r + 1) d).subtype)
      (fun P => creOp_extremal_mem_sector C hv P.2)
  have hinj : Function.Injective g := by
    intro P Q h
    have h' : creOp B (P.1 - Q.1) v = 0 := by
      have h2 : creOp B P.1 v = creOp B Q.1 v := congrArg Subtype.val h
      rw [map_sub, LinearMap.sub_apply, h2, sub_self]
    have hz := eq_zero_of_creOp B hv.ne_zero (fun l i => hv.axis_pos C (by omega) i) _
      (P.1 - Q.1) rfl
      (fun m => by rw [map_sub, (mem_centredGrading.mp P.2).2 m, (mem_centredGrading.mp Q.2).2 m,
        sub_zero]) h'
    exact Subtype.ext (sub_eq_zero.mp hz)
  have hfin : Module.finrank ℂ (sector W B w (groundEnergy w + d)) =
      Nat.card (Parts (fun _ : Fin r => 0) d) := by
    have h1 := C.sector_dimension w (hv.sum_eq_zero) d
    have h2 := coeff_product (R := ℤ) (fun _ : Fin r => 0) d
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, tower_zero] at h2
    rw [h2] at h1
    exact_mod_cast h1
  have heq : Module.finrank ℂ (centredGrading (r + 1) d) =
      Module.finrank ℂ (sector W B w (groundEnergy w + d)) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
      (hfin ▸ card_parts_le_finrank r d)
  obtain ⟨P, hP⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
    ⟨x, hx⟩
  exact ⟨P.1, P.2, congrArg Subtype.val hP⟩

/-- **The vectors of a weight for the zero modes of the Cartan currents** are the polynomials
without the sum of the bosons, in the creation modes of the Cartan currents, on the extremal
vector. -/
theorem exists_creOp_of_weight {x : V} (hx : ∀ t, B.op 0 (axis t) x = (w t : ℂ) • x) :
    ∃ P : FockN (r + 1), (∀ l, sumDerivN (r + 1) l P = 0) ∧ creOp B P v = x := by
  classical
  have key : ∀ k : ℤ, ∃ P : FockN (r + 1), (∀ l, sumDerivN (r + 1) l P = 0) ∧
      creOp B P v = piHom W k x := by
    intro k
    have hk : piHom W k x ∈ W.grading k := piHom_mem W k x
    have h0 : ∀ t, B.op 0 (axis t) (piHom W k x) = (w t : ℂ) • piHom W k x := fun t => by
      rw [Screening.piHom_comm_of_gradePreserving W (B.op 0 (axis t)) (fun j u hu => by
        have h := grade_shift W B C.real C.one (axis t) 0 hu
        rwa [sub_zero] at h) k x, hx t, map_smul]
    have hsec : piHom W k x ∈ sector W B w k := (sector_mem W B).mpr ⟨hk, h0⟩
    rcases lt_or_ge k (groundEnergy w) with hneg | hpos
    · refine ⟨0, fun l => map_zero _, ?_⟩
      rw [map_zero, LinearMap.zero_apply, C.below hsec hneg]
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hpos)
      obtain ⟨P, hP, e⟩ := exists_creOp_of_sector_weight C hv (d := d) (x := piHom W k x)
        (by rwa [← hd, add_sub_cancel])
      exact ⟨P, (mem_centredGrading.mp hP).2, e⟩
  choose Pk hPk using key
  have e : ∑ k ∈ (DirectSum.decompose W.grading x).support, piHom W k x = x :=
    DirectSum.sum_support_decompose W.grading x
  refine ⟨∑ k ∈ (DirectSum.decompose W.grading x).support, Pk k, fun l => ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => (hPk k).1 l
  · rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun k _ => (hPk k).2, e]

/-- **The vectors without the sum of the bosons of a weight for the diagonal Cartan currents** are
the polynomials in the relative bosons on the extremal vector: for `κ ≠ 0, −1`, a vector of the
bosons at level `κ` tensored with the second factor that is killed by the derivatives along the sum
of the bosons and by the positive modes of the diagonal Cartan currents, and on which their zero
modes are the scalars `w_t`, is `P(φ')(1 ⊗ v)` for a polynomial `P` without the sum of the
bosons. -/
theorem exists_relOp_of_weight (κ : ℂ) (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0)
    {z : FockN (r + 1) ⊗[ℂ] V}
    (hc : ∀ l, (sumDerivN (r + 1) l : FockN (r + 1) →ₗ[ℂ] FockN (r + 1)).rTensor V z = 0)
    (hd : ∀ (t : Fin (r + 1)) (m : ℤ), 0 < m → dgOp κ B t m z = 0)
    (h0 : ∀ t : Fin (r + 1), dgOp κ B t 0 z = (w t : ℂ) • z) :
    ∃ P : FockN (r + 1), (∀ l, sumDerivN (r + 1) l P = 0) ∧
      relOp κ B P (1 ⊗ₜ[ℂ] v) = z := by
  have hc₂ : -(κ + 1)⁻¹ * κ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ')) hκ
  have hz : z ∈ derAnn κ B := mem_derAnn_of_killed κ B hκ hc hd
  have h1 : ∀ t, B.op 0 (axis t) (cf V 0 z) = (w t : ℂ) • cf V 0 z := by
    intro t
    have h := h0 t
    have e : oscθ κ (theta t) 0 = 0 := by
      rw [oscθ]
      exact Finset.sum_eq_zero fun a _ => by rw [oscN_zero, smul_zero]
    rw [dgOp, LinearMap.add_apply, e, LinearMap.rTensor_zero, LinearMap.zero_apply,
      zero_add] at h
    rw [← cf_lTensor, h, map_smul]
  obtain ⟨P₀, hP₀, e₀⟩ := exists_creOp_of_weight C hv h1
  refine ⟨scl (-(κ + 1)⁻¹ * κ)⁻¹ P₀,
    fun l => by rw [sumDerivN_scl, hP₀ l, map_zero, smul_zero], ?_⟩
  have hz' : relOp κ B (scl (-(κ + 1)⁻¹ * κ)⁻¹ P₀) (1 ⊗ₜ[ℂ] v) ∈ derAnn κ B :=
    mem_derAnn_of_killed κ B hκ (fun l => sumDeriv_relOp_tmul κ B l _ _)
      (fun t m hm => dgOp_relOp_tmul κ B t hm.le _ (hv.axis_pos C hm t))
  have hcf : cf V 0 (relOp κ B (scl (-(κ + 1)⁻¹ * κ)⁻¹ P₀) (1 ⊗ₜ[ℂ] v)) =
      cf V 0 z := by
    rw [cf_zero_relOp, scl_scl, inv_mul_cancel₀ hc₂, scl_one, cf_tmul, coeff_one_zero,
      one_smul, e₀]
  exact sub_eq_zero.mp (eq_zero_of_derAnn κ B (Submodule.sub_mem _ hz' hz)
    (by rw [map_sub, hcf, sub_self]))

end Weight

/-! ## §3  The Fock modules in the relative bosons -/

section Fock

omit W B

variable {v₀ : V} (κ : ℂ) (B : VacuumCurrents (form (Fin n)) 1 v₀)

/-- The momentum of the relative bosons on `1 ⊗ v`, for a vector `v` of weight `w`: it is
`−(α + 1) w ∘ rev`. -/
abbrev relMomentum (α : ℂ) (w : Fin n → ℤ) : Fin n → ℂ :=
  Miura.momentum α fun a => -w (Fin.rev a)

variable {B}

/-- The nonnegative modes of the relative bosons on a vector of weight `w`, up to a constant `c`,
that is killed by the positive modes of the Cartan currents. -/
theorem relMode_weight {α : ℂ} (hrel : (α + 1) * (κ + 1) = κ) (hκ' : κ + 1 ≠ 0) {w : Fin n → ℤ}
    {c : ℂ} {v : V} (hz : ∀ t, B.op 0 (axis t) v = ((w t : ℂ) - c) • v)
    (hp : ∀ m : ℤ, 0 < m → ∀ t, B.op m (axis t) v = 0) {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) {m : ℤ}
    (hm : 0 ≤ m) :
    relMode κ B θ m (1 ⊗ₜ[ℂ] v) =
      if m = 0 then (∑ a, θ a * relMomentum α w a) • (1 ⊗ₜ[ℂ] v) else 0 := by
  have h1 : B.op m (cartanElt θ) v =
      if m = 0 then (∑ a, θ a * (w (Fin.rev a) : ℂ)) • v else 0 := by
    rw [cartanElt, map_sum, LinearMap.sum_apply]
    by_cases h0 : m = 0
    · subst h0
      have h2 : ∑ a, θ a * (w (Fin.rev a) : ℂ) = ∑ a, θ a * ((w (Fin.rev a) : ℂ) - c) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hθ, zero_mul, sub_zero]
      rw [ite_eq_left rfl, h2, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, LinearMap.smul_apply, hz, smul_smul]
    · rw [ite_eq_right h0]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smul, LinearMap.smul_apply, hp m (by omega), smul_zero]
  rw [relMode_tmul, oscθ_vacuum κ θ hm, h1, TensorProduct.zero_tmul, zero_sub]
  split_ifs with h0
  · have hα : α + 1 = κ * (κ + 1)⁻¹ := by
      field_simp
      exact hrel
    rw [TensorProduct.tmul_smul, ← smul_neg, ← neg_smul, smul_smul, smul_smul]
    congr 1
    simp only [Miura.momentum, hα, Finset.mul_sum, Int.cast_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · rw [TensorProduct.tmul_zero, smul_zero, neg_zero, smul_zero]

/-- **The modes of a boson on the Fock module of the momentum `−(α + 1) w ∘ rev`**, at the level
`α + 1 = κ / (κ + 1)`, go to the modes of the relative boson, on the polynomials in the relative
bosons on a vector of weight `w` killed by the positive modes of the Cartan currents. -/
theorem relOp_fockCur {α : ℂ} (hrel : (α + 1) * (κ + 1) = κ) (hκ' : κ + 1 ≠ 0) {w : Fin n → ℤ}
    {c : ℂ} {v : V} (hz : ∀ t, B.op 0 (axis t) v = ((w t : ℂ) - c) • v)
    (hp : ∀ m : ℤ, 0 < m → ∀ t, B.op m (axis t) v = 0) {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) (m : ℤ)
    (x : FockN n) :
    relOp κ B (fockCur α (relMomentum α w) θ m x) (1 ⊗ₜ[ℂ] v) =
      relMode κ B θ m (relOp κ B x (1 ⊗ₜ[ℂ] v)) := by
  have e : ∀ y : FockN n, fockCur α (relMomentum α w) θ m y = oscθ (α + 1) θ m y +
      if m = 0 then (∑ a, θ a * relMomentum α w a) • y else 0 := fun y =>
    fockCur_eq α (relMomentum α w) θ m y
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(j : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rw [e, ite_eq_right (by omega), add_zero, oscθ_creation, show bpoly θ j = linX θ j from rfl,
      map_mul, Module.End.mul_apply, relOp_linX κ B hθ]
  · induction x using MvPolynomial.induction_on with
    | C c' =>
      have h1 : (MvPolynomial.C c' : FockN n) = c' • (1 : FockN n) := by
        rw [MvPolynomial.smul_eq_C_mul, mul_one]
      rw [e, h1, map_smul, oscθ_vacuum _ θ hm, smul_zero, zero_add, map_smul,
        LinearMap.smul_apply, map_one, Module.End.one_apply, map_smul,
        relMode_weight κ hrel hκ' hz hp hθ hm]
      split_ifs
      · rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_one,
          Module.End.one_apply, smul_comm]
      · rw [map_zero, LinearMap.zero_apply, smul_zero]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
    | mul_X x p hx =>
      rw [e] at hx ⊢
      rw [mul_comm x (X p), oscθ_X_mul, relOp_X_mul, relMode_rel κ B hrel hκ' hθ m p, ← hx]
      simp only [map_add, LinearMap.add_apply, relOp_X_mul, map_smul, LinearMap.smul_apply]
      split_ifs <;> simp only [map_smul, LinearMap.smul_apply, relOp_X_mul, map_zero,
        LinearMap.zero_apply, zero_smul, add_zero]
      abel

end Fock

end

end VOA.AffineGeneral.MatrixCurrent
