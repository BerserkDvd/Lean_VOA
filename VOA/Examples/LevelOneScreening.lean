/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.FreeSingletBasis
import VOA.Examples.HeisenbergNVertexOperator
import VOA.Examples.MiuraSumBoson
import VOA.Examples.NormalProductCalculus

/-!
# The root currents on the polynomials in the Cartan currents, at level one

Let `B` be currents of `𝔰𝔩_N` at level one on a vertex operator algebra whose conformal vector
is the Sugawara vector of the Cartan subalgebra (`CartanModel`), for instance the simple affine
vertex algebra `L₁(𝔰𝔩_N)`.  A polynomial `P` in the variables `X (m, a)` acts on the module by
the creation modes `−m−1` of the Cartan currents (`creOp`).  The modes of the current of a root
vector `E_rs`, `r ≠ s`, on such a vector of the vacuum are those of a vertex operator on the
polynomials, at `β = 1`:

  `E_rs₍ⱼ₎ (P · 𝟙) = (V₍ⱼ₎ P) · E_rs₍₋₁₎𝟙`,    `V₍ⱼ₎ = vop (pairCharge r s) 1 j`

(`op_root_creOp`).  For `P = 1` this is the statement that the field of `E_rs` is the
exponential of the Cartan currents, which follows from the Cartan form of the conformal vector
(`root_vac`).

Consequently the polynomials killed by the zero modes of the vertex operators of the simple
roots give vectors of weight zero that are killed by the zero modes of the root vectors
`E_{i+1,i}`; such a vector is killed by all the zero modes of the currents
(`fixed_of_lower`).  The polynomials without the sum of the bosons act faithfully on the vacuum
(`eq_zero_of_creOp_vac`).  So in each conformal weight the space of these polynomials is not
larger than the space of the singlets (`finrank_screeningKernel_le`), and for `L₁(𝔰𝔩_N)` the
dimension of the latter, in the weight `d`, is the number of ordered monomials of weight `d` in
the creation modes of `N − 1` fields of weights `2, …, N` (`finrank_screeningKernel_one_le`).

## Main declarations

* `HeisenbergN.pairCharge`, `HeisenbergN.screeningKernel` — the charges of the roots, and the
  polynomials of a given weight, without the sum boson, killed by the screening operators.
* `cre`, `creOp`, `commute_creOp`, `op_axis_creOp` — the action of the polynomials, and the
  Cartan modes on it.
* `op_root_cre`, `root_vac`, `op_root_creOp` — **the root currents are vertex operators.**
* `eq_zero_of_creOp`, `eq_zero_of_creOp_vac` — the action on the vacuum is faithful.
* `fixed_of_lower` — vectors of weight zero killed by the simple lowering operators.
* `finrank_screeningKernel_le`, **`finrank_screeningKernel_one_le`.**
-/

namespace VOA.HeisenbergN

open MvPolynomial

variable {N : ℕ}

/-- The charge of the root `(r, s)` of `𝔰𝔩_N` on the bosons: `1` on the boson `N − 1 − r` and
`−1` on the boson `N − 1 − s`. -/
noncomputable def pairCharge (r s : Fin N) (a : Fin N) : ℂ :=
  (if a = Fin.rev r then 1 else 0) - (if a = Fin.rev s then 1 else 0)

/-- **The kernel of the screening operators in weight `d`**: the polynomials of weight `d`,
killed by the derivatives along the sum of the bosons and by the zero modes of the vertex
operators of the simple roots at the parameter `β`. -/
noncomputable def screeningKernel (N : ℕ) (β : ℂ) (d : ℕ) : Submodule ℂ (FockN N) where
  carrier := {P | P ∈ gradingWN N d ∧ (∀ m, Miura.sumDerivN N m P = 0) ∧
    ∀ i i' : Fin N, i'.val = i.val + 1 → vop (pairCharge i' i) β 0 P = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => map_zero _, fun _ _ _ => map_zero _⟩
  add_mem' := by
    rintro P Q ⟨hP, hP', hP''⟩ ⟨hQ, hQ', hQ''⟩
    exact ⟨Submodule.add_mem _ hP hQ, fun m => by rw [map_add, hP' m, hQ' m, add_zero],
      fun i i' h => by rw [map_add, hP'' i i' h, hQ'' i i' h, add_zero]⟩
  smul_mem' := by
    rintro c P ⟨hP, hP', hP''⟩
    exact ⟨Submodule.smul_mem _ _ hP, fun m => by rw [Derivation.map_smul, hP' m, smul_zero],
      fun i i' h => by rw [map_smul, hP'' i i' h, smul_zero]⟩

theorem mem_screeningKernel {β : ℂ} {d : ℕ} {P : FockN N} :
    P ∈ screeningKernel N β d ↔ P ∈ gradingWN N d ∧ (∀ m, Miura.sumDerivN N m P = 0) ∧
      ∀ i i' : Fin N, i'.val = i.val + 1 → vop (pairCharge i' i) β 0 P = 0 := Iff.rfl

end VOA.HeisenbergN

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl HeisenbergN MvPolynomial Miura
open Sl2SemiInfinite
open Module (End)

noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ## §1  The action of the polynomials -/

section Cartan

variable {v₀ : V} (B : VacuumCurrents (form (Fin n)) 1 v₀)

/-- The creation operator of the variable `X (m, a)`: the mode `−m−1` of the Cartan current of
the diagonal entry `N − 1 − a`. -/
def cre (p : ℕ × Fin n) : End ℂ V := B.op (-(p.1 : ℤ) - 1) (axis (Fin.rev p.2))

theorem cre_comm (p p' : ℕ × Fin n) : cre B p * cre B p' = cre B p' * cre B p := by
  refine LinearMap.ext fun u => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, cre, cre, B.comm, axis_comm, map_zero,
    LinearMap.zero_apply, add_zero, ite_eq_right (by omega), zero_smul, add_zero]

/-- The algebra generated by the creation operators. -/
abbrev creAlg : Subalgebra ℂ (End ℂ V) := Algebra.adjoin ℂ (Set.range (cre B))

instance creAlg_isMulCommutative : IsMulCommutative (creAlg B) :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ _
    exact cre_comm B p p')

open scoped IsMulCommutative in
/-- The evaluation of the polynomials at the creation operators, with values in the algebra
that they generate. -/
def creHom : FockN n →ₐ[ℂ] creAlg B :=
  aeval fun p => (⟨cre B p, Algebra.subset_adjoin ⟨p, rfl⟩⟩ : creAlg B)

/-- **The action of the polynomials**: the evaluation at the creation operators. -/
def creOp : FockN n →ₐ[ℂ] End ℂ V := (creAlg B).val.comp (creHom B)

open scoped IsMulCommutative in
theorem creOp_X (p : ℕ × Fin n) : creOp B (X p) = cre B p := by
  rw [creOp, AlgHom.comp_apply, creHom, aeval_X]
  rfl

theorem creOp_C (c : ℂ) : creOp B (MvPolynomial.C c) = c • (1 : End ℂ V) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

theorem creOp_X_mul (p : ℕ × Fin n) (P : FockN n) (u : V) :
    creOp B (X p * P) u = cre B p (creOp B P u) := by
  rw [map_mul, creOp_X, Module.End.mul_apply]

theorem creOp_mul_X (p : ℕ × Fin n) (P : FockN n) (u : V) :
    creOp B (P * X p) u = creOp B P (cre B p u) := by
  rw [map_mul, creOp_X, Module.End.mul_apply]

/-- An operator that commutes with the creation operators commutes with the action of the
polynomials. -/
theorem commute_creOp {A : End ℂ V} (hA : ∀ p u, A (cre B p u) = cre B p (A u))
    (P : FockN n) (u : V) : A (creOp B P u) = creOp B P (A u) := by
  induction P using MvPolynomial.induction_on generalizing u with
  | C c =>
    rw [creOp_C, LinearMap.smul_apply, Module.End.one_apply, map_smul, LinearMap.smul_apply,
      Module.End.one_apply]
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply, map_add, hP, hQ, LinearMap.add_apply]
  | mul_X P p hP => rw [creOp_mul_X, hP, hA, creOp_mul_X]

theorem op_zero_axis_cre (i : Fin n) (p : ℕ × Fin n) (u : V) :
    B.op 0 (axis i) (cre B p u) = cre B p (B.op 0 (axis i) u) := by
  rw [cre, B.comm, axis_comm, map_zero, LinearMap.zero_apply, add_zero,
    ite_eq_right (by omega), zero_smul, add_zero]

/-- The zero modes of the Cartan currents commute with the action of the polynomials. -/
theorem op_zero_axis_creOp (i : Fin n) (P : FockN n) (u : V) :
    B.op 0 (axis i) (creOp B P u) = creOp B P (B.op 0 (axis i) u) :=
  commute_creOp B (op_zero_axis_cre B i) P u

/-! ## §2  The annihilation modes of the Cartan currents -/

/-- The derivation of the polynomials given by the annihilation mode `l + 1` of the Cartan
current of the diagonal entry `i`. -/
def annDer (l : ℕ) (i : Fin n) : Derivation ℂ (FockN n) (FockN n) :=
  ((l : ℂ) + 1) • (pderiv (l, Fin.rev i) - (n : ℂ)⁻¹ • sumDerivN n l)

omit [NeZero n] in
theorem annDer_apply (l : ℕ) (i : Fin n) (P : FockN n) :
    annDer l i P =
      ((l : ℂ) + 1) • (pderiv (l, Fin.rev i) P - (n : ℂ)⁻¹ • sumDerivN n l P) := rfl

omit [NeZero n] in
theorem annDer_X (l : ℕ) (i : Fin n) (p : ℕ × Fin n) :
    annDer l i (X p) = MvPolynomial.C (if p.1 = l then
      ((l : ℂ) + 1) * ((if p.2 = Fin.rev i then 1 else 0) - (n : ℂ)⁻¹) else 0) := by
  obtain ⟨j, a⟩ := p
  rw [annDer_apply, sumDerivN_X, pderiv_X, Pi.single_apply]
  by_cases hj : j = l
  · subst hj
    by_cases ha : a = Fin.rev i
    · subst ha
      simp [MvPolynomial.smul_eq_C_mul]
    · have h1 : ¬ ((j, a) = (j, Fin.rev i)) := fun h => ha (Prod.mk.inj h).2
      simp [h1, ha, MvPolynomial.smul_eq_C_mul]
  · have h1 : ¬ ((j, a) = (l, Fin.rev i)) := fun h => hj (Prod.mk.inj h).1
    simp [h1, hj]

theorem op_axis_cre (l : ℕ) (i : Fin n) (p : ℕ × Fin n) (u : V) :
    B.op ((l : ℤ) + 1) (axis i) (cre B p u) = cre B p (B.op ((l : ℤ) + 1) (axis i) u) +
      (if p.1 = l then ((l : ℂ) + 1) * ((if p.2 = Fin.rev i then 1 else 0) - (n : ℂ)⁻¹)
        else 0) • u := by
  rw [cre, B.comm, axis_comm, map_zero, LinearMap.zero_apply, add_zero, axis_pair,
    Fintype.card_fin]
  congr 2
  by_cases h : p.1 = l
  · rw [ite_eq_left h, ite_eq_left (by omega), mul_one]
    have e : (Fin.rev p.2 = i) ↔ (p.2 = Fin.rev i) := Fin.rev_eq_iff
    simp only [e]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **The annihilation modes of the Cartan currents act on the polynomials by derivations.** -/
theorem op_axis_creOp (l : ℕ) (i : Fin n) (P : FockN n) (u : V) :
    B.op ((l : ℤ) + 1) (axis i) (creOp B P u) =
      creOp B P (B.op ((l : ℤ) + 1) (axis i) u) + creOp B (annDer l i P) u := by
  induction P using MvPolynomial.induction_on generalizing u with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero, LinearMap.zero_apply,
      add_zero, MvPolynomial.algebraMap_eq, creOp_C, LinearMap.smul_apply, Module.End.one_apply,
      map_smul, LinearMap.smul_apply, Module.End.one_apply]
  | add P Q hP hQ =>
    simp only [map_add, LinearMap.add_apply, hP, hQ]
    abel
  | mul_X P p hP =>
    rw [creOp_mul_X, hP, op_axis_cre, map_add, map_smul, creOp_mul_X, Derivation.leibniz,
      annDer_X, smul_eq_mul, smul_eq_mul, map_add, LinearMap.add_apply,
      mul_comm P (MvPolynomial.C _), ← MvPolynomial.smul_eq_C_mul, map_smul,
      LinearMap.smul_apply, mul_comm (X p), creOp_mul_X]
    abel

/-! ## §3  The action on the vacuum is faithful -/

/-- **A polynomial without the sum of the bosons that kills a nonzero vector killed by the
annihilation modes of the Cartan currents vanishes.** -/
theorem eq_zero_of_creOp {w : V} (hw : w ≠ 0)
    (hann : ∀ (l : ℕ) (i : Fin n), B.op ((l : ℤ) + 1) (axis i) w = 0) :
    ∀ (d : ℕ) (P : FockN n), P.totalDegree = d →
      (∀ m, sumDerivN n m P = 0) → creOp B P w = 0 → P = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P hd hc h0
    have hp : ∀ p : ℕ × Fin n, pderiv p P = 0 := by
      rintro ⟨l, a⟩
      by_contra hne
      refine hne (ih _ (hd ▸ PolynomialDifferentials.degree_partial hne) (pderiv (l, a) P) rfl
        ?_ ?_)
      · intro m
        rw [sumDerivN_apply]
        simp only [pderiv_commN (_, _) (l, a) P]
        rw [← map_sum, ← sumDerivN_apply, hc m, map_zero]
      · have h := op_axis_creOp B l (Fin.rev a) P w
        rw [h0, map_zero, hann l _, map_zero, zero_add, annDer_apply, Fin.rev_rev,
          hc l, smul_zero, sub_zero, map_smul, LinearMap.smul_apply] at h
        exact (smul_eq_zero.mp h.symm).resolve_left (Nat.cast_add_one_ne_zero l)
    rw [PolynomialDifferentials.constant_of_partials hp] at h0 ⊢
    rw [creOp_C, LinearMap.smul_apply, Module.End.one_apply] at h0
    rw [(smul_eq_zero.mp h0).resolve_right hw, map_zero]

/-- **A polynomial without the sum of the bosons that kills the vacuum vanishes.** -/
theorem eq_zero_of_creOp_vac (hv : v₀ ≠ 0) : ∀ (d : ℕ) (P : FockN n), P.totalDegree = d →
    (∀ m, sumDerivN n m P = 0) → creOp B P v₀ = 0 → P = 0 :=
  eq_zero_of_creOp B hv fun l i => B.vacuum _ (by omega) _

/-! ## §4  The modes of the root currents -/

theorem form_root_axis {r s : Fin n} (hrs : r ≠ s) (k : Fin n) :
    form (Fin n) (matrixRoot r s) (axis k) = 0 := by
  have h2 : Matrix.trace (unit (r, s) : Matrix (Fin n) (Fin n) ℂ) = 0 :=
    Matrix.trace_single_eq_of_ne r s 1 hrs
  have h1 : Matrix.trace ((unit (r, s) : Matrix (Fin n) (Fin n) ℂ) * unit (k, k)) = 0 := by
    change Matrix.trace (Matrix.single r s (1 : ℂ) * Matrix.single k k 1) = 0
    by_cases hsk : s = k
    · subst hsk
      rw [Matrix.single_mul_single_same]
      exact Matrix.trace_single_eq_of_ne r s _ hrs
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ hsk, Matrix.trace_zero]
  rw [matrixRoot, axis, pair_proj, proj_val, sub_mul, Matrix.trace_sub, h1, h2, zero_div,
    zero_smul, zero_mul, Matrix.trace_zero, sub_zero]

theorem form_axis_root {r s : Fin n} (hrs : r ≠ s) (k : Fin n) :
    form (Fin n) (axis k) (matrixRoot r s) = 0 := by
  rw [form_apply, Matrix.trace_mul_comm, ← form_apply, form_root_axis hrs]

omit [NeZero n] in
theorem root_rev (r s a : Fin n) : ((root r s (Fin.rev a) : ℤ) : ℂ) = pairCharge r s a := by
  have e1 : (Fin.rev a = r) ↔ (a = Fin.rev r) := Fin.rev_eq_iff
  have e2 : (Fin.rev a = s) ↔ (a = Fin.rev s) := Fin.rev_eq_iff
  simp only [root, pairCharge, Pi.sub_apply, Pi.single_apply, Int.cast_sub, e1, e2]
  split_ifs <;> simp

/-- **The commutator of a mode of a root current with a creation operator.** -/
theorem op_root_cre {r s : Fin n} (hrs : r ≠ s) (j : ℤ) (p : ℕ × Fin n) (u : V) :
    B.op j (matrixRoot r s) (cre B p u) = cre B p (B.op j (matrixRoot r s) u) -
      pairCharge r s p.2 • B.op (j - p.1 - 1) (matrixRoot r s) u := by
  rw [cre, B.comm, form_root_axis hrs, mul_zero, ite_self, zero_smul, add_zero,
    ← lie_skew, axis_root, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
    ← sub_eq_add_neg, root_rev, show j + (-(p.1 : ℤ) - 1) = j - p.1 - 1 by ring]

theorem sum_pairCharge_axis (r s : Fin n) :
    ∑ a, pairCharge r s a • axis (Fin.rev a) = (axis r - axis s : sl (Fin n) ℂ) := by
  simp only [pairCharge, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.rev_rev]

theorem creOp_linX (q : Fin n → ℂ) (l : ℕ) :
    creOp B (linX q l) = B.op (-(l : ℤ) - 1) (∑ a, q a • axis (Fin.rev a)) := by
  simp only [linX, map_sum, map_smul, creOp_X, cre]

theorem sum_root_axis (r s : Fin n) :
    ∑ i, ((root r s i : ℤ) : ℂ) • axis i = (axis r - axis s : sl (Fin n) ℂ) := by
  simp only [root, Pi.sub_apply, Pi.single_apply, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A nonnegative mode of a Cartan current on a mode of a root current on the vacuum. -/
theorem op_axis_root_vac {r s : Fin n} (hrs : r ≠ s) (i : Fin n) (j : ℕ) (k : ℤ) :
    B.op (j : ℤ) (axis i) (B.op k (matrixRoot r s) v₀) =
      ((root r s i : ℤ) : ℂ) • B.op (j + k) (matrixRoot r s) v₀ := by
  rw [B.comm, B.vacuum _ (Int.natCast_nonneg j), map_zero, zero_add, axis_root, map_smul,
    LinearMap.smul_apply, form_axis_root hrs, mul_zero, ite_self, zero_smul, add_zero]

end Cartan

/-! ## §5  The translation and the Cartan quadratic on the modes of a root current -/

section Fields

variable (U : SuperVertexAlgebra V) (H : TranslationCovariant U) (he : ∀ a, a ∈ U.parity 0)
  (A : VacuumCurrents (form (Fin n)) 1 U.vacuum) (hr : Realized U A)

include hr in
omit [NeZero n] in
/-- The translation on a creation mode of a current on the vacuum. -/
theorem T_op_vac (x : sl (Fin n) ℂ) (m : ℕ) :
    H.T (A.op (-(m : ℤ) - 1) x U.vacuum) = ((m : ℂ) + 1) • A.op (-(m : ℤ) - 2) x U.vacuum := by
  have h := NPCalc.mode_T H (A.op (-1) x U.vacuum) (-(m : ℤ) - 1) U.vacuum
  rw [H.vacuum_zero, map_zero, hr, hr] at h
  have h' : H.T (A.op (-(m : ℤ) - 1) x U.vacuum) =
      -((-(m : ℤ) - 1) • A.op (-(m : ℤ) - 1 - 1) x U.vacuum) :=
    eq_neg_of_add_eq_zero_left h.symm
  rw [h', ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul, show -(m : ℤ) - 1 - 1 = -(m : ℤ) - 2 by ring]
  congr 1
  push_cast
  ring

include H he hr in
/-- The zero mode of the square of a Cartan current on a creation mode of a root current on
the vacuum. -/
theorem quad_axis_root {r s : Fin n} (hrs : r ≠ s) (i : Fin n) (m : ℕ) :
    mode (U.Y (A.op (-1) (axis i) (A.op (-1) (axis i) U.vacuum))) 0
        (A.op (-(m : ℤ) - 1) (matrixRoot r s) U.vacuum) =
      (2 : ℂ) • (((root r s i : ℤ) : ℂ) • ∑ l ∈ Finset.range (m + 1),
        A.op (-(l : ℤ) - 1) (axis i)
          (A.op (-((m - l : ℕ) : ℤ) - 1) (matrixRoot r s) U.vacuum)) := by
  have hJ : A.op (-1) (axis i) (A.op (-1) (axis i) U.vacuum) =
      mode (U.Y (A.op (-1) (axis i) U.vacuum)) (-1) (A.op (-1) (axis i) U.vacuum) := by
    rw [hr]
  have hterm : ∀ l : ℕ, A.op (l : ℤ) (axis i) (A.op (-(m : ℤ) - 1) (matrixRoot r s) U.vacuum) =
      ((root r s i : ℤ) : ℂ) • A.op ((l : ℤ) + (-(m : ℤ) - 1)) (matrixRoot r s) U.vacuum :=
    fun l => op_axis_root_vac A hrs i l _
  have hr' : ∀ k x, mode (U.Y (A.op (-1) x U.vacuum)) k = A.op k x := hr
  have hsum : ∀ c : ℤ, c = -1 → ∑ j ∈ Finset.range (m + 1), A.op (c - j) (axis i)
      (A.op (j : ℤ) (axis i) (A.op (-(m : ℤ) - 1) (matrixRoot r s) U.vacuum)) =
        ((root r s i : ℤ) : ℂ) • ∑ l ∈ Finset.range (m + 1), A.op (-(l : ℤ) - 1) (axis i)
          (A.op (-((m - l : ℕ) : ℤ) - 1) (matrixRoot r s) U.vacuum) := by
    rintro c rfl
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [hterm, map_smul, show (l : ℤ) + (-(m : ℤ) - 1) = -((m - l : ℕ) : ℤ) - 1 by omega,
      show (-1 : ℤ) - (l : ℤ) = -(l : ℤ) - 1 by ring]
  rw [hJ, NPCalc.nprod_apply H (he _) (he _) 0 _ (m + 1) (m + 1)]
  · rw [koszul_zero_left, one_smul]
    simp only [hr', zero_add]
    rw [hsum (-1) rfl, hsum (0 - 1) (by norm_num), two_smul]
  · intro j hj
    rw [hr, zero_add, hterm, A.vacuum _ (by omega), smul_zero]
  · intro j hj
    rw [hr, hterm, A.vacuum _ (by omega), smul_zero]

end Fields

/-! ## §6  The root currents are vertex operators -/

section Model

variable {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
  (C : CartanModel W B)

local notation "U" => W.toPreVertexAlgebra.toSuper

include C

/-- The translation on a creation mode of a root current on the vacuum, from the Cartan form of
the conformal vector. -/
theorem stress_root {r s : Fin n} (hrs : r ≠ s) (m : ℕ) :
    ((m : ℂ) + 1) • B.op (-(m : ℤ) - 2) (matrixRoot r s) W.vacuum =
      ∑ l ∈ Finset.range (m + 1), B.op (-(l : ℤ) - 1) (axis r - axis s)
        (B.op (-((m - l : ℕ) : ℤ) - 1) (matrixRoot r s) W.vacuum) := by
  let f : V →ₗ[ℂ] V :=
    { toFun := fun y => mode ((U).Y y) 0 (B.op (-(m : ℤ) - 1) (matrixRoot r s) W.vacuum)
      map_add' := by intros; rw [map_add, mode_add, LinearMap.add_apply]
      map_smul' := by intros; rw [map_smul, mode_smul, LinearMap.smul_apply]; rfl }
  have hL : (Sl2CosetConcrete.voaTranslation W).T
      (B.op (-(m : ℤ) - 1) (matrixRoot r s) W.vacuum) = f W.conformalVector := rfl
  have key : ∀ i : Fin n, f (B.op (-1) (axis i) (B.op (-1) (axis i) W.vacuum)) =
      (2 : ℂ) • (((root r s i : ℤ) : ℂ) • ∑ l ∈ Finset.range (m + 1),
        B.op (-(l : ℤ) - 1) (axis i)
          (B.op (-((m - l : ℕ) : ℤ) - 1) (matrixRoot r s) W.vacuum)) :=
    fun i => quad_axis_root U (Sl2CosetConcrete.voaTranslation W)
      (DSMor.mem_parity_zero_toSuper _) B C.real hrs i m
  have hT : (Sl2CosetConcrete.voaTranslation W).T
      (B.op (-(m : ℤ) - 1) (matrixRoot r s) W.vacuum) =
        ((m : ℂ) + 1) • B.op (-(m : ℤ) - 2) (matrixRoot r s) W.vacuum :=
    T_op_vac U (Sl2CosetConcrete.voaTranslation W) B C.real (matrixRoot r s) m
  rw [← hT, hL, C.stress, cartanState, map_smul, map_sum]
  simp only [key]
  rw [← Finset.smul_sum, inv_smul_smul₀ two_ne_zero]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_root_axis r s, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]

/-- **The creation modes of a root current on the vacuum are the coefficients of the
exponential of the Cartan currents.** -/
theorem root_vac {r s : Fin n} (hrs : r ≠ s) (m : ℕ) :
    creOp B (gam (pairCharge r s) 1 m) (B.op (-1) (matrixRoot r s) W.vacuum) =
      B.op (-(m : ℤ) - 1) (matrixRoot r s) W.vacuum := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      rw [gam_zero, map_one, Module.End.one_apply]
      rfl
    | succ m =>
      have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      refine smul_right_injective V hm ?_
      change ((m : ℂ) + 1) • _ = ((m : ℂ) + 1) • _
      rw [← LinearMap.smul_apply, ← map_smul, gam_succ, one_smul, map_sum, LinearMap.sum_apply,
        show (-((m + 1 : ℕ) : ℤ) - 1) = -(m : ℤ) - 2 by push_cast; ring, stress_root C hrs]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      rw [map_mul, Module.End.mul_apply, ih (m - l) (by omega), creOp_linX, sum_pairCharge_axis]

/-- **The modes of a root current on the polynomials in the Cartan currents are those of the
vertex operator at `β = 1`.** -/
theorem op_root_creOp {r s : Fin n} (hrs : r ≠ s) (P : FockN n) (j : ℤ) :
    B.op j (matrixRoot r s) (creOp B P W.vacuum) =
      creOp B (vop (pairCharge r s) 1 j P) (B.op (-1) (matrixRoot r s) W.vacuum) := by
  induction P using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [creOp_C, LinearMap.smul_apply, Module.End.one_apply, map_smul, vop_C, map_smul,
      LinearMap.smul_apply]
    congr 1
    rcases lt_or_ge j 0 with hj | hj
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) - 1 := ⟨(-j - 1).toNat, by omega⟩
      rw [show -(-(m : ℤ) - 1) - 1 = (m : ℤ) by ring, gamZ_natCast, root_vac C hrs]
    · rw [B.vacuum j hj, gamZ_of_neg _ _ (by omega), map_zero, LinearMap.zero_apply]
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | mul_X P p hP =>
    obtain ⟨l, a⟩ := p
    rw [mul_comm P (X (l, a)), creOp_X_mul, op_root_cre B hrs, hP, hP, vop_X_mul, map_sub,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, creOp_X_mul]

/-! ## §7  Weights -/

theorem cre_mem_grading (p : ℕ × Fin n) {e : ℤ} {u : V} (hu : u ∈ W.grading e) :
    cre B p u ∈ W.grading (e + ((p.1 + 1 : ℕ) : ℤ)) := by
  have h := grade_shift W B C.real C.one (axis (Fin.rev p.2)) (-(p.1 : ℤ) - 1) hu
  rwa [show e - (-(p.1 : ℤ) - 1) = e + ((p.1 + 1 : ℕ) : ℤ) by push_cast; ring] at h

theorem cre_pow_mem_grading (p : ℕ × Fin n) (k : ℕ) {e : ℤ} {u : V} (hu : u ∈ W.grading e) :
    (cre B p ^ k) u ∈ W.grading (e + ((k * (p.1 + 1) : ℕ) : ℤ)) := by
  induction k generalizing e u with
  | zero =>
    rw [pow_zero, Module.End.one_apply, Nat.zero_mul, Nat.cast_zero, add_zero]
    exact hu
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have h := ih (cre_mem_grading C p hu)
    rwa [show e + ((p.1 + 1 : ℕ) : ℤ) + ((k * (p.1 + 1) : ℕ) : ℤ) =
      e + (((k + 1) * (p.1 + 1) : ℕ) : ℤ) by push_cast; ring] at h

theorem creOp_monomial_mem_grading (s : (ℕ × Fin n) →₀ ℕ) {e : ℤ} {u : V}
    (hu : u ∈ W.grading e) :
    creOp B (monomial s 1) u ∈ W.grading (e + ((Finsupp.weight weightFnN s : ℕ) : ℤ)) := by
  induction s using Finsupp.induction_linear generalizing e u with
  | zero =>
    rw [show (monomial (0 : (ℕ × Fin n) →₀ ℕ) (1 : ℂ)) = 1 from rfl, map_one,
      Module.End.one_apply, map_zero, Nat.cast_zero, add_zero]
    exact hu
  | add f g hf hg =>
    have h := hf (hg hu)
    rw [show (monomial (f + g) (1 : ℂ)) = monomial f 1 * monomial g 1 by
      rw [monomial_mul_monomial, mul_one], map_mul, Module.End.mul_apply, map_add, Nat.cast_add]
    rwa [add_assoc, add_comm ((Finsupp.weight weightFnN g : ℕ) : ℤ)] at h
  | single p k =>
    rw [← X_pow_eq_monomial, map_pow, creOp_X, Finsupp.weight_single, smul_eq_mul,
      weightFnN_apply]
    exact cre_pow_mem_grading C p k hu

/-- The action of a polynomial of weight `d` raises the conformal weight by `d`. -/
theorem creOp_mem_grading {d : ℕ} {P : FockN n} (hP : P ∈ gradingWN n d) {e : ℤ} {u : V}
    (hu : u ∈ W.grading e) : creOp B P u ∈ W.grading (e + (d : ℤ)) := by
  rw [← P.support_sum_monomial_coeff, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hw : Finsupp.weight weightFnN s = d := (mem_gradingWN.mp hP) (mem_support_iff.mp hs)
  rw [show monomial s (P.coeff s) = P.coeff s • monomial s (1 : ℂ) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply, ← hw]
  exact Submodule.smul_mem _ _ (creOp_monomial_mem_grading C s hu)

end Model

/-! ## §8  Vectors of weight zero killed by the simple lowering operators -/

omit [NeZero n] in
/-- **A vector of weight zero, in a finite-dimensional stable subspace, that is killed by the
operators `E_{i+1,i}` is killed by all the operators `E_ij`.** -/
theorem fixed_of_lower {A : TypeAWeyl.Action n V} {G : Submodule ℂ V} [FiniteDimensional ℂ G]
    (h : A.Stable G) {v : V} (hv : v ∈ A.space G 0)
    (hl : ∀ i i' : Fin n, i'.val = i.val + 1 → A.E i' i v = 0) : v ∈ A.fixed G := by
  have hw : ∀ i, A.E i i v = 0 := fun i => by
    rw [hv.2 i, Pi.zero_apply, Int.cast_zero, zero_smul]
  have low : ∀ (d : ℕ) (i j : Fin n), i.val = j.val + d + 1 → A.E i j v = 0 := by
    intro d
    induction d with
    | zero => intro i j hij; exact hl j i (by omega)
    | succ d ih =>
      intro i j hij
      have hk : j.val + 1 < n := by have := i.isLt; omega
      have e := A.comm i ⟨j.val + 1, hk⟩ ⟨j.val + 1, hk⟩ j v
      rw [hl j ⟨j.val + 1, hk⟩ rfl, map_zero, ih i ⟨j.val + 1, hk⟩ (by simp only; omega),
        map_zero, ite_eq_left rfl, ite_eq_right (by intro hji; rw [hji] at hij; omega),
        sub_zero, zero_add] at e
      exact e.symm
  have hcas : A.cas v = 0 := by
    rw [Action.cas_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [low (j.val - i.val - 1) j i (by have : i.val < j.val := hij; omega), map_zero]
    · subst hij
      rw [hw, map_zero]
    · rw [A.comm i j j i v, low (i.val - j.val - 1) i j (by have : j.val < i.val := hij; omega),
        map_zero, ite_eq_left rfl, ite_eq_left rfl, hw, hw, sub_zero, add_zero]
  exact h.killed_of_fixed hv (by rw [hcas]; exact Submodule.zero_mem _)

/-! ## §9  The kernel of the screening operators at `β = 1` -/

section Count

variable {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
  (C : CartanModel W B)

local notation "U" => W.toPreVertexAlgebra.toSuper

include C

/-- **A polynomial of the kernel of the screening operators at `β = 1` gives a singlet.** -/
theorem creOp_vac_mem_horizontal {d : ℕ} {P : FockN n} (hP : P ∈ screeningKernel n 1 d) :
    creOp B P W.vacuum ∈ horizontal W B d := by
  obtain ⟨hw, -, hs⟩ := hP
  have hvac : W.vacuum ∈ W.grading 0 := by
    rw [W.vacuum_grade]
    exact Submodule.mem_span_singleton_self _
  have hG : creOp B P W.vacuum ∈ W.grading (d : ℤ) := by
    have h := creOp_mem_grading C hw hvac
    rwa [zero_add] at h
  have hfin : FiniteDimensional ℂ (W.grading (d : ℤ)) := by
    rw [← W.toPreVertexAlgebra.gradingC_intCast]
    exact (U).finrank _
  have hst : (matrixAction B).Stable (W.grading (d : ℤ)) := by
    intro i j v hv
    have h := grade_shift W B C.real C.one (matrixRoot i j) 0 hv
    rwa [sub_zero] at h
  have hsp : creOp B P W.vacuum ∈ (matrixAction B).space (W.grading (d : ℤ)) 0 := by
    refine ⟨hG, fun i => ?_⟩
    change B.op 0 (axis i) _ = _
    rw [op_zero_axis_creOp, B.vacuum 0 le_rfl, map_zero, Pi.zero_apply, Int.cast_zero, zero_smul]
  have hlow : ∀ i i' : Fin n, i'.val = i.val + 1 →
      (matrixAction B).E i' i (creOp B P W.vacuum) = 0 := by
    intro i i' hi
    have hne : i' ≠ i := fun h => by rw [h] at hi; omega
    change B.op 0 (matrixRoot i' i) _ = 0
    rw [op_root_creOp C hne, hs i i' hi, map_zero, LinearMap.zero_apply]
  have hfix := fixed_of_lower hst hsp hlow
  rw [matrixAction_fixed] at hfix
  refine Submodule.mem_inf.mpr ⟨?_, hfix.2⟩
  have h1 := hfix.1
  rwa [← W.toPreVertexAlgebra.gradingC_intCast, Int.cast_natCast] at h1

/-- **The kernel of the screening operators at `β = 1`, in each weight, is not larger than the
space of the singlets.** -/
theorem finrank_screeningKernel_le (d : ℕ) :
    Module.finrank ℂ (screeningKernel n 1 d) ≤ Module.finrank ℂ (horizontal W B d) := by
  let f : screeningKernel n 1 d →ₗ[ℂ] horizontal W B d :=
    LinearMap.codRestrict _
      (((creOp B).toLinearMap.flip W.vacuum) ∘ₗ (screeningKernel n 1 d).subtype)
      (fun P => creOp_vac_mem_horizontal C P.2)
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun P Q h => ?_
  have h' : creOp B (P.1 - Q.1) W.vacuum = 0 := by
    have h2 : creOp B P.1 W.vacuum = creOp B Q.1 W.vacuum := congrArg Subtype.val h
    rw [map_sub, LinearMap.sub_apply, h2, sub_self]
  have hz := eq_zero_of_creOp_vac B C.nonzero _ (P.1 - Q.1) rfl
    (fun m => by rw [map_sub, P.2.2.1 m, Q.2.2.1 m, sub_zero]) h'
  exact Subtype.ext (sub_eq_zero.mp hz)

end Count

/-- **The kernel of the screening operators of `𝔰𝔩_N` at `β = 1`**, `N = r + 2`, in the weight
`d`, has dimension at most the number of ordered monomials of weight `d` in the creation modes
of `N − 1` fields of weights `2, …, N` (`TraceParts r d`). -/
theorem finrank_screeningKernel_one_le (r d : ℕ) :
    Module.finrank ℂ (screeningKernel (r + 2) 1 d) ≤ Nat.card (TraceParts r d) := by
  rw [← simple_singlet_count (n := r) d]
  exact finrank_screeningKernel_le (simple_cartan_model (n := r)) d

end

end VOA.AffineGeneral.MatrixCurrent
