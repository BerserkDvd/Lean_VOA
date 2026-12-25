/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MiuraFock
import VOA.Examples.TypeACosetRelative

/-!
# Degenerate modules of `W_N`: the free field construction

Let `N = n + 2`, let `κ = α + 1 ≠ 0` be the level of the bosons `J_a`, and let `ν : Fin N → ℤ` be
an integral weight.  On the Fock module of momentum `p = κν` the screening operator of the
neighbouring bosons `a, b = a + 1` is the mode `V₍ₘ₎`, `m = ν_a − ν_b`, of the vertex operator of
charge `e_a − e_b` (`Examples.MiuraFock`).  The **degenerate module** `T_ν` of `W_N` is the joint
kernel of the screening operators on the polynomials without the sum of the bosons:

  `T_ν = {P | ∂_l P = 0 for the sum of the bosons, V₍ν_a − ν_{a+1}₎ P = 0 for all a}`.

It is a module of `W_N` (`Miura.degenerateModule`), since the screening operators and the modes of
the sum of the bosons commute with `W_N`.  For `ν = 0` it contains `W_N` itself.  If `ν` is dominant
(`ν_a ≥ ν_{a+1}`) it contains the highest weight vector `1`.

The highest weight of a Fock module is explicit (`gen_top_mode`, `sum_hwCoeff`).  Let `W^(r)`,
`1 ≤ r ≤ N`, be the generators of `W_N × Heisenberg` (`Miura.gen`), the coefficients in

  `(α∂ + J_{N−1}) ⋯ (α∂ + J_0) = ∑_r W^(r) (α∂)^{N−r}`,

with the derivatives on the right.  On the vector `1` of the Fock module of momentum `p` the mode of
`W^(r)` of degree zero is a scalar `c_{N−r}`, the modes that lower the degree are zero, and

  `∑_j c_j x (x − α) ⋯ (x − (j − 1)α) = ∏_a (x + p_a − a α)`.

## Main declarations

* `Miura.degenerate`, `mem_degenerate`, `one_mem_degenerate`.
* `Miura.sumDerivN_intertwines` — the derivatives along the sum of the bosons commute with `W_N`.
* `Miura.wFock`, `Miura.degenerateSub`, **`Miura.degenerateModule`**.
* `Miura.eq_degenerate_of_stable`, `Miura.dualWeight`, `Miura.dualWeight_dominant`.
* `Miura.hwCoeff`, **`gen_top_mode`**, **`sum_hwCoeff`** — the highest weight.

## References
* T. Arakawa, T. Creutzig and A. Linshaw, *W-algebras as coset vertex algebras*, Invent. Math. 218
  (2019) 145–195, arXiv:1801.03822, Proposition 7.2.
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536, formula (3.16).
-/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

variable {N : ℕ} (α : ℂ) (hα : α + 1 ≠ 0)

/-! ## §1  The sum of the bosons commutes with `W_N` -/

theorem sumDerivN_pderiv (l : ℕ) (i : ℕ × Fin N) (x : FockN N) :
    sumDerivN N l (pderiv i x) = pderiv i (sumDerivN N l x) := by
  rw [sumDerivN_apply, sumDerivN_apply, map_sum]
  exact Finset.sum_congr rfl fun b _ => pderiv_commN _ _ _

/-- The derivatives along the sum of the bosons commute with the modes of a current that is
orthogonal to it. -/
theorem sumDerivN_fockCur (p : Fin N → ℂ) {θ : Fin N → ℂ} (hθ : ∑ a, θ a = 0) (l : ℕ) (n : ℤ)
    (x : FockN N) :
    sumDerivN N l (fockCur α p θ n x) = fockCur α p θ n (sumDerivN N l x) := by
  rw [fockCur_eq, fockCur_eq, map_add]
  congr 1
  · rcases lt_or_ge n 0 with hn | hn
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - r := ⟨(-n - 1).toNat, by omega⟩
      rw [oscQ_neg, oscQ_neg, Derivation.leibniz, ← DSSln.bpoly_eq_linX,
        DSSln.sumDerivN_bpoly hθ, smul_zero, add_zero, smul_eq_mul]
    · simp only [oscQ, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Derivation.map_smul]
      congr 1
      rcases hn.eq_or_lt with h0 | h0
      · subst h0
        rw [oscN_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      · have h1 : ∀ y : FockN N, oscN N (α + 1) a n y =
            ((n : ℂ) * (α + 1)) • pderiv ((n - 1).toNat, a) y := fun y => by
          rw [oscN_apply_pos N _ _ h0, smul_smul]
        rw [h1, h1, Derivation.map_smul, sumDerivN_pderiv]
  · split_ifs
    · rw [Derivation.map_smul]
    · rw [map_zero]

/-- **The derivatives along the sum of the bosons commute with `W_N`** on every Fock module. -/
theorem sumDerivN_intertwines (n : ℕ) (p : Fin (n + 2) → ℂ) (l : ℕ) {u : FockN (n + 2)}
    (hu : u ∈ wSubmodule α hα (n + 2)) (k : ℤ) (x : FockN (n + 2)) :
    sumDerivN (n + 2) l (mode ((fock α hα p).YM u) k x) =
      mode ((fock α hα p).YM u) k (sumDerivN (n + 2) l x) := by
  refine (wSubmodule_le_of_currents α hα n (vacuum_mem_intertwined _ _ _)
    (fun _ hu _ hv k => product_mem_intertwined hu hv k) ?_ : wSubmodule α hα (n + 2) ≤
      intertwined (fock α hα p) (fock α hα p) (sumDerivN (n + 2) l).toLinearMap) hu k x
  intro θ hθ k x
  rw [fock_currentStateN]
  exact sumDerivN_fockCur α p hθ l k x

/-! ## §2  The degenerate modules -/

/-- **The degenerate module `T_ν`**, as a space of polynomials: the joint kernel of the screening
operators, on the polynomials without the sum of the bosons. -/
def degenerate (ν : Fin N → ℤ) : Submodule ℂ (FockN N) :=
  centred N ⊓ ⨅ (a : Fin N) (b : Fin N) (_ : b.val = a.val + 1),
    LinearMap.ker (vop (pairQ a b) (α + 1)⁻¹ (ν a - ν b))

theorem mem_degenerate {ν : Fin N → ℤ} {P : FockN N} : P ∈ degenerate α ν ↔
    (∀ l, sumDerivN N l P = 0) ∧
      ∀ a b : Fin N, b.val = a.val + 1 → vop (pairQ a b) (α + 1)⁻¹ (ν a - ν b) P = 0 := by
  simp only [degenerate, Submodule.mem_inf, mem_centred, Submodule.mem_iInf, LinearMap.mem_ker]

/-- For a dominant weight the degenerate module contains the vector `1`. -/
theorem one_mem_degenerate {ν : Fin N → ℤ} (hν : ∀ a b : Fin N, b.val = a.val + 1 → ν b ≤ ν a) :
    (1 : FockN N) ∈ degenerate α ν := by
  refine (mem_degenerate α).mpr ⟨fun l => Derivation.map_one_eq_zero _, fun a b hab => ?_⟩
  exact vop_one_of_nonneg _ _ (sub_nonneg.mpr (hν a b hab))

/-- The momentum `κν`. -/
def momentum (ν : Fin N → ℤ) (a : Fin N) : ℂ := (α + 1) * ν a

/-- **The Fock module of momentum `p` as a module of `W_N`.** -/
def wFock (n : ℕ) (p : Fin (n + 2) → ℂ) :
    WeakModule (wAlgebra α hα (n + 2) (by omega)) (FockN (n + 2)) :=
  ((fock α hα p).comap (φ := (subalgebra α hα (n + 2)).carrier.subtype)
    (W := algebra α hα (n + 2)) ⟨rfl, fun _ _ _ => rfl⟩).comap
      (wAlgebra_isVOAHom α hα (n + 2) (by omega))

theorem wFock_mode (n : ℕ) (p : Fin (n + 2) → ℂ)
    (u : ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1}) (k : ℤ) :
    mode ((wFock α hα n p).YM u) k =
      mode ((fock α hα p).YM ((u : (subalgebra α hα (n + 2)).carrier) : FockN (n + 2))) k := rfl

theorem coe_mem_wSubmodule (n : ℕ)
    (u : ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1}) :
    ((u : (subalgebra α hα (n + 2)).carrier) : FockN (n + 2)) ∈ wSubmodule α hα (n + 2) :=
  ⟨u.1, u.2, rfl⟩

/-- The modes of the states of `W_N` preserve the degenerate module. -/
theorem mode_mem_degenerate (n : ℕ) (ν : Fin (n + 2) → ℤ) {u : FockN (n + 2)}
    (hu : u ∈ wSubmodule α hα (n + 2)) (k : ℤ) {P : FockN (n + 2)} (hP : P ∈ degenerate α ν) :
    mode ((fock α hα (momentum α ν)).YM u) k P ∈ degenerate α ν := by
  rw [mem_degenerate] at hP ⊢
  refine ⟨fun l => ?_, fun a b hab => ?_⟩
  · rw [sumDerivN_intertwines α hα n _ l hu, hP.1 l, map_zero]
  · rw [screening_intertwines α hα n _ hab _ (by rw [momentum, momentum]; push_cast; ring) hu,
      hP.2 a b hab, map_zero]

/-- The degenerate module as a submodule of the Fock module of momentum `κν`. -/
def degenerateSub (n : ℕ) (ν : Fin (n + 2) → ℤ) : Submodule' (wFock α hα n (momentum α ν)) where
  carrier := degenerate α ν
  act_mem u k _ hx := mode_mem_degenerate α hα n ν (coe_mem_wSubmodule α hα n u) k hx

/-- **The degenerate module `T_ν` of `W_N`**, by free fields. -/
def degenerateModule (n : ℕ) (ν : Fin (n + 2) → ℤ) :
    WeakModule (wAlgebra α hα (n + 2) (by omega)) (degenerate α ν) :=
  (degenerateSub α hα n ν).toWeakModule

theorem degenerateModule_mode (n : ℕ) (ν : Fin (n + 2) → ℤ)
    (u : ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1}) (k : ℤ)
    (x : degenerate α ν) :
    ((mode ((degenerateModule α hα n ν).YM u) k x : degenerate α ν) : FockN (n + 2)) =
      mode ((fock α hα (momentum α ν)).YM
        ((u : (subalgebra α hα (n + 2)).carrier) : FockN (n + 2))) k x := rfl

variable {α} in
/-- **A nonzero space of vectors of an irreducible degenerate module that is stable under `W_N`** is
the whole module. -/
theorem eq_degenerate_of_stable {n : ℕ}
    {ν : Fin (n + 2) → ℤ} (hirr : (degenerateModule α hα n ν).IsIrreducible)
    {R : Submodule ℂ (FockN (n + 2))} (hle : R ≤ degenerate α ν)
    (hst : ∀ P ∈ wSubmodule α hα (n + 2), ∀ (m : ℤ), ∀ Q ∈ R,
      mode ((fock α hα (momentum α ν)).YM P) m Q ∈ R) (hne : R ≠ ⊥) : R = degenerate α ν := by
  let S : Submodule' (degenerateModule α hα n ν) :=
    { carrier := R.comap (degenerate α ν).subtype
      act_mem := fun u m x hx => by
        change ((mode ((degenerateModule α hα n ν).YM u) m x : degenerate α ν) : FockN (n + 2)) ∈ R
        rw [degenerateModule_mode]
        exact hst _ (coe_mem_wSubmodule α hα n u) m _ hx }
  refine le_antisymm hle fun P hP => ?_
  rcases hirr.2 S with h | h
  · exfalso
    refine hne ((Submodule.eq_bot_iff _).mpr fun Q hQ => ?_)
    have h1 : (⟨Q, hle hQ⟩ : degenerate α ν) ∈ S.carrier := hQ
    rw [h, Submodule.mem_bot] at h1
    exact congrArg Subtype.val h1
  · have h1 : (⟨P, hP⟩ : degenerate α ν) ∈ S.carrier := h ▸ Submodule.mem_top
    exact h1

/-- The positive modes of the bosons add up to zero on a polynomial without the sum of the
bosons. -/
theorem sum_oscN_eq_zero {N : ℕ} (κ : ℂ) {y : FockN N} (hy : ∀ m, sumDerivN N m y = 0) (m : ℕ) :
    ∑ a, oscN N κ a ((m : ℤ) + 1) y = 0 := by
  have h : ∀ a, oscN N κ a ((m : ℤ) + 1) y = (((m : ℤ) + 1 : ℤ) : ℂ) • κ • pderiv (m, a) y
    := fun a => by
    rw [oscN_apply_pos N κ a (by omega), show ((m : ℤ) + 1 - 1).toNat = m by omega]
  simp only [h, ← Finset.smul_sum]
  rw [← sumDerivN_apply, hy, smul_zero, smul_zero]

/-- **The label `ν = −μ ∘ rev`** of the degenerate module that belongs to a weight `μ` of `𝔰𝔩_N`:
the bosons are numbered in the opposite order. -/
abbrev dualWeight {N : ℕ} (μ : Fin N → ℤ) (a : Fin N) : ℤ := -μ (Fin.rev a)

theorem dualWeight_apply {N : ℕ} (μ : Fin N → ℤ) (t : Fin N) :
    dualWeight μ t = -μ (Fin.rev t) := rfl

theorem dualWeight_dualWeight {N : ℕ} (μ : Fin N → ℤ) : dualWeight (dualWeight μ) = μ :=
  funext fun t => by rw [dualWeight_apply, dualWeight_apply, Fin.rev_rev, neg_neg]

theorem dualWeight_zero {N : ℕ} : dualWeight (0 : Fin N → ℤ) = 0 := funext fun _ => neg_zero

/-- The label of a dominant weight is dominant. -/
theorem dualWeight_dominant {N : ℕ} {μ : Fin N → ℤ} (hdom : ∀ r s : Fin N, r < s → μ s ≤ μ r)
    (a b : Fin N) (hab : b.val = a.val + 1) : dualWeight μ b ≤ dualWeight μ a := by
  have h := hdom (Fin.rev b) (Fin.rev a) (Fin.rev_lt_rev.mpr (by rw [Fin.lt_def]; omega))
  simp only [dualWeight]
  omega

/-! ## §3  The highest weight -/

/-- The eigenvalues of the coefficients of `(t + ξ_{L−1} + α∂) ⋯ (t + ξ_0 + α∂) 1` on the highest
weight vector, for currents `ξ_a` with the zero modes `π_a`. -/
def hwCoeff (π : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, j => if j = 0 then 1 else 0
  | L + 1, j => (if j = 0 then 0 else hwCoeff π L (j - 1)) +
      (π L - α * ((L : ℂ) - j)) * hwCoeff π L j

theorem hwCoeff_eq_zero (π : ℕ → ℂ) : ∀ L j : ℕ, L < j → hwCoeff α π L j = 0
  | 0, j, h => by rw [hwCoeff, ite_eq_right (by omega)]
  | L + 1, j, h => by
    rw [hwCoeff, ite_eq_right (by omega), hwCoeff_eq_zero π L _ (by omega),
      hwCoeff_eq_zero π L _ (by omega), mul_zero, add_zero]

/-- **The generating function of the highest weight**:
`∑_j c_j x (x − α) ⋯ (x − (j − 1)α) = ∏_{a < L} (x + π_a − aα)`. -/
theorem sum_hwCoeff (π : ℕ → ℂ) (x : ℂ) (L : ℕ) :
    ∑ j ∈ range (L + 1), hwCoeff α π L j * ∏ i ∈ range j, (x - i * α) =
      ∏ a ∈ range L, (x + π a - a * α) := by
  induction L with
  | zero => simp [hwCoeff]
  | succ L ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.sum_mul]
    have h1 : ∀ j ∈ range (L + 1 + 1), hwCoeff α π (L + 1) j * ∏ i ∈ range j, (x - i * α) =
        (if j = 0 then 0 else hwCoeff α π L (j - 1)) * ∏ i ∈ range j, (x - i * α) +
          (π L - α * ((L : ℂ) - j)) * hwCoeff α π L j * ∏ i ∈ range j, (x - i * α) := by
      intro j _
      rw [hwCoeff, add_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => (π L - α * ((L : ℂ) - j)) * hwCoeff α π L j *
        ∏ i ∈ range j, (x - i * α)), hwCoeff_eq_zero α π L (L + 1) (Nat.lt_succ_self L), mul_zero,
      zero_mul, add_zero, Finset.sum_range_succ', ite_eq_left rfl, zero_mul, add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, Finset.prod_range_succ]
    ring

/-- The modes of the coefficients of the product on the highest weight vector `1` of a Fock module,
for a sequence `ξ` of currents with the zero modes `π`. -/
theorem tseq_mode_one (p : Fin N → ℂ) (ξ : ℕ → FockN N) (π : ℕ → ℂ)
    (h1 : ∀ a v, mode ((ambient α hα N).Y (ξ a)) (-1) v = ξ a * v)
    (h2 : ∀ (a i : ℕ), mode ((fock α hα p).YM (ξ a)) i 1 = if i = 0 then π a • 1 else 0)
    (L : ℕ) : ∀ j : ℕ, j ≤ L →
      (∀ k : ℤ, (L : ℤ) - j ≤ k →
        mode ((fock α hα p).YM (MiuraStep.tseq (dN N) α ξ L j)) k 1 = 0) ∧
      mode ((fock α hα p).YM (MiuraStep.tseq (dN N) α ξ L j)) ((L : ℤ) - j - 1) 1 =
        hwCoeff α π L j • 1 := by
  induction L with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    have h3 : (fock α hα p).YM (MiuraStep.tseq (dN N) α ξ 0 0) = 1 := (fock α hα p).vacuum_YM
    constructor
    · intro k hk
      rw [h3, mode_one, ite_eq_right (by push_cast at hk; omega), LinearMap.zero_apply]
    · rw [h3, mode_one, ite_eq_left (by norm_num), hwCoeff, ite_eq_left rfl, one_smul]
      rfl
  | succ L ih =>
    intro j hj
    -- the recursion on the modes `k ≥ L − j` with `j ≤ L`
    have hprod : j ≤ L → ∀ k : ℤ, (L : ℤ) - j ≤ k →
        mode ((fock α hα p).YM (ξ L * MiuraStep.tseq (dN N) α ξ L j)) k 1 =
          π L • mode ((fock α hα p).YM (MiuraStep.tseq (dN N) α ξ L j)) (k - 1) 1 := by
      intro hjL k hk
      obtain ⟨I₀, hI⟩ := product_mode (fock α hα p) (ξ L) (MiuraStep.tseq (dN N) α ξ L j) 1 (-1) k
      rw [← h1, hI (I₀ + 1) (Nat.le_succ _), Finset.sum_eq_single 0]
      · have h4 : negOnePow (-1) = -1 := by
          rw [show (-1 : ℤ) = 0 - 1 by ring, negOnePow_pred,
            show negOnePow 0 = 1 by simp [negOnePow]]
        rw [(ih j hjL).1 _ (by push_cast; omega), map_zero, h2, ite_eq_left rfl, map_smul, h4,
          Nat.cast_zero, cbz_zero, pow_zero, mul_one, one_smul, zero_sub, neg_one_smul, neg_neg,
          sub_zero, show (-1 : ℤ) + k = k - 1 by ring]
      · intro i _ hi
        rw [(ih j hjL).1 _ (by omega), map_zero, h2, ite_eq_right hi, map_zero, smul_zero, sub_zero,
          smul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    have hder : ∀ (u : FockN N) (k : ℤ), mode ((fock α hα p).YM (dN N u)) k 1 =
        (-(k : ℂ)) • mode ((fock α hα p).YM u) (k - 1) 1 := by
      intro u k
      have h3 := act_T_covariance (fock α hα p) u k 1
      have h4 : (ambient α hα N).L (-1) u = dN N u :=
        backgroundChargeVOA_L_neg_one_apply N (α + 1) hα (lam α N) u
      rwa [h4] at h3
    have hsplit : ∀ k : ℤ, mode ((fock α hα p).YM (MiuraStep.tseq (dN N) α ξ (L + 1) j)) k 1 =
        mode ((fock α hα p).YM (if j = 0 then 0 else MiuraStep.tseq (dN N) α ξ L (j - 1))) k 1 +
          mode ((fock α hα p).YM (ξ L * MiuraStep.tseq (dN N) α ξ L j)) k 1 +
          α • mode ((fock α hα p).YM (dN N (MiuraStep.tseq (dN N) α ξ L j))) k 1 := by
      intro k
      rw [MiuraStep.tseq_succ, MiuraStep.tstep, map_add, map_add, map_smul]
      rfl
    by_cases hjL : j ≤ L
    · constructor
      · intro k hk
        rw [hsplit, hprod hjL k (by push_cast at hk; omega), hder,
          (ih j hjL).1 _ (by push_cast at hk; omega), smul_zero, smul_zero, smul_zero, add_zero,
          add_zero]
        split_ifs with h0
        · rw [map_zero, mode_zero, LinearMap.zero_apply]
        · exact (ih (j - 1) (by omega)).1 _ (by push_cast at hk; omega)
      · rw [hsplit, hprod hjL _ (by push_cast; omega), hder,
          show ((L + 1 : ℕ) : ℤ) - j - 1 - 1 = (L : ℤ) - j - 1 by push_cast; ring,
          (ih j hjL).2, hwCoeff, add_smul]
        have h5 : mode ((fock α hα p).YM
            (if j = 0 then 0 else MiuraStep.tseq (dN N) α ξ L (j - 1)))
              (((L + 1 : ℕ) : ℤ) - j - 1) 1 =
            (if j = 0 then 0 else hwCoeff α π L (j - 1)) • (1 : FockN N) := by
          split_ifs with h0
          · rw [map_zero, mode_zero, LinearMap.zero_apply, zero_smul]
          · rw [← (ih (j - 1) (by omega)).2]
            congr 2
            push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0)]
            ring
        rw [h5, add_assoc]
        congr 1
        push_cast
        module
    · obtain rfl : j = L + 1 := by omega
      have h6 : MiuraStep.tseq (dN N) α ξ (L + 1) (L + 1) = 1 := MiuraStep.tseq_self _ _ _ _
      have h7 : (fock α hα p).YM (1 : FockN N) = 1 := (fock α hα p).vacuum_YM
      have h8 : hwCoeff α π (L + 1) (L + 1) = 1 := by
        have h9 : ∀ M, hwCoeff α π M M = 1 := by
          intro M
          induction M with
          | zero => rw [hwCoeff, ite_eq_left rfl]
          | succ M ihM =>
            rw [hwCoeff, ite_eq_right (Nat.succ_ne_zero M), Nat.add_sub_cancel, ihM,
              hwCoeff_eq_zero α π M _ (Nat.lt_succ_self M), mul_zero, add_zero]
        exact h9 _
      rw [h6, h7, h8]
      constructor
      · intro k hk
        rw [mode_one, ite_eq_right (by push_cast at hk; omega), LinearMap.zero_apply]
      · rw [mode_one, ite_eq_left (by push_cast; ring), one_smul]
        rfl

/-- **The highest weight of the Fock module.**  On the vector `1` of the Fock module of momentum
`p` the generator `W^(r)` of `W_N × Heisenberg`, the coefficient in
`(α∂ + J_{N−1}) ⋯ (α∂ + J_0) = ∑_r W^(r) (α∂)^{N−r}`, acts by its zero mode as the scalar `c_{N−r}`
and by zero in its modes of larger index; the scalars are given by
`∑_j c_j x (x − α) ⋯ (x − (j − 1)α) = ∏_a (x + p_a − aα)` (`sum_hwCoeff`). -/
theorem gen_top_mode (p : Fin N → ℂ) {r : ℕ} (hr : r ≤ N) :
    (∀ k : ℤ, (r : ℤ) ≤ k → mode ((fock α hα p).YM (gen α N r)) k 1 = 0) ∧
      mode ((fock α hα p).YM (gen α N r)) ((r : ℤ) - 1) 1 =
        hwCoeff α (fun a => if h : a < N then p ⟨a, h⟩ else 0) N (N - r) • 1 := by
  have h := tseq_mode_one α hα p (DSSln.bosN N) (fun a => if h : a < N then p ⟨a, h⟩ else 0)
    (fun a v => by
      rw [DSSln.bosN]
      split_ifs with h
      · rw [ambient_mode_X, oscN_apply_neg N _ _ (by norm_num)]
        rfl
      · rw [map_zero, mode_zero, LinearMap.zero_apply, zero_mul])
    (fun a i => by
      rw [DSSln.bosN]
      by_cases h : a < N
      · rw [dite_eq_left h, dite_eq_left h, fock_X, fockOsc, LinearMap.add_apply]
        have h1 : oscN N (α + 1) ⟨a, h⟩ i 1 = 0 := oscN_vacuum N _ _ _ (Int.natCast_nonneg i)
        rw [h1, zero_add]
        by_cases hi : i = 0
        · subst hi
          rw [ite_eq_left Nat.cast_zero, ite_eq_left rfl]
          rfl
        · rw [ite_eq_right (by exact_mod_cast hi), ite_eq_right hi, LinearMap.zero_apply]
      · rw [dite_eq_right h, dite_eq_right h, map_zero, mode_zero, LinearMap.zero_apply, zero_smul,
          ite_self]) N (N - r) (Nat.sub_le _ _)
  rw [DSSln.tseq_gen α N le_rfl (N - r) (Nat.sub_le _ _), DSSln.embN_self, Nat.sub_sub_self hr,
    Nat.cast_sub hr, sub_sub_cancel] at h
  exact h

end

end VOA.Miura
