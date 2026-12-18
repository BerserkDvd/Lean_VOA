/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiuraProducts
import VOA.Examples.HeisenbergNProducts
import VOA.Filtered.TranslatedSymbols
import VOA.Filtered.IndependentCreationWords
import VOA.Commutative.ElementarySymmetricJets
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The leading symbols of the images of the generators

In the vertex operator algebra of `N` bosons at level `α + 1 ≠ 0`, the coefficients
`tseq (dN N) α' ybos L j` of the product of the operators `σ + Y_a` over the centred bosons
have leading symbols the coefficients of the product of the linear factors `t + y_a`, where
`y_a` is the generating series of the coordinates of the centred boson `a`
(`represents_tseq`): the derivatives have symbol zero at the higher bound, and the normally
ordered products multiply the symbols.  By Vieta's formulas these coefficients are the
elementary symmetric functions of the `y_a` (`tseq_zero_der_esymm`), that is, up to powers of
`α + 1`, the series `PowerSumJets.elems` of `Commutative.ElementarySymmetricJets` (`series_U`).

## Main declarations

* `DSSln.tseq_zero_der`, `tseq_zero_der_esymm` — products of linear factors.
* `DSSln.symbN`, `bseries`, `represents_X`, `represents_bpoly`, `yseries`, `represents_ybos`,
  `represents_tseq` — **the symbols of the coefficients.**
* `DSSln.yseries_eq`, `aeval_esymm_smul`, `series_U` — the symbols as elementary symmetric
  functions.
-/

namespace VOA.DSSln

open Module (End)
open HeisenbergN MvPolynomial

noncomputable section

/-! ## §1  Products of linear factors -/

/-- With the zero derivation, the coefficients of the product are those of the product of the
linear factors `t + ξ_a`. -/
theorem tseq_zero_der {R : Type*} [CommRing R] [Algebra ℂ R] (α : ℂ) (ξ : ℕ → R) :
    ∀ (L j : ℕ), MiuraStep.tseq (0 : Derivation ℂ R R) α ξ L j =
      ((Finset.range L).prod fun a => (Polynomial.X + Polynomial.C (ξ a))).coeff j := by
  intro L
  induction L with
  | zero =>
    intro j
    rw [MiuraStep.tseq_zero, Finset.prod_range_zero, Polynomial.coeff_one]
  | succ L ih =>
    intro j
    rw [MiuraStep.tseq_succ, MiuraStep.tstep, Derivation.zero_apply, smul_zero, add_zero,
      Finset.prod_range_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
    rcases j with _ | j
    · rw [ite_eq_left rfl, Polynomial.coeff_mul_X_zero, ih]
      ring
    · rw [ite_eq_right (Nat.succ_ne_zero j), Polynomial.coeff_mul_X, Nat.add_sub_cancel, ih, ih]
      ring

/-- **Vieta**: the coefficients of the product with the zero derivation are elementary symmetric
functions. -/
theorem tseq_zero_der_esymm {R : Type*} [CommRing R] [Algebra ℂ R] (α : ℂ) (ξ : ℕ → R)
    {N k : ℕ} (hk : k ≤ N) :
    MiuraStep.tseq (0 : Derivation ℂ R R) α ξ N (N - k) =
      aeval (fun a : Fin N => ξ a.val) (esymm (Fin N) ℂ k) := by
  rw [tseq_zero_der, ← Fin.prod_univ_eq_prod_range (fun a => Polynomial.X + Polynomial.C (ξ a)),
    Finset.prod_eq_multiset_prod,
    Multiset.prod_X_add_C_coeff' _ (fun a : Fin N => ξ a.val)
      (by rw [Finset.card_val, Finset.card_univ, Fintype.card_fin]; omega),
    Finset.card_val, Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hk,
    aeval_esymm_eq_multiset_esymm]

/-- The elementary symmetric functions are homogeneous. -/
theorem aeval_esymm_smul {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℂ R] (c : ℂ)
    (f : σ → R) (k : ℕ) :
    aeval (fun i => c • f i) (esymm σ ℂ k) = c ^ k • aeval f (esymm σ ℂ k) := by
  rw [esymm, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [map_prod, map_prod]
  simp only [aeval_X]
  rw [Finset.prod_congr rfl fun i _ => Algebra.smul_def c (f i), Finset.prod_mul_distrib,
    Finset.prod_const, (Finset.mem_powersetCard.mp ht).2, ← map_pow, ← Algebra.smul_def]

/-! ## §2  The symbols of the coefficients -/

variable {N : ℕ} (α : ℂ) (hα : α + 1 ≠ 0)

/-- The leading symbols of the states of the bosons. -/
abbrev symbN : LeadingSymbol (FockN N) (MvPolynomial (Fin N × ℕ) ℂ) :=
  (HeisenbergN.oscSystem N (α + 1)).symbols

/-- The generating series of the coordinates of a boson. -/
def bseries (a : Fin N) : PowerSeries (MvPolynomial (Fin N × ℕ) ℂ) :=
  PowerSeries.mk ((HeisenbergN.oscSystem N (α + 1)).coord a)

theorem represents_X (a : Fin N) :
    (symbN α).Represents (FV α hα N) 1 (X (0, a)) (bseries α a) :=
  Oscillator.System.represents (HeisenbergN.oscSystem N (α + 1)) a (X (0, a))
    (fun n => FV_mode_X α hα a n)

theorem represents_zero (d : ℕ) :
    (symbN (N := N) α).Represents (FV α hα N) d 0 0 := by
  intro n v r _ i
  have h1 : (FV α hα N).Y (0 : FockN N) i v = 0 := by
    rw [map_zero]
    rfl
  have h2 : LeadingSymbol.seriesCoeff (0 : PowerSeries (MvPolynomial (Fin N × ℕ) ℂ)) i = 0 := by
    unfold LeadingSymbol.seriesCoeff
    split_ifs
    · exact map_zero _
    · rfl
  rw [h1, h2, zero_mul]
  exact (symbN α).zero _

/-- The series of a combination of bosons. -/
def thSeries (θ : Fin N → ℂ) : PowerSeries (MvPolynomial (Fin N × ℕ) ℂ) :=
  ∑ a, θ a • bseries α a

theorem represents_bpoly (θ : Fin N → ℂ) :
    (symbN α).Represents (FV α hα N) 1 (bpoly θ 0) (thSeries α θ) :=
  LeadingSymbol.represents_sum _ _ Finset.univ fun a =>
    LeadingSymbol.represents_smul _ _ (θ a) (represents_X α hα a)

/-- The series of the centred bosons. -/
def yseries (a : ℕ) : PowerSeries (MvPolynomial (Fin N × ℕ) ℂ) :=
  if h : a < N then thSeries α (theta (Fin.rev ⟨a, h⟩)) else 0

theorem represents_ybos (a : ℕ) :
    (symbN α).Represents (FV α hα N) 1 (ybos a) (yseries α a) := by
  unfold ybos yseries
  split_ifs
  · exact represents_bpoly α hα _
  · exact represents_zero α hα 1

theorem ybos_mul (a : ℕ) (x : FockN N) :
    ybos a * x = mode ((FV α hα N).Y (ybos a)) (-1) x := by
  unfold ybos
  split_ifs
  · rw [FV_mode_bpoly, show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num, oscθ_creation]
  · rw [zero_mul, map_zero, mode_zero, LinearMap.zero_apply]

theorem dN_eq_T (x : FockN N) : dN N x = (Miura.ambient α hα N).toPreVertexAlgebra.T x := by
  rw [VertexOperatorAlgebra.T_eq_Lneg1]
  exact (backgroundChargeVOA_L_neg_one_apply N (α + 1) hα (Miura.lam α N) x).symm

/-- **The symbols of the coefficients of the product over the centred bosons** are the
coefficients of the product of the linear factors of their series. -/
theorem represents_tseq (α' : ℂ) : ∀ (L j : ℕ), j ≤ L →
    (symbN α).Represents (FV α hα N) (L - j) (MiuraStep.tseq (dN N) α' ybos L j)
      (MiuraStep.tseq (0 : Derivation ℂ (PowerSeries (MvPolynomial (Fin N × ℕ) ℂ))
        (PowerSeries (MvPolynomial (Fin N × ℕ) ℂ))) 0 (yseries α) L j) := by
  intro L
  induction L with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [MiuraStep.tseq_zero, MiuraStep.tseq_zero, ite_eq_left rfl, ite_eq_left rfl]
    exact LeadingSymbol.represents_vacuum (symbN α) (Miura.ambient α hα N)
  | succ L ih =>
    intro j hj
    rw [MiuraStep.tseq_succ, MiuraStep.tseq_succ, MiuraStep.tstep, MiuraStep.tstep,
      Derivation.zero_apply, smul_zero, add_zero]
    rw [← add_zero (_ + yseries α L * _)]
    refine LeadingSymbol.represents_add _ _ (LeadingSymbol.represents_add _ _ ?_ ?_) ?_
    · by_cases hj0 : j = 0
      · rw [ite_eq_left hj0, ite_eq_left hj0]
        exact represents_zero α hα _
      · rw [ite_eq_right hj0, ite_eq_right hj0]
        have h := ih (j - 1) (by omega)
        rwa [show L - (j - 1) = L + 1 - j by omega] at h
    · by_cases hjL : j ≤ L
      · rw [ybos_mul α hα]
        have h := LeadingSymbol.represents_negative (symbN α) (Miura.ambient α hα N)
          (FT α hα N) (represents_ybos α hα L) (ih j hjL) 0
        rw [ite_eq_left rfl, show 1 + 0 + (L - j) = L + 1 - j by omega] at h
        exact h
      · have hjL' : j = L + 1 := by omega
        subst hjL'
        rw [MiuraStep.tseq_eq_zero_of_lt _ _ _ L (L + 1) (Nat.lt_succ_self L),
          MiuraStep.tseq_eq_zero_of_lt _ _ _ L (L + 1) (Nat.lt_succ_self L), mul_zero,
          mul_zero]
        exact represents_zero α hα _
    · by_cases hjL : j ≤ L
      · rw [dN_eq_T α hα]
        have h := LeadingSymbol.represents_smul _ _ α'
          (LeadingSymbol.represents_translate (symbN α) (Miura.ambient α hα N) (ih j hjL))
        rw [smul_zero, show L - j + 1 = L + 1 - j by omega] at h
        exact h
      · have hjL' : j = L + 1 := by omega
        subst hjL'
        rw [MiuraStep.tseq_eq_zero_of_lt _ _ _ L (L + 1) (Nat.lt_succ_self L), map_zero,
          smul_zero]
        exact represents_zero α hα _

/-! ## §3  The symbols as elementary symmetric functions -/

/-- The generating series of the oscillators of a boson. -/
def oseries (a : Fin N) : PowerSeries (MvPolynomial (Fin N × ℕ) ℂ) :=
  PowerSeries.mk fun p => X (a, p)

theorem bseries_eq (a : Fin N) : bseries α a = (α + 1) • oseries a := by
  ext p
  simp [bseries, oseries, HeisenbergN.oscSystem]

theorem jet_eq (a : Fin N) :
    PowerSumJets.jet (1 / (N : ℂ)) a = oseries a - (1 / (N : ℂ)) • ∑ b, oseries b := by
  ext p
  simp [PowerSumJets.jet, PowerSumJets.coord, oseries, map_sum]

theorem yseries_eq (a : Fin N) :
    yseries α a.val = (α + 1) • PowerSumJets.jet (1 / (N : ℂ)) a := by
  rw [yseries, dite_eq_left a.isLt, thSeries, jet_eq]
  have e : ∀ b : Fin N, theta (Fin.rev ⟨a.val, a.isLt⟩) b • bseries α b =
      (if b = a then bseries α b else 0) - (1 / (N : ℂ)) • bseries α b := by
    intro b
    rw [theta, Fin.rev_rev, Fin.eta, sub_smul]
    congr 1
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ a), ← Finset.smul_sum]
  simp only [bseries_eq, ← Finset.smul_sum]
  rw [smul_sub, smul_comm]

/-- **The symbol of `U_k`**: `(α + 1)^k` times the elementary symmetric function of degree `k`
of the centred jets. -/
theorem series_U {k : ℕ} (hk : k ≤ N) :
    MiuraStep.tseq (0 : Derivation ℂ (PowerSeries (MvPolynomial (Fin N × ℕ) ℂ))
      (PowerSeries (MvPolynomial (Fin N × ℕ) ℂ))) 0 (yseries α) N (N - k) =
      (α + 1) ^ k • aeval (PowerSumJets.jet (I := Fin N) (1 / (N : ℂ))) (esymm (Fin N) ℂ k) := by
  rw [tseq_zero_der_esymm (0 : ℂ) (yseries α) hk]
  have e : (fun a : Fin N => yseries α a.val) =
      fun a => (α + 1) • PowerSumJets.jet (I := Fin N) (1 / (N : ℂ)) a :=
    funext (yseries_eq α)
  rw [e, aeval_esymm_smul]

end

end VOA.DSSln
