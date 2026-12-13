/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2SugawaraCreation
import VOA.Examples.VirasoroPartitionBasis
import VOA.Examples.Sl2SugawaraSymbols
import VOA.Filtered.AffineSl2UniversalLiPBW
import VOA.Filtered.LiSymbol

/-!
# Independence of the diagonal coset vacuum descendants

Project onto the second factor's vacuum. In the universal first factor
both quadratic operators in the projected recursion have the same Li
symbol. Their coefficients differ at every nonzero second level. Thus
ordered descendants give distinct monomials in algebraically independent
quadratic polynomials in the current jets.
-/

namespace VOA.Sl2Sugawara

open AffineVOA AffineVOA.Inst AffineSl2GeneralRigidity Sl2SemiInfinite Sl2Coset
open Sl2CosetConcrete Sl2DiagonalProjection Sl2DiagonalQuotient
open scoped TensorProduct DirectSum

noncomputable section

variable (k : ℂ) (hk : k + 2 ≠ 0)

local notation "U" => universal k hk
local notation "A" => TranslatedAffineSl2Action.toAffineSl2Action (universalAction k hk)
local notation "J" => universalJetMap k hk

section Symbols

variable {p N : ℕ} {x : WakModule k} {s : liAssociatedGraded (universal k hk)}

theorem current_symbol (i : Fin 3) (r : ℕ) (hx : HasLiSymbol U p N x s) :
    HasLiSymbol U (r+p) (1+r+N) (Jop A i (-(r : ℤ)-1) x)
      (J (MvPolynomial.X (i,r)) * s) := by
  have hc : (A).current i ∈ (U).grading (1 : ℕ) := currentState_mem_grading k hk i
  have ht : HasLiSymbol U r (1+r) (dividedTranslateState U r ((A).current i))
      (J (MvPolynomial.X (i,r))) := by
    have h₀ : (A).current i ∈ liWeightPiece U 0 1 := by
      rw [liWeightPiece, Submodule.mem_inf, liFiltration_zero_eq_top]
      exact ⟨Submodule.mem_top, hc⟩
    refine ⟨by simpa using dividedTranslateState_mem_liWeightPiece U h₀ r, ?_⟩
    rw [universalJetMap, InfiniteJet.derivationJetEval, MvPolynomial.aeval_X]
    exact (dividedIterate_liDegreeZeroClass U 1 r ⟨_,hc⟩).symm
  have h := ht.mul hx
  rw [smul_dividedTranslateState_neg_one] at h
  exact h

theorem pairSum_symbol (n : ℕ) (hx : HasLiSymbol U p N x s) :
    HasLiSymbol U (n+p) (n+2+N) (pairSum A n x) (J (quadraticCoeff n) * s) := by
  simp only [pairSum, quadraticCoeff, map_sum, map_smul, map_mul, Finset.sum_mul,
    Algebra.smul_mul_assoc, mul_assoc]
  apply HasLiSymbol.sum
  intro t ht
  rw [Finset.mem_antidiagonal] at ht
  apply HasLiSymbol.sum
  intro i _
  apply HasLiSymbol.sum
  intro j _
  apply HasLiSymbol.smul
  rw [show n+p = t.1+(t.2+p) by omega, show n+2+N = 1+t.1+(1+t.2+N) by omega]
  exact current_symbol k hk i t.1 (current_symbol k hk j t.2 hx)

theorem quadratic_symbol (n : ℕ) (hx : HasLiSymbol U p N x s) :
    HasLiSymbol U (n+p) (n+2+N) ((U).smul (quadraticState A) (-(n : ℤ)-1) x)
      (J (quadraticCoeff n) * s) := by
  have h := pairSum_symbol k hk n (HasLiSymbol.vacuum (W := U))
  rw [Nat.add_zero, Nat.add_zero, mul_one] at h
  have e : pairSum A n (U).vacuum = dividedTranslateState U n (quadraticState A) := by
    rw [← quadratic_mode_creation A (universalAction k hk).translation n
      (x := (U).vacuum) (cosetVacuum A).property]
    change (U).smul (quadraticState A) (-(n : ℤ)-1) (U).vacuum = _
    rw [← smul_dividedTranslateState_neg_one, PreVertexAlgebra.smul_vacuum_neg_one]
  rw [e] at h
  rw [← smul_dividedTranslateState_neg_one]
  exact h.mul hx

end Symbols


open VirModule MvPolynomial

/-- The polynomial indexed by a word of Virasoro creation operators.
The index r stands for the mode L(-r-2). -/
def wordMonomial (w : List ℕ) : MvPolynomial ℕ ℂ :=
  monomial (Multiset.toFinsupp (w : Multiset ℕ)) 1

theorem wordMonomial_nil : wordMonomial [] = 1 := rfl

theorem wordMonomial_cons (n : ℕ) (w : List ℕ) :
    wordMonomial (n :: w) = X n * wordMonomial w := by
  rw [wordMonomial, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton, add_comm, monomial_add_single, pow_one, mul_comm]
  rfl

theorem wordMonomial_independent :
    LinearIndependent ℂ (fun w : {w : List ℕ // SortedWord w} => wordMonomial w.val) := by
  apply (basisMonomials ℕ ℂ).linearIndependent.comp
    (fun w : {w : List ℕ // SortedWord w} => Multiset.toFinsupp (w.val : Multiset ℕ))
  intro v w h
  have hp := Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h)
  exact Subtype.ext (hp.eq_of_pairwise' v.property w.property)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (W : VertexOperatorAlgebra M)
  {l : ℂ} (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l) (hl : l + 2 ≠ 0)
  (hd : k + l + 2 ≠ 0)

local notation "D" => TranslatedAffineSl2Action.toAffineSl2Action (diagonal U W A B)
local notation "T" => TranslatedAffineSl2Action.translation (diagonal U W A B)
local notation "ω" => tensorCosetConformalState A B hk hl hd (voaParityCompatible U)
  (voaParityCompatible W) (voaTensorGradingHyp U W)

/-- Iterated creation modes of the conformal difference in the current commutant. -/
def cosetWord : List ℕ → cosetSubspace D
  | [] => cosetVacuum D
  | n :: w => cosetMode D T ω (-(n : ℤ)-1) (cosetWord w)

/-- Evaluate the Virasoro variables on the current jets with the normalization
from the two Sugawara tensors contributing to the first factor. -/
def symbolMap (l : ℂ) : MvPolynomial ℕ ℂ →ₐ[ℂ] liAssociatedGraded U :=
  (J).comp (aeval (fun n =>
    ((2 * (k + 2))⁻¹ - (2 * (k + l + 2))⁻¹) • quadraticCoeff n))

theorem symbolMap_injective (h : l ≠ 0) : Function.Injective (symbolMap k hk l) := by
  have ha : (2 * (k + 2))⁻¹ - (2 * (k + l + 2))⁻¹ ≠ 0 := by
    rw [sub_ne_zero, Ne, inv_inj, mul_right_inj' (two_ne_zero : (2:ℂ) ≠ 0)]
    exact fun he => h (by linear_combination -he)
  exact (universalJetMap_injective k hk).comp (quadraticCoeff_independent ha)

variable (hv : W.vacuum ≠ 0)

theorem cosetWord_symbol (w : List ℕ) :
    HasLiSymbol U w.sum (energyVir w)
      (rightBra W hv (cosetWord k hk W B hl hd w).val)
      (symbolMap k hk l (wordMonomial w)) := by
  induction w with
  | nil =>
    change HasLiSymbol U 0 0 (rightBra W hv ((U).vacuum ⊗ₜ[ℂ] W.vacuum)) _
    rw [rightBra_tmul, VacuumMoments.bra_vacuum, one_smul, wordMonomial_nil, map_one]
    exact HasLiSymbol.vacuum
  | cons n w ih =>
    rw [List.sum_cons, energyVir, cosetWord, rightBra_coset, wordMonomial_cons, map_mul]
    have h := ((quadratic_symbol k hk n ih).smul (2 * (k+2))⁻¹).sub
      ((pairSum_symbol k hk n ih).smul (2 * (k+l+2))⁻¹)
    rw [← sub_smul, ← Algebra.smul_mul_assoc] at h
    have e : symbolMap k hk l (X n) =
        ((2 * (k + 2))⁻¹ - (2 * (k + l + 2))⁻¹) • J (quadraticCoeff n) := by
      rw [symbolMap, AlgHom.comp_apply, aeval_X, map_smul]
    rw [e]
    exact h

include hv in
/-- All ordered vacuum descendants are linearly independent, in every weight,
for any nonzero second level and noncritical first, second and diagonal levels. -/
theorem cosetWord_independent (h : l ≠ 0) :
    LinearIndependent ℂ (fun w : {w : List ℕ // SortedWord w} =>
      cosetWord k hk W B hl hd w.val) := by
  apply LinearIndependent.of_comp ((rightBra W hv).comp (cosetSubspace D).subtype)
  apply HasLiSymbol.linearIndependent
    (fun w : {w : List ℕ // SortedWord w} => cosetWord_symbol k hk W B hl hd hv w.val)
  exact wordMonomial_independent.map' (symbolMap k hk l).toLinearMap
    (LinearMap.ker_eq_bot.mpr (symbolMap_injective k hk h))

end
end VOA.Sl2Sugawara
