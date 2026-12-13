/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixPrimaryBound
import VOA.Examples.CurrentQuotient

/-!
# Generation of the type A affine vacuum ideal

In a proper quotient killing the indicated powers of the long root
currents, a lowest positive-grade ideal vector would be primary.
The root-string and energy bounds exclude it.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I
local notation "L" => sl (Fin n) ℂ

open QuotVOA
open Sl2CosetConcrete Sl2SemiInfinite
variable [Nontrivial (Fin n)] {k : ℂ} (V : VertexOperatorAlgebra M)
  (A : VacuumCurrents (form (Fin n)) k V.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (hg : NegativeGenerated A) (hs : V.conformalVector = sugawara (data (Fin n)) A)
local notation "G" => V.toPreVertexAlgebra.toSuper.grading

include hr hw hg hs in
theorem simple_of_root_relations {κ : ℕ} (hk : k = κ) (hv : V.vacuum ≠ 0)
    (hz : ∀ i j : I, i ≠ j → rootPower A (matrixRoot i j) (κ + 1) = 0) :
    V.IsSimple := by
  constructor
  · intro e
    have h : V.vacuum ∈ (⊤ : Submodule ℂ M) := Submodule.mem_top
    rw [e,Submodule.mem_bot] at h
    exact hv h
  intro J hj
  by_cases h : V.vacuum ∈ J
  · exact Or.inr (eq_top_of_vacuum_mem hj h)
  have van (d : ℕ) (x : M) (hx : x ∈ J) (hd : x ∈ V.grading d) : x = 0 := by
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      by_cases h0 : d = 0
      · rw [h0,Nat.cast_zero,V.vacuum_grade] at hd
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hd
        by_cases hc : c = 0
        · rw [hc,zero_smul]
        exact (h (by simpa [smul_smul,hc] using J.smul_mem c⁻¹ hx)).elim
      rw [← V.toPreVertexAlgebra.gradingC_intCast,Int.cast_natCast] at hd
      apply no_primary V A hr hw hg hs hk hz (Nat.pos_of_ne_zero h0) hd
      intro m hm a
      have e := current_shift V A hr hw m a d x hd
      rw [← Int.cast_natCast,← Int.cast_sub] at e
      change _ ∈ V.toPreVertexAlgebra.gradingC (↑((d : ℤ) - m)) at e
      rw [V.toPreVertexAlgebra.gradingC_intCast] at e
      by_cases hn : (d : ℤ) - m < 0
      · rwa [V.positivity _ hn, Submodule.mem_bot] at e
      obtain ⟨r,er⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
      rw [er] at e
      apply ih r (by omega) _ _ e
      rw [← hr m a]
      exact hj _ _ _ hx
  left
  apply le_bot_iff.mp
  refine (isGradedIdeal_of_isIdeal hj).le.trans (iSup_le fun d x hx => ?_)
  obtain ⟨hx',hd⟩ := Submodule.mem_inf.mp hx
  by_cases hn : d < 0
  · rwa [V.positivity _ hn] at hd
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
  rw [Submodule.mem_bot]
  exact van r x hx' hd

include hr hw hg hs in
theorem root_ideal {κ : ℕ} (hk : k = κ) (J : Submodule ℂ M) (hj : V.IsIdeal J)
    (hz : ∀ i j : I, i ≠ j → rootPower A (matrixRoot i j) (κ + 1) ∈ J) :
    maxGradedIdeal V ≤ J := by
  by_cases h : V.vacuum ∈ J
  · rw [eq_top_of_vacuum_mem hj h]
    exact le_top
  let Z := quotientVOA V J hj (isGradedIdeal_of_isIdeal hj)
  have hf : IsVOAHom V Z J.mkQ :=
    ⟨rfl,fun a m x => (quotientVOA_mkQ_smul hj _ a m x).symm⟩
  have hv : Z.vacuum ≠ 0 := fun e => h ((Submodule.Quotient.mk_eq_zero J).mp e)
  obtain ⟨B,hr',hw',hs',he⟩ := descend D V Z A hr hw hs J.mkQ hf rfl J.mkQ_surjective
  have hg' := NegativeGenerated.map A B hg J.mkQ J.mkQ_surjective hf.map_vacuum he
  have hp (a : L) (q : ℕ) : rootPower B a q = J.mkQ (rootPower A a q) := by
    induction q with
    | zero => exact hf.map_vacuum.symm
    | succ q ih => rw [rootPower,rootPower,ih,he]
  have ht := simple_of_root_relations Z B hr' hw' hg' hs' hk hv (by
    intro i j hij
    rw [hp]
    exact (Submodule.Quotient.mk_eq_zero J).mpr (hz i j hij))
  rw [← hf.ker_eq_maxGradedIdeal J.mkQ_surjective ht,J.ker_mkQ]

end
end VOA.AffineGeneral.MatrixCurrent
