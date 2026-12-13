/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceAdmissible
import VOA.Examples.MatrixBoundary
import VOA.Examples.TraceNonresonance

/-!
# Weight tests for admissible diagonal cosets

Keep the integral weight witnessing a Casimir resonance and the least
energy in its lattice sector. This reduces agreement of the two trace
bases through any fixed degree to a finite arithmetic test.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents TypeAWeyl DiagonalProjection QuotVOA
noncomputable section

variable {n : ℕ}

/-- The quadratic Casimir on the dominant representative of a weight. -/
def casimirValue (w : Fin n → ℤ) : ℤ :=
  (∑ i, ∑ j ∈ Finset.Ioi i, |w i - w j|) + normSq w

section
variable [NeZero n] [Nontrivial (Fin n)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (Z : VertexOperatorAlgebra V)
  (X : VacuumCurrents (form (Fin n)) 1 Z.vacuum)
  (hg : NegativeGenerated X) (C : CartanModel Z X)
local notation "G" => Z.toPreVertexAlgebra.toSuper.grading

include hg C in
theorem casimir_weight {d q : ℕ} {x : V} (hx : x ∈ G ((d : ℂ) - q))
    (hne : x ≠ 0) {c : ℂ} (he : horizontalCasimir (data (Fin n)) X x = c • x) :
    ∃ w : Fin n → ℤ, ∑ i, w i = 0 ∧ normSq w / 2 ≤ (d : ℤ) - q ∧ c = casimirValue w := by
  let a := (d : ℂ) - q
  let A := matrixAction X
  let P := G a ⊓ LinearMap.ker (A.cas - c • LinearMap.id)
  have mem (y : V) : y ∈ P ↔ y ∈ G a ∧ A.cas y = c • y := by
    simp [P, sub_eq_zero]
  have hs : A.Stable P := by
    intro i j y hy
    obtain ⟨hy,eh⟩ := (mem y).mp hy
    have h := current_shift Z X C.real C.one 0 (matrixRoot i j) a y hy
    rw [Int.cast_zero, sub_zero] at h
    exact (mem _).mpr ⟨h, by rw [Action.cas_comm, eh, map_smul]⟩
  have hn : P ≠ ⊥ := by
    have hx' : x ∈ P := (mem _).mpr ⟨hx, (horizontal_eq_matrix X x).symm.trans he⟩
    intro h
    rw [h,Submodule.mem_bot] at hx'
    exact hne hx'
  let := Z.toPreVertexAlgebra.toSuper.finrank a
  let := Submodule.finiteDimensional_of_le (show P ≤ G a from inf_le_left)
  obtain ⟨w,⟨y,hy,hy'⟩,e⟩ := (integral_of_generated X hg).max_weight hs hn
    (c := c) (fun y hy => ((mem y).mp hy).2)
  refine ⟨w, weight_sum Z X (S := P) ⟨y,hy,hy'⟩, ?_, e⟩
  have hw : y ∈ sector Z X w ((d : ℤ) - q) := by
    refine ⟨?_, hy.2⟩
    rw [← Z.toPreVertexAlgebra.gradingC_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact ((mem _).mp hy.1).1
  exact le_of_not_gt fun h => hy' (C.below hw h)

end

local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)

namespace TraceFactor

theorem resonance_weight {z : ℂ} {d : ℕ} (h : z ∈ resonances D W B d) :
    ∃ q ∈ Set.Icc 1 d, ∃ w : I → ℤ, ∑ i, w i = 0 ∧ normSq w / 2 ≤ (d : ℤ) - q ∧
      2 * (z + (Fintype.card I : ℂ)) * q = casimirValue w := by
  obtain ⟨q,hq,v,hv,hne,e⟩ := Set.mem_iUnion₂.mp h
  exact ⟨q,hq,casimir_weight W B (simple_generated 1 (levelOne_shift I))
    simple_cartan_model hv hne e⟩

variable {p r d : ℕ}

/-- A sufficient test for the full ordered bases on both sides of the quotient. -/
theorem admissible_basis_of_weight_test (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r)
    (test : ∀ q : ℕ, 0 < q → ∀ w : I → ℤ, ∑ i, w i = 0 →
      normSq w / 2 ≤ (d : ℤ) - q → 2 * (p : ℤ) * q = r * casimirValue w → False) :
    Both (fractionalLevel n p r hp hr hc) d := by
  let k := fractionalLevel n p r hp hr hc
  have hr' : k.val ∉ resonances D W B d := by
    intro h
    obtain ⟨q,hq,w,hs,hn,e⟩ := resonance_weight h
    have hk : k.val + (Fintype.card I : ℂ) = p / (r : ℂ) := by
      unfold k fractionalLevel
      simp only [Fintype.card_fin, sub_add_cancel]
    rw [hk,← mul_div_assoc,div_mul_eq_mul_div,
      div_eq_iff (by exact_mod_cast hr.ne'),mul_comm (casimirValue w : ℂ)] at e
    exact test q hq.1 w hs hn (by exact_mod_cast e)
  exact ⟨(universalFactor k).complete_of_nonresonant hr',
    (simpleFactor k).complete_of_nonresonant hr'⟩

theorem Complete.null_zero {k : TraceLevel n} {V : Type} [AddCommGroup V] [Module ℂ V]
    {C : TraceFactor n k V} (h : C.Complete d) (ht : C.NullTests)
    {x : C.algebra.grading d} (hm : x.val ∈ maxGradedIdeal C.algebra) : x = 0 := by
  have he : C.projection x.val = 0 := LinearMap.mem_ker.mp (ht.1.ge hm)
  exact h.bijective.1 ((show C.toSinglets d x = 0 from Subtype.ext he).trans (map_zero _).symm)

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
