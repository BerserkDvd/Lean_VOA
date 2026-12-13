/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixPairedWeights
import VOA.Examples.CartanStress

/-!
# Lower bound for a diagonal projection obstruction

At the first nonzero bidegree of a vector killed by projection,
left primarity gives an exact Casimir eigenvalue. On the right the
same weight satisfies the level-one Cartan bound. Keeping the pairing
in the tensor gives a stronger restriction than the spectrum alone.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open Sl2CosetConcrete Sl2SemiInfinite
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I
variable [Nontrivial (Fin n)] {P : Type*} [AddCommGroup P] [Module ℂ P]
  {k : ℂ} (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
  (A : VacuumCurrents (form (Fin n)) k V.vacuum)
  (B : VacuumCurrents (form (Fin n)) 1 W.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (hg : NegativeGenerated A) (hs : V.conformalVector = sugawara (data (Fin n)) A)
  (hi : (matrixAction B).Integral) (C : CartanModel W B)
local notation "G" => V.toPreVertexAlgebra.toSuper.grading
local notation "H" => W.toPreVertexAlgebra.toSuper.grading

include hr hw hg hs in
theorem primary_coefficients {κ q d : ℕ} (hk : k = κ)
    {z : M ⊗[ℂ] P} (hz : z ∈ TensorVA.tenSub (G q) (H ((d : ℂ) - q))) (hne : z ≠ 0)
    (hp : ∀ m : ℤ, 0 < m → ∀ a, (A.left W.vacuum).op m a z = 0)
    (h0 : ∀ a, (A.left W.vacuum).op 0 a z = -(B.right V.vacuum).op 0 a z) :
    let R := LinearMap.range (rightCoefficients z)
    R ≤ H ((d : ℂ) - q) ∧ R ≠ ⊥ ∧ (matrixAction B).Stable R ∧
      (∀ v ∈ R, (matrixAction B).cas v = (2 * ((κ : ℂ) + n) * q) • v) ∧
      ∀ w y, y ∈ (matrixAction B).space R w → y ≠ 0 → WeightBound q w := by
  let R := LinearMap.range (rightCoefficients z)
  have le : R ≤ H ((d : ℂ) - q) := by
    rintro _ ⟨f,rfl⟩
    exact project_mem f hz
  have hn : R ≠ ⊥ := by
    intro e
    apply hne
    apply eq_zero_of_project
    intro f
    have h : project f z ∈ R := ⟨f,rfl⟩
    rwa [e,Submodule.mem_bot] at h
  have ha (i j : I) : ((matrixAction A).E i j).rTensor P z =
      -((matrixAction B).E i j).lTensor M z := h0 (matrixRoot i j)
  have hb : (matrixAction B).Stable R := stable_coefficients ha
  have hd : (D).h = (n : ℂ) := by change (Fintype.card I : ℂ) = _; rw [Fintype.card_fin]
  have hk' : k + (D).h ≠ 0 := by rw [hk, hd]; exact_mod_cast (show κ + n ≠ 0 by
    have := NeZero.pos n; omega)
  have hc : ∀ v ∈ R, (matrixAction B).cas v = (2 * (k + (D).h) * q) • v := by
    rintro _ ⟨f,rfl⟩
    rw [← horizontal_eq_matrix]
    exact primary_project_casimir D V W A B hk' hr hs hz hp h0 f
  let := V.toPreVertexAlgebra.toSuper.finrank q
  have stab : (matrixAction A).Stable (G q) := by
    intro i j x hx
    have h := current_shift V A hr hw 0 (matrixRoot i j) q x hx
    rw [Int.cast_zero, sub_zero] at h
    exact h
  rw [hk,hd] at hc
  exact ⟨le,hn,hb,hc,fun _ _ hy hy' =>
    paired_weight stab hz ha (grade_bounded V A hr hw hg q) hy hy'⟩

include hr hw hg hs hi C in
theorem primary_degree {κ q d : ℕ} (hk : k = κ) (hq : 0 < q)
    {z : M ⊗[ℂ] P} (hz : z ∈ TensorVA.tenSub (G q) (H ((d : ℂ) - q))) (hne : z ≠ 0)
    (hp : ∀ m : ℤ, 0 < m → ∀ a, (A.left W.vacuum).op m a z = 0)
    (h0 : ∀ a, (A.left W.vacuum).op 0 a z = -(B.right V.vacuum).op 0 a z) :
    κ + 1 ≤ q ∧ q * (κ + 2) ≤ d ∧ (κ + 1) * (κ + 2) ≤ d := by
  obtain ⟨le,hn,hb,hc,hbound⟩ := primary_coefficients V W A B hr hw hg hs hk hz hne hp h0
  let := W.toPreVertexAlgebra.toSuper.finrank ((d : ℂ) - q)
  let := Submodule.finiteDimensional_of_le le
  obtain ⟨w,⟨y,hy,hy'⟩,e⟩ := hi.max_weight hb hn hc
  have bound := hbound _ _ hy hy'
  have mem : y ∈ sector W B w ((d : ℤ) - q) := by
    refine ⟨?_,hy.2⟩
    rw [← W.toPreVertexAlgebra.gradingC_intCast]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact le hy.1
  apply bound.degree (k := κ) hq
  · exact_mod_cast e
  · exact le_of_not_gt fun h => hy' (C.below mem h)

omit [NeZero n] [Nontrivial (Fin n)] in
include hr hw in
theorem initial_primary {q d : ℕ} {z : M ⊗[ℂ] P}
    (hz : z ∈ piece (ambient V W) (A.tensor B) d)
    (minimal : ∀ j : ℕ, j < q → slice V (j : ℂ) z = 0) :
    (∀ m : ℤ, 0 < m → ∀ a, (A.left W.vacuum).op m a (slice V (q : ℂ) z) = 0) ∧
      ∀ a, (A.left W.vacuum).op 0 a (slice V (q : ℂ) z) =
        -(B.right V.vacuum).op 0 a (slice V (q : ℂ) z) := by
  constructor
  · intro m hm a
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    have e := slice_current V W A B hr hw hz.2 q j hm.le a
    rw [Int.cast_natCast] at e
    have h' : slice V ((q : ℂ) - j) z = 0 := by
      rcases lt_or_ge q j with hlt | hge
      · exact slice_negative V hlt z
      rw [← Nat.cast_sub hge]
      exact minimal _ (by omega)
    rw [h', map_zero, neg_zero] at e
    exact e
  intro a
  have e := slice_current V W A B hr hw hz.2 q 0 le_rfl a
  rw [Int.cast_zero, sub_zero] at e
  exact e


include hr hw hg hs hi C in
/-- Every nonzero element killed by projection has a first nonzero
bidegree. At equality in the degree bound it must be (κ+1,(κ+1)²). -/
theorem projection_obstruction (hv : V.vacuum ≠ 0) {κ d : ℕ} (hk : k = κ)
    {z : M ⊗[ℂ] P} (hz : z ∈ piece (ambient V W) (A.tensor B) d)
    (he : project (VacuumMoments.bra V hv) z = 0) (hne : z ≠ 0) :
    ∃ q : ℕ, slice V (q : ℂ) z ≠ 0 ∧ (∀ j : ℕ, j < q → slice V (j : ℂ) z = 0) ∧
      κ + 1 ≤ q ∧ q * (κ + 2) ≤ d ∧ (κ + 1) * (κ + 2) ≤ d := by
  classical
  have ex : ∃ q : ℕ, slice V (q : ℂ) z ≠ 0 := by
    obtain ⟨q,_,hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i ∈ Finset.range (d + 1), slice V (i : ℂ) z ≠ 0 by
        rw [sum_slice V W d hz.1]
        exact hne)
    exact ⟨q,hq⟩
  let q := Nat.find ex
  have hne' : slice V (q : ℂ) z ≠ 0 := Nat.find_spec ex
  have minimal (j : ℕ) (hj : j < q) : slice V (j : ℂ) z = 0 :=
    not_ne_iff.mp (Nat.find_min ex hj)
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.cast_zero, slice_vacuum V hv, he, TensorProduct.tmul_zero] at hne'
    exact hne' rfl
  obtain ⟨hp,h0⟩ := initial_primary V W A B hr hw hz minimal
  refine ⟨q,hne',minimal, primary_degree V W A B hr hw hg hs hi C hk hq
    (slice_mem V W (q : ℂ) hz.1) hne' hp h0⟩

include hr hw hg hs hi C in
/-- At the threshold, the initial coefficient distinguishes any two
kernel elements. In particular all earlier left grades vanish. -/
theorem boundary_slice (hv : V.vacuum ≠ 0) {κ : ℕ} (hk : k = κ)
    {z : M ⊗[ℂ] P} (hz : z ∈ piece (ambient V W) (A.tensor B) (((κ + 1) * (κ + 2) : ℕ) : ℂ))
    (he : project (VacuumMoments.bra V hv) z = 0) (hne : z ≠ 0) :
    slice V (↑(κ + 1 : ℕ) : ℂ) z ≠ 0 ∧ (∀ j : ℕ, j ≤ κ → slice V (j : ℂ) z = 0) := by
  obtain ⟨q,hq,hm,hl,hu,_⟩ :=
    projection_obstruction V W A B hr hw hg hs hi C hv hk hz he hne
  have eq : q = κ + 1 := le_antisymm (le_of_mul_le_mul_right hu (by omega)) hl
  subst q
  exact ⟨hq, fun j hj => hm j (by omega)⟩


include hr hw hg hs hi C in
theorem horizontalMap_below (hv : V.vacuum ≠ 0) {κ d : ℕ} (hk : k = κ)
    (hd : d < (κ + 1) * (κ + 2)) :
    Function.Injective (horizontalMap V W A B hr hw hv d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  by_contra hne
  obtain ⟨_,_,_,_,_,h⟩ := projection_obstruction V W A B hr hw hg hs hi C hv hk (d := d)
    x.property (congrArg Subtype.val hx) hne
  exact hd.not_ge h


end
end VOA.AffineGeneral.MatrixCurrent
