/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixBoundary

/-!
# A one-dimensional bound for the first kernel

Contract the initial tensor with a fixed functional supported at an
extreme right weight. This detects every nonzero vector in the kernel
and takes values in a single root-power line on the left.
-/

namespace VOA.TypeAWeyl
open DiagonalProjection
open scoped TensorProduct
noncomputable section

variable {n : ℕ} {M P : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup P] [Module ℂ P]

def contractRight (f : P →ₗ[ℂ] ℂ) : M ⊗[ℂ] P →ₗ[ℂ] M :=
  (project f).comp (TensorProduct.comm ℂ M P).toLinearMap

theorem contractRight_tmul (f : P →ₗ[ℂ] ℂ) (x : M) (y : P) :
    contractRight f (x ⊗ₜ[ℂ] y) = f y • x := project_tmul f y x

variable {A : Action n M} {B : Action n P} {G : Submodule ℂ M} {H : Submodule ℂ P}
  {w : Fin n → ℤ} {z : M ⊗[ℂ] P} {f : P →ₗ[ℂ] ℂ}

theorem contractRight_ne (hz : z ∈ TensorVA.tenSub G H)
    (hw : B.Occurs (LinearMap.range (rightCoefficients z)) w)
    (hf : ∀ x ∈ B.space H w, x ≠ 0 → f x ≠ 0) : contractRight f z ≠ 0 := by
  obtain ⟨y,⟨⟨g,hg⟩,hy⟩,hne⟩ := hw
  change project g z = y at hg
  subst y
  have e : f (project g z) = g (contractRight f z) := by
    clear hy hne hz
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [contractRight_tmul, project_tmul, mul_comm]
  intro he
  apply hf _ ⟨project_mem g hz,hy⟩ hne
  rw [e,he,map_zero]

theorem contractRight_space (hz : z ∈ TensorVA.tenSub G H)
    (h0 : ∀ b, (A.E b b).rTensor P z = -(B.E b b).lTensor M z)
    (hf : ∀ b y, y ∈ H → f (B.E b b y) = (w b : ℂ) • f y) :
    contractRight f z ∈ A.space G (-w) := by
  constructor
  · refine TensorVA.tenSub_induction (motive := fun t => contractRight f t ∈ G)
      ?_ ?_ ?_ ?_ hz
    · simp
    · intro x y hx hy
      rw [map_add]
      exact G.add_mem hx hy
    · intro a x hx
      rw [map_smul]
      exact G.smul_mem a hx
    · intro x hx y _
      rw [contractRight_tmul]
      exact G.smul_mem _ hx
  intro b
  have left (t : M ⊗[ℂ] P) :
      A.E b b (contractRight f t) = contractRight f ((A.E b b).rTensor P t) := by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [contractRight_tmul]
  have right : contractRight f ((B.E b b).lTensor M z) = (w b : ℂ) • contractRight f z := by
    refine TensorVA.tenSub_induction (motive := fun t =>
      contractRight f ((B.E b b).lTensor M t) = (w b : ℂ) • contractRight f t)
      ?_ ?_ ?_ ?_ hz
    · simp
    · intro x y hx hy
      simp only [map_add,hx,hy,smul_add]
    · intro a x hx
      rw [map_smul,map_smul,hx,map_smul,smul_comm]
    · intro x _ y hy
      simp [contractRight_tmul, hf b y hy, smul_smul]
  rw [left, h0, map_neg, right, Pi.neg_apply, Int.cast_neg, neg_smul]

end
end VOA.TypeAWeyl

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

private theorem rank_line {K : Type*} [AddCommGroup K] [Module ℂ K]
    (p : K →ₗ[ℂ] M) (v : M) (h : ∀ x, x ≠ 0 → p x ∈ ℂ ∙ v ∧ p x ≠ 0) :
    Module.finrank ℂ K ≤ 1 := by
  have hm : ∀ x, p x ∈ ℂ ∙ v := by
    intro x
    by_cases e : x = 0
    · simp [e]
    exact (h x e).1
  have hinj : Function.Injective (p.codRestrict (ℂ ∙ v) hm) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    exact (h x hn).2 (congrArg Subtype.val hx)
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := p.codRestrict (ℂ ∙ v) hm) hinj).trans ?_
  by_cases e : v = 0
  · subst v
    rw [Submodule.span_zero_singleton]
    simp
  exact (finrank_span_singleton e).le

include hr hw hg hs hi C in
/-- Each ordered root has a fixed coefficient that detects every nonzero
boundary null and takes values on the opposite root-power line. -/
theorem boundary_coefficient (hv : V.vacuum ≠ 0) {κ : ℕ} (hk : k = κ)
    {i j : I} (hij : i ≠ j) :
    ∃ f : P →ₗ[ℂ] ℂ, ∀ z ∈ piece (ambient V W) (A.tensor B) (((κ + 1) * (κ + 2) : ℕ) : ℂ),
      project (VacuumMoments.bra V hv) z = 0 → z ≠ 0 →
      contractRight f (slice V ((κ + 1 : ℕ) : ℂ) z) ∈ ℂ ∙ rootPower A (matrixRoot i j) (κ + 1) ∧
      contractRight f (slice V ((κ + 1 : ℕ) : ℂ) z) ≠ 0 := by
  obtain ⟨f,hf,hf'⟩ := ground_coordinate W B hi C hij (κ + 1)
  refine ⟨f,?_⟩
  intro z hz he hn
  obtain ⟨hinit,hmin⟩ := boundary_slice V W A B hr hw hg hs hi C hv hk hz he hn
  have hm : ∀ j : ℕ, j < κ + 1 → slice V (j : ℂ) z = 0 := fun j hj => hmin j (by omega)
  obtain ⟨hp,h0⟩ := initial_primary V W A B hr hw hz hm
  have ht := slice_mem V W ((κ + 1 : ℕ) : ℂ) hz.1
  have hw' := primary_root V W A B hr hw hg hs hi hk ht hinit hp h0 hij
  refine ⟨extreme_line V A hr hw hg hij (κ + 1) ?_, contractRight_ne ht hw' hf⟩
  have e : rootCharge j i (κ + 1) = -rootCharge i j (κ + 1) := by
    unfold rootCharge root
    rw [← smul_neg, neg_sub]
  have he' := contractRight_space (A := matrixAction A) (B := matrixAction B)
    (w := rootCharge i j (κ + 1)) (f := f) ht (fun b => h0 (matrixRoot b b)) hf'
  rw [← e] at he'
  exact he'

include hr hw hg hs hi C in
/-- At the first possible degree, any space of invariants annihilated
by the left vacuum projection has dimension at most one. -/
theorem boundary_rank (hv : V.vacuum ≠ 0) {κ : ℕ} (hk : k = κ)
    {K : Type*} [AddCommGroup K] [Module ℂ K]
    (a : K →ₗ[ℂ] M ⊗[ℂ] P) (ha : Function.Injective a)
    (hz : ∀ x, a x ∈ piece (ambient V W) (A.tensor B) (((κ + 1) * (κ + 2) : ℕ) : ℂ))
    (he : ∀ x, project (VacuumMoments.bra V hv) (a x) = 0) :
    Module.finrank ℂ K ≤ 1 := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  obtain ⟨f,hf⟩ := boundary_coefficient V W A B hr hw hg hs hi C hv hk hij
  refine rank_line ((contractRight f).comp ((slice V ((κ + 1 : ℕ) : ℂ)).comp a))
    (rootPower A (matrixRoot i j) (κ + 1)) ?_
  intro x hx
  have hn : a x ≠ 0 := fun e => hx (ha (e.trans (map_zero a).symm))
  exact hf _ (hz x) (he x) hn

include hr hw hg hs hi C in
theorem boundary_submodule (hv : V.vacuum ≠ 0) {κ : ℕ} (hk : k = κ)
    {K : Type*} [AddCommGroup K] [Module ℂ K] (S : Submodule ℂ K)
    (a : K →ₗ[ℂ] piece (ambient V W) (A.tensor B) (((κ + 1) * (κ + 2) : ℕ) : ℂ))
    (ha : Function.Injective a)
    (he : ∀ x ∈ S, project (VacuumMoments.bra V hv) (a x).val = 0) :
    Module.finrank ℂ S ≤ 1 := by
  let T := piece (ambient V W) (A.tensor B) (((κ + 1) * (κ + 2) : ℕ) : ℂ)
  exact boundary_rank V W A B hr hw hg hs hi C hv hk (T.subtype.comp (a.comp S.subtype))
    (T.subtype_injective.comp (ha.comp S.subtype_injective)) (fun x => (a x.val).property)
    (fun x => he x.val x.property)

end
end VOA.AffineGeneral.MatrixCurrent
