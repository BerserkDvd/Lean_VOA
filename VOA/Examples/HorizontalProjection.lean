/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.PrimaryCasimir
import VOA.Examples.CurrentWordGrading

/-!
# A generic upper bound for diagonal affine commutants

Project to the vacuum of the first factor. If a diagonal invariant in the
kernel has first nonzero component of bidegree (i,n-i), that component is
primary on the left. The horizontal Casimir on the right must have eigenvalue
2i(k+h) in weight n-i. For each n only finitely many levels can satisfy
one of these tests. No semisimplicity or form on either factor is required.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite DiagonalProjection
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} (D : LieData κ ι)

variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (A : VacuumCurrents κ k V.vacuum) (B : VacuumCurrents κ l W.vacuum)

local notation "G" => V.toPreVertexAlgebra.toSuper.grading
local notation "H" => W.toPreVertexAlgebra.toSuper.grading

/-- Vectors of weight n killed by every horizontal current. -/
def horizontal (n : ℕ) : Submodule ℂ N :=
  H n ⊓ ⨅ a : 𝔤, LinearMap.ker (B.op 0 a)

instance horizontal_finite (n : ℕ) : FiniteDimensional ℂ (horizontal W B n) := by
  let := W.toPreVertexAlgebra.toSuper.finrank n
  exact Submodule.finiteDimensional_of_le (show horizontal W B n ≤ H n from inf_le_left)

/-- Levels detected by the Casimir test. Membership is a necessary condition
for failure of injectivity, without asserting that the kernel is nonzero. -/
def resonances (n : ℕ) : Set ℂ :=
  ⋃ i ∈ Set.Icc 1 n, {r : ℂ | ∃ y ∈ H ((n : ℂ) - i), y ≠ 0 ∧
    horizontalCasimir D B y = (2 * (r + D.h) * i) • y}

private theorem finite_spectrum_on (T : End ℂ N) (S : Submodule ℂ N)
    [FiniteDimensional ℂ S] :
    {r : ℂ | ∃ y ∈ S, y ≠ 0 ∧ T y = r • y}.Finite := by
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let f : End ℂ S := p ∘ₗ T ∘ₗ S.subtype
  apply f.finite_hasEigenvalue.subset
  rintro r ⟨y, hy, hn, he⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨y, hy⟩ : S))
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => hn (congrArg Subtype.val h)⟩
  have e : p y = (⟨y, hy⟩ : S) := DFunLike.congr_fun hp (⟨y, hy⟩ : S)
  change p (T y) = _
  rw [he, map_smul, e]

theorem resonances_finite (n : ℕ) : (resonances D W B n).Finite := by
  apply (Set.finite_Icc 1 n).biUnion
  intro i hi
  have hi' : (i : ℂ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by have := hi.1; omega)
  have hiinj : Function.Injective (fun r : ℂ => 2 * (r + D.h) * i) := by
    intro r s h
    exact add_right_cancel (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      (mul_right_cancel₀ hi' h))
  let := W.toPreVertexAlgebra.toSuper.finrank ((n : ℂ) - i)
  exact (finite_spectrum_on (horizontalCasimir D B) (H ((n : ℂ) - i))).preimage
    (f := fun r : ℂ => 2 * (r + D.h) * i) hiinj.injOn

theorem resonances_countable : (⋃ n, resonances D W B n).Countable :=
  Set.countable_iUnion fun n => (resonances_finite D W B n).countable

/-- First currents lower the first weight by their mode index. -/
def WeightOne : Prop := ∀ a, A.op (-1) a V.vacuum ∈ G 1

variable (hr : Realized V.toPreVertexAlgebra.toSuper A) (h1 : WeightOne V A)
  (hv : V.vacuum ≠ 0) (hω : V.conformalVector = sugawara D A)

include hr h1 in
theorem current_shift (m : ℤ) (a : 𝔤) (e : ℂ) (x : M) (hx : x ∈ G e) :
    A.op m a x ∈ G (e - m) := by
  have h := V.toPreVertexAlgebra.toSuper.grading_mode _ (h1 a) x hx m
  erw [hr, show 1 + e - (m : ℂ) - 1 = e - m by ring] at h
  exact h

include hr h1 in
theorem slice_current {z : M ⊗[ℂ] N} (hz : z ∈ (A.tensor B).invariants)
    (d : ℂ) (m : ℤ) (hm : 0 ≤ m) (a : 𝔤) :
    (A.op m a).rTensor N (slice V d z) =
      -(B.op m a).lTensor M (slice V (d - m) z) := by
  have h : (A.op m a).rTensor N z + (B.op m a).lTensor M z = 0 := hz m hm a
  rw [slice_shift V _ _ (current_shift V A hr h1 m a), eq_neg_of_add_eq_zero_left h,
    map_neg, slice_lTensor]

include hr h1 hv in
theorem project_horizontal (n : ℕ) {z : M ⊗[ℂ] N}
    (hz : z ∈ piece (ambient V W) (A.tensor B) n) :
    project (VacuumMoments.bra V hv) z ∈ horizontal W B n := by
  let f := VacuumMoments.bra V hv
  have e : project f (slice V 0 z) = project f z := by
    rw [slice_vacuum V hv, project_tmul, show f V.vacuum = 1 from
      VacuumMoments.bra_vacuum V hv, one_smul]
  constructor
  · have h := project_mem f (slice_mem V W 0 hz.1)
    rwa [e, sub_zero] at h
  · refine (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_
    have h := slice_current V W A B hr h1 hz.2 0 0 le_rfl a
    rw [Int.cast_zero, sub_zero, slice_vacuum V hv, LinearMap.rTensor_tmul,
      A.vacuum 0 le_rfl, TensorProduct.zero_tmul, LinearMap.lTensor_tmul] at h
    have h' := congrArg (project f) (neg_eq_zero.mp h.symm)
    rwa [project_tmul, show f V.vacuum = 1 from VacuumMoments.bra_vacuum V hv,
      one_smul, map_zero] at h'

private theorem left_primary {P : Submodule ℂ M} {Q : Submodule ℂ N} {z : M ⊗[ℂ] N}
    (hz : z ∈ TensorVA.tenSub P Q) (hne : z ≠ 0)
    (hp : ∀ a, (A.op 1 a).rTensor N z = 0) :
    ∃ x ∈ P, x ≠ 0 ∧ ∀ a, A.op 1 a x = 0 := by
  let c := TensorProduct.comm ℂ M N
  have h : c z ∈ TensorVA.tenSub Q P := by
    refine TensorVA.tenSub_induction (motive := fun t => c t ∈ TensorVA.tenSub Q P)
      ?_ ?_ ?_ ?_ hz
    · simp
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x hx
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
    · intro x hx y hy
      exact TensorVA.tmul_mem_tenSub hy hx
  have he : ∃ g : N →ₗ[ℂ] ℂ, project g (c z) ≠ 0 := by
    by_contra! hzero
    exact hne (c.injective ((eq_zero_of_project hzero).trans (map_zero c).symm))
  obtain ⟨g, hg⟩ := he
  refine ⟨_, project_mem g h, hg, fun a => ?_⟩
  have e (t : M ⊗[ℂ] N) : (A.op 1 a).lTensor N (c t) = c ((A.op 1 a).rTensor N t) := by
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← project_lTensor, e, hp, map_zero, map_zero]

include hr h1 hv hω in
/-- A possible obstruction needs both a primary on the left and a matching
Casimir eigenvalue on the right. -/
theorem project_kernel_of_test (hk : k + D.h ≠ 0) (n : ℕ)
    (ht : ∀ i ∈ Set.Icc 1 n, ∀ x ∈ G (i : ℂ), x ≠ 0 → (∀ a, A.op 1 a x = 0) →
      ∀ y ∈ H ((n : ℂ) - i), horizontalCasimir D B y = (2 * (k + D.h) * i) • y → y = 0)
    {z : M ⊗[ℂ] N} (hz : z ∈ piece (ambient V W) (A.tensor B) n)
    (he : project (VacuumMoments.bra V hv) z = 0) : z = 0 := by
  have vanish (i : ℕ) (hi : i ≤ n) : slice V (i : ℂ) z = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i = 0
      · subst i
        rw [Nat.cast_zero, slice_vacuum V hv, he, TensorProduct.tmul_zero]
      have hp (m : ℤ) (hm : 0 < m) (a : 𝔤) :
          (A.left W.vacuum).op m a (slice V (i : ℂ) z) = 0 := by
        obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
        have e := slice_current V W A B hr h1 hz.2 i j hm.le a
        rw [Int.cast_natCast] at e
        have h' : slice V ((i : ℂ) - j) z = 0 := by
          rcases lt_or_ge i j with hlt | hge
          · exact slice_negative V hlt z
          · rw [← Nat.cast_sub hge]
            exact ih _ (by omega) (by omega)
        rw [h', map_zero, neg_zero] at e
        exact e
      have h0 (a : 𝔤) : (A.left W.vacuum).op 0 a (slice V (i : ℂ) z) =
          -(B.right V.vacuum).op 0 a (slice V (i : ℂ) z) := by
        have e := slice_current V W A B hr h1 hz.2 i 0 le_rfl a
        rw [Int.cast_zero, sub_zero] at e
        exact e
      have hs := slice_mem V W (i : ℂ) hz.1
      by_contra hne
      obtain ⟨x, hx, hnx, hp'⟩ := left_primary V A hs hne (hp 1 (by decide))
      apply hne
      exact eq_zero_of_project fun f =>
        ht i ⟨by omega, hi⟩ x hx hnx hp' _ (project_mem f hs)
          (primary_project_casimir D V W A B hk hr hω hs hp h0 f)
  exact (sum_slice V W n hz.1).symm.trans
    (Finset.sum_eq_zero fun i hi => vanish i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

include hr h1 hv hω in
theorem project_kernel (hk : k + D.h ≠ 0) (n : ℕ) (hn : k ∉ resonances D W B n)
    {z : M ⊗[ℂ] N} (hz : z ∈ piece (ambient V W) (A.tensor B) n)
    (he : project (VacuumMoments.bra V hv) z = 0) : z = 0 := by
  refine project_kernel_of_test D V W A B hr h1 hv hω hk n ?_ hz he
  intro i hi _ _ _ _ y hy hcas
  by_contra hne
  exact hn (Set.mem_iUnion₂.mpr ⟨i, hi, y, hy, hne, hcas⟩)

/-- Contraction against the first vacuum, restricted to the commutant. -/
def horizontalMap (hr : Realized V.toPreVertexAlgebra.toSuper A) (h1 : WeightOne V A)
    (hv : V.vacuum ≠ 0) (n : ℕ) :
    piece (ambient V W) (A.tensor B) n →ₗ[ℂ] horizontal W B n :=
  ((project (VacuumMoments.bra V hv)).comp (piece (ambient V W) (A.tensor B) n).subtype).codRestrict
    _ (fun x => project_horizontal V W A B hr h1 hv n x.property)

include hω in
theorem horizontalMap_injective (hk : k + D.h ≠ 0) (n : ℕ) (hn : k ∉ resonances D W B n) :
    Function.Injective (horizontalMap V W A B hr h1 hv n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact Subtype.ext (project_kernel D V W A B hr h1 hv hω hk n hn x.property
    (congrArg Subtype.val hx))

include hr h1 hv hω in
theorem horizontal_upper_bound (hk : k + D.h ≠ 0) (n : ℕ) (hn : k ∉ resonances D W B n) :
    Module.finrank ℂ (piece (ambient V W) (A.tensor B) n) ≤
      Module.finrank ℂ (horizontal W B n) :=
  LinearMap.finrank_le_finrank_of_injective
    (horizontalMap_injective D V W A B hr h1 hv hω hk n hn)

theorem universal_weightOne [FiniteDimensional ℂ 𝔤] (k : ℂ) (hk : k + D.h ≠ 0) :
    WeightOne (affineVOA D k hk) (universal D k) := by
  intro a
  change currentState D k a ∈ (affineVOA D k hk).toPreVertexAlgebra.gradingC 1
  rw [← Int.cast_one (R := ℂ), PreVertexAlgebra.gradingC_intCast]
  exact currentState_mem_grading D k a

theorem simple_weightOne [FiniteDimensional ℂ 𝔤] (k : ℂ) (hk : k + D.h ≠ 0) :
    WeightOne (simpleVOA D k hk) (simple D k hk) := by
  intro a
  let X := simpleVOA D k hk
  change mode (X.Y (simpleCurrentState D k hk a)) (-1) X.vacuum ∈
    X.toPreVertexAlgebra.gradingC 1
  rw [(X.creation _).1, ← Int.cast_one (R := ℂ), PreVertexAlgebra.gradingC_intCast,
    simple_grading_one_eq_range]
  exact LinearMap.mem_range_self _ _

/-- Reversing the two factors preserves the diagonal invariant condition
and the total degree. -/
theorem comm_mem_piece {n : ℂ} {z : M ⊗[ℂ] N}
    (hz : z ∈ piece (ambient V W) (A.tensor B) n) :
    TensorProduct.comm ℂ M N z ∈ piece (ambient W V) (B.tensor A) n := by
  constructor
  · refine TensorVA.tenGrading_induction _ _ (motive := fun t =>
      TensorProduct.comm ℂ M N t ∈ (ambient W V).grading n) ?_ ?_ ?_ ?_ hz.1
    · simp
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x hx
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
    · intro d x hx y hy
      rw [TensorProduct.comm_tmul]
      exact TensorVA.tmul_mem_tenGrading _ _ hy (by rwa [sub_sub_cancel])
  · intro m hm a
    have e (t : M ⊗[ℂ] N) : (B.tensor A).op m a (TensorProduct.comm ℂ M N t) =
        TensorProduct.comm ℂ M N ((A.tensor B).op m a t) := by
      induction t with
      | tmul x y =>
        rw [TensorProduct.comm_tmul, tensor_tmul, tensor_tmul, map_add,
          TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    erw [e, hz.2 m hm, map_zero]

theorem swap_bound (n : ℕ) :
    Module.finrank ℂ (piece (ambient V W) (A.tensor B) n) ≤
      Module.finrank ℂ (piece (ambient W V) (B.tensor A) n) := by
  let : FiniteDimensional ℂ (piece (ambient W V) (B.tensor A) n) :=
    piece_finite (ambient W V) (B.tensor A) n
  let f := ((TensorProduct.comm ℂ M N).toLinearMap.comp
    (piece (ambient V W) (A.tensor B) n).subtype).codRestrict
    (piece (ambient W V) (B.tensor A) n) (fun x => comm_mem_piece V W A B x.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun _ _ e =>
    Subtype.ext ((TensorProduct.comm ℂ M N).injective (congrArg Subtype.val e))

end
end VOA.AffineGeneral.VacuumCurrents
