/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.HorizontalProjection

/-!
# Low weights of horizontal invariants

For a simple Lie algebra, the first current mode embeds the horizontal
invariants of weight two in the line spanned by the current map. The
argument also applies when the current map has a kernel. For projection
from a tensor product only the Casimirs in weights zero and one enter.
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

variable (V : VertexOperatorAlgebra M) (A : VacuumCurrents κ k V.vacuum)
local notation "G" => V.toPreVertexAlgebra.toSuper.grading

/-- A current as a state. -/
def currentMap {v : M} (X : VacuumCurrents κ k v) : 𝔤 →ₗ[ℂ] M :=
  (X.op (-1)).flip v

/-- Weight one is exhausted by the current states. -/
def SpansOne : Prop := G 1 ≤ LinearMap.range (currentMap A)

theorem universal_spansOne [FiniteDimensional ℂ 𝔤] (k : ℂ) (hk : k + D.h ≠ 0) :
    SpansOne (affineVOA D k hk) (universal D k) := by
  change (affineVOA D k hk).toPreVertexAlgebra.gradingC 1 ≤ LinearMap.range (currentState D k)
  rw [← Int.cast_one (R := ℂ), PreVertexAlgebra.gradingC_intCast]
  exact (grading_one_eq_range D k).le

theorem simple_spansOne [FiniteDimensional ℂ 𝔤] (k : ℂ) (hk : k + D.h ≠ 0) :
    SpansOne (simpleVOA D k hk) (simple D k hk) := by
  let X := simpleVOA D k hk
  change X.toPreVertexAlgebra.gradingC 1 ≤ _
  rw [← Int.cast_one (R := ℂ), PreVertexAlgebra.gradingC_intCast, simple_grading_one_eq_range]
  rintro _ ⟨a, rfl⟩
  exact ⟨a, (X.creation (simpleCurrentState D k hk a)).1⟩

theorem currentMap_lie (x y : 𝔤) :
    A.op 0 x (currentMap A y) = currentMap A ⁅x, y⁆ := by
  change A.op 0 x (A.op (-1) y V.vacuum) = A.op (-1) ⁅x, y⁆ V.vacuum
  simp [A.comm 0 (-1), A.vacuum 0 le_rfl]

private theorem grade_zero : G 0 = Submodule.span ℂ {V.vacuum} := by
  change V.toPreVertexAlgebra.gradingC 0 = _
  rw [← Int.cast_zero (R := ℂ), PreVertexAlgebra.gradingC_intCast, V.vacuum_grade]

theorem casimir_grade_zero {x : M} (hx : x ∈ G 0) : horizontalCasimir D A x = 0 := by
  rw [grade_zero, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  simp [horizontalCasimir, A.vacuum 0 le_rfl]

theorem casimir_grade_one (hs : SpansOne V A) {x : M} (hx : x ∈ G 1) :
    horizontalCasimir D A x = (2 * D.h) • x := by
  obtain ⟨a, rfl⟩ := hs hx
  simp only [horizontalCasimir, LinearMap.sum_apply, Module.End.mul_apply, currentMap_lie,
    ← map_sum, D.casimir, map_smul]

/-- No resonances through weight two at a nonzero noncritical first level. -/
theorem not_resonant_low (hs : SpansOne V A) (r : ℂ) (hr : r ≠ 0)
    (hc : r + D.h ≠ 0) {n : ℕ} (hn : n ≤ 2) : r ∉ resonances D V A n := by
  intro h
  obtain ⟨i, hi, x, hx, hne, he⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨hi, hin⟩ := hi
  rcases hin.eq_or_lt with h | h
  · subst i
    rw [sub_self] at hx
    have hne' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact (smul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hne') hne)
      (he.symm.trans (casimir_grade_zero D V A hx))
  · have hi' : i = 1 := by omega
    have hn' : n = 2 := by omega
    subst i n
    norm_num at hx he
    rw [casimir_grade_one D V A hs hx] at he
    exact hr (by
      have e := (smul_eq_zero.mp (show (2 * D.h - 2 * (r + D.h)) • x = 0 by
        rw [sub_smul, he, sub_self])).resolve_right hne
      linear_combination -e / 2)

include D in
theorem current_primary_zero (hk : k ≠ 0) (hv : V.vacuum ≠ 0) {a : 𝔤}
    (ha : ∀ b, A.op 1 b (currentMap A a) = 0) : a = 0 := by
  apply D.form_right_nondegenerate
  intro b
  have h := A.comm 1 (-1) b a V.vacuum
  have hb : A.op 1 b (A.op (-1) a V.vacuum) = 0 := ha b
  norm_num [hb, A.vacuum 1 (by decide), A.vacuum 0 le_rfl] at h
  exact (mul_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right hv)).resolve_left hk

include D in
theorem currentMap_injective (hk : k ≠ 0) (hv : V.vacuum ≠ 0) :
    Function.Injective (currentMap A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  exact current_primary_zero D V A hk hv (fun b => by rw [ha, map_zero])

/-- A nonzero first level rules out a primary of weight one. The only possible
additional resonance through weight three then has bidegree (2,1). -/
theorem injective_through_three (W : VertexOperatorAlgebra N)
    (B : VacuumCurrents κ l W.vacuum) (hr : Realized V.toPreVertexAlgebra.toSuper A)
    (hw : WeightOne V A) (hv : V.vacuum ≠ 0) (hω : V.conformalVector = sugawara D A)
    (hs : SpansOne V A) (ht : SpansOne W B) (hk : k + D.h ≠ 0)
    (h0 : k ≠ 0) (h2 : 2 * k + D.h ≠ 0) (n : ℕ) (hn : n ≤ 3) :
    Function.Injective (horizontalMap V W A B hr hw hv n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  apply Subtype.ext
  refine project_kernel_of_test D V W A B hr hw hv hω hk n ?_ z.property
    (congrArg Subtype.val hz)
  rintro i ⟨hi, hin⟩ x hx hne hp y hy he
  by_cases e : i = 1
  · subst i
    rw [Nat.cast_one] at hx
    obtain ⟨a, rfl⟩ := hs hx
    exact (hne (by rw [current_primary_zero D V A h0 hv hp, map_zero])).elim
  rcases hin.eq_or_lt with rfl | h
  · rw [sub_self] at hy
    have hi' : (i : ℂ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    exact (smul_eq_zero.mp (he.symm.trans (casimir_grade_zero D W B hy))).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hk) hi')
  · have hi' : i = 2 := by omega
    have hn' : n = 3 := by omega
    subst i n
    norm_num at hy he
    rw [casimir_grade_one D W B ht hy] at he
    have hneq : 2 * D.h - 2 * (k + D.h) * 2 ≠ 0 := by
      intro heq
      apply h2
      linear_combination -heq / 2
    exact (smul_eq_zero.mp (show (2 * D.h - 2 * (k + D.h) * 2) • y = 0 by
      rw [sub_smul, he, sub_self])).resolve_left hneq

theorem horizontal_zero : Module.finrank ℂ (horizontal V A 0) ≤ 1 := by
  have h : horizontal V A 0 ≤ Submodule.span ℂ {V.vacuum} := by
    rw [← grade_zero]
    exact inf_le_left.trans (by simp)
  exact (Submodule.finrank_mono h).trans ((finrank_span_le_card {V.vacuum}).trans (by simp))

theorem horizontal_one (hd : D.h ≠ 0) (hs : SpansOne V A) :
    Module.finrank ℂ (horizontal V A 1) = 0 := by
  rw [Submodule.finrank_eq_zero, eq_bot_iff]
  intro x hx
  have hx' : x ∈ G 1 := by rw [← Nat.cast_one (R := ℂ)]; exact hx.1
  have h (a : 𝔤) : A.op 0 a x = 0 := (Submodule.mem_iInf _).mp hx.2 a
  have he := casimir_grade_one D V A hs hx'
  have e : horizontalCasimir D A x = 0 := by
    simp only [horizontalCasimir, LinearMap.sum_apply, Module.End.mul_apply, h,
      map_zero, Finset.sum_const_zero]
  exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp (he.symm.trans e)).resolve_left
    (mul_ne_zero two_ne_zero hd))

/-- A map out of the adjoint representation whose image is contained in
the image of another intertwiner is proportional to it. Lift the map along
that image and use a single eigenvector of the lift. -/
theorem adjoint_proportional [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]
    (ρ : 𝔤 →ₗ[ℂ] End ℂ M) (F J : 𝔤 →ₗ[ℂ] M)
    (hF : ∀ a b, ρ a (F b) = F ⁅a, b⁆) (hJ : ∀ a b, ρ a (J b) = J ⁅a, b⁆)
    (hle : LinearMap.range F ≤ LinearMap.range J) :
    ∃ c : ℂ, ∀ a, F a = c • J a := by
  have : Nontrivial 𝔤 := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := 𝔤)
      ⟨fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨s, hs⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  let f := F.codRestrict (LinearMap.range J) (fun a => hle (LinearMap.mem_range_self F a))
  let g : End ℂ 𝔤 := s ∘ₗ f
  have hg (a : 𝔤) : J (g a) = F a := congrArg Subtype.val (DFunLike.congr_fun hs (f a))
  obtain ⟨c, hc⟩ := g.exists_eigenvalue
  obtain ⟨v, hv, hn⟩ := hc.exists_hasEigenvector
  let I : LieIdeal ℂ 𝔤 :=
    { LinearMap.ker (F - c • J) with
      lie_mem := by
        intro a b hb
        simp only [Submodule.mem_carrier, SetLike.mem_coe, LinearMap.mem_ker,
          LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hb ⊢
        rw [← hF, hb, map_smul, hJ] }
  have hi : v ∈ I := by
    change v ∈ LinearMap.ker (F - c • J)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, ← hg,
      Module.End.mem_eigenspace_iff.mp hv, map_smul, sub_self]
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with he | he
  · rw [he] at hi
    exact (hn ((LieSubmodule.mem_bot v).mp hi)).elim
  · refine ⟨c, fun a => ?_⟩
    have ha : a ∈ I := by rw [he]; exact LieSubmodule.mem_top a
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (show a ∈ LinearMap.ker (F - c • J) from ha))

variable [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]
  (hd : D.h ≠ 0) (hk : k + D.h ≠ 0)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (h1 : WeightOne V A)
  (hs : SpansOne V A) (hω : V.conformalVector = sugawara D A)

include hd hk hr h1 hs hω

theorem horizontal_two_le : horizontal V A 2 ≤ Submodule.span ℂ {V.conformalVector} := by
  intro x hx
  have hx' : x ∈ G 2 := by
    have h : x ∈ G (2 : ℕ) := hx.1
    norm_num at h
    exact h
  have h0 (a : 𝔤) : A.op 0 a x = 0 := (Submodule.mem_iInf _).mp hx.2 a
  let F := (A.op 1).flip x
  have hf (a b : 𝔤) : A.op 0 a (F b) = F ⁅a, b⁆ := by
    change A.op 0 a (A.op 1 b x) = A.op 1 ⁅a, b⁆ x
    simp [A.comm 0 1, h0]
  have hle : LinearMap.range F ≤ LinearMap.range (currentMap A) := by
    rintro _ ⟨a, rfl⟩
    apply hs
    have h := current_shift V A hr h1 1 a 2 x hx'
    norm_num at h
    exact h
  obtain ⟨c, hc⟩ := adjoint_proportional (A.op 0) F (currentMap A) hf
    (currentMap_lie V A) hle
  have h : x - c • V.conformalVector ∈ A.invariants := by
    rw [mem_iff A D hd]
    constructor
    · intro a
      rw [map_sub, map_smul, hω, zero_sugawara, h0, smul_zero, sub_self]
    · intro a
      rw [map_sub, map_smul, hω, one_sugawara _ _ hk]
      exact sub_eq_zero.mpr (hc a)
  have hw : V.conformalVector ∈ G 2 := by
    change V.conformalVector ∈ V.toPreVertexAlgebra.gradingC 2
    rw [← Int.cast_ofNat (R := ℂ), PreVertexAlgebra.gradingC_intCast]
    exact V.conformal_mem
  have he := voa_L0_complex_grading V 2 _ ((G 2).sub_mem hx' ((G 2).smul_mem c hw))
  have hz := sugawara_zero D V.toPreVertexAlgebra.toSuper (voaTranslation V)
    (DSMor.mem_parity_zero_toSuper _) A hr h 1 (by decide)
  erw [← hω] at hz
  have hx0 := (smul_eq_zero.mp (he.symm.trans hz)).resolve_left two_ne_zero
  exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hx0).symm⟩

theorem horizontal_two : Module.finrank ℂ (horizontal V A 2) ≤ 1 :=
  (Submodule.finrank_mono (horizontal_two_le D V A hd hk hr h1 hs hω)).trans
    ((finrank_span_le_card {V.conformalVector}).trans (by simp))

end
end VOA.AffineGeneral.VacuumCurrents
