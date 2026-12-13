/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CurrentQuadratic
import VOA.Examples.SimpleCurrentProjection
import VOA.Examples.DiagonalCurrentVOA

/-!
# Virasoro creation modes under first-vacuum projection

Translation projects to translation. The coset mode L(-2) projects
to the second L(-2) corrected by the quadratic creation operator.
The calculation works for any pair of realized current actions.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite InvariantCubic
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} {v : M} {w : N} (D : LieData κ ι)

open DiagonalProjection VacuumMoments

theorem sugawara_on_invariant (U : SuperVertexAlgebra M) (H : TranslationCovariant U)
    (he : ∀ a, a ∈ U.parity 0) (C : VacuumCurrents κ k U.vacuum)
    (hr : Realized U C) {x : M} (hx : x ∈ C.invariants) :
    mode (U.Y (sugawara D C)) (-1) x = (2 * (k + D.h))⁻¹ • creationSquare D C x := by
  have e (a : M) (ha : ∀ n : ℤ, 0 ≤ n → mode (U.Y a) n x = 0) (y : M) :
      mode (U.Y a) (-1) (mode (U.Y x) (-1) y) =
      mode (U.Y x) (-1) (mode (U.Y a) (-1) y) := by
    have h := H.mode_commutator_bound (he a) (he x) 0
      (fun j _ => ha j (Int.natCast_nonneg j)) (-1) (-1)
    simp only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty,
      sub_eq_zero] at h
    exact congrArg (fun f : End ℂ M => f y) h
  have move (a : 𝔤) (y : M) :
      mode (U.Y x) (-1) (C.op (-1) a y) = C.op (-1) a (mode (U.Y x) (-1) y) := by
    rw [← hr (-1) a]
    exact (e _ (fun n hn => by rw [hr]; exact hx n hn a) y).symm
  have hs := e _ (sugawara_zero D U H he C hr hx) U.vacuum
  rw [(U.creation x).1,(U.creation _).1] at hs
  rw [hs,sugawara,creationSquare_apply]
  simp only [map_smul,map_sum,move,(U.creation x).1]

variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (A : VacuumCurrents κ k V.vacuum) (B : VacuumCurrents κ l W.vacuum)
  (ra : Realized V.toPreVertexAlgebra.toSuper A)
  (rb : Realized W.toPreVertexAlgebra.toSuper B)
  (hw : WeightOne V A) (hv : V.vacuum ≠ 0)

local notation "P" => project (U := N) (bra V hv)
local notation "J" => A.tensor B
local notation "R" => ambient V W
local notation "Ω" => cosetOmega D V W A B

include ra hw in
theorem project_negative_current (a : 𝔤) {n : ℤ} (hn : n < 0) (x : M ⊗[ℂ] N) :
    P ((J).op n a x) = B.op n a (P x) := by
  have h : A.op (-1) a V.vacuum ∈ V.grading 1 := by
    rw [← V.toPreVertexAlgebra.gradingC_intCast,Int.cast_one]
    exact hw a
  have hm : mode (V.Y (A.op (-1) a V.vacuum)) n = A.op n a := ra n a
  have e := project_creation hv (by decide : (0 : ℤ) < 1) h hn (B.op n a) x
  rw [hm] at e
  exact e

include ra hw in
theorem project_creationSquare (x : M ⊗[ℂ] N) :
    P (creationSquare D J x) = creationSquare D B (P x) := by
  simp only [creationSquare_apply,map_sum,
    project_negative_current V W A B ra hw hv _ (by decide : (-1 : ℤ) < 0)]

theorem project_ambient_negative {n : ℤ} (hn : n < 0) (x : M ⊗[ℂ] N) :
    P (ambientL V W n x) = W.L n (P x) := by
  induction x with
  | tmul a b =>
    have h : bra V hv (V.L n a) = 0 := by
      apply (RigidBridge.vacCoeff_eq_iff hv _ _).mpr
      have e := ModeCommutant.mode_piHom V.conformal_mem (n+1) n a
      have hw := piHom_mem V n a
      rw [V.positivity _ hn, Submodule.mem_bot] at hw
      rw [hw, PreVertexAlgebra.smul_zero_right, show 2+n-(n+1)-1=0 by omega] at e
      rw [zero_smul]
      exact e.symm
    simp only [ambientL,LinearMap.add_apply,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,
      map_add,project_tmul,h,zero_smul,zero_add,map_smul]
  | add a b ha hb => simp only [map_add,ha,hb]

include ra rb in
theorem project_coset_translation {x : M ⊗[ℂ] N} (hx : x ∈ (J).invariants) :
    P (mode ((R).Y Ω) 0 x) = W.L (-1) (P x) := by
  have e := coset_mode D V W A B ra rb hx (-1) le_rfl
  rw [neg_add_cancel] at e
  rw [e,project_ambient_negative V W hv (by decide : (-1 : ℤ) < 0)]

include ra rb hw in
theorem project_coset_minus_two {x : M ⊗[ℂ] N} (hx : x ∈ (J).invariants) :
    P (mode ((R).Y Ω) (-1) x) = W.L (-2) (P x) -
      (2 * (k + l + D.h))⁻¹ • creationSquare D B (P x) := by
  have h := sugawara_on_invariant D R (ambient_translation V W) (ambient_even V W) J
    (tensor_realized V W A B ra rb) hx
  erw [cosetOmega,map_sub,mode_sub,LinearMap.sub_apply,h,map_sub,map_smul,
    project_creationSquare D V W A B ra hw hv]
  have he : mode ((R).Y (tensorConformal V W)) (-1) = ambientL V W (-2) :=
    tensorConformal_mode V W (-1)
  rw [he,project_ambient_negative V W hv (by decide : (-2 : ℤ) < 0)]

include ra rb hw in
/-- The two projected recursion rules on a coset with the restricted
state-field map and the difference conformal vector. -/
theorem projected_modes (Z : VertexOperatorAlgebra (J).invariants)
    (hm : ∀ m x, (Z.L m x).val = mode ((R).Y Ω) (m + 1) x.val)
    (r : ℂ) (he : (2 * (k + l + D.h))⁻¹ = r) :
    let f := (P).comp (J).invariants.subtype
    (∀ x, f (Z.L (-1) x) = W.L (-1) (f x)) ∧
    (∀ x, f (Z.L (-2) x) = W.L (-2) (f x) - r • creationSquare D B (f x)) := by
  subst r
  constructor
  · intro x
    change P (Z.L (-1) x).val = _
    rw [hm]
    exact project_coset_translation D V W A B ra rb hv x.property
  intro x
  change P (Z.L (-2) x).val = _
  rw [hm]
  exact project_coset_minus_two D V W A B ra rb hw hv x.property

variable [FiniteDimensional ℂ 𝔤] (k' : ℂ) (hk : k' + D.h ≠ 0)

theorem simple_project_injective :
    Function.Injective ((project (U := N) (bra (simpleVOA D k' hk)
      (simpleVOA_isSimple D k' hk).vacuum_ne_zero)).comp
      ((simple D k' hk).tensor B).invariants.subtype) := by
  intro x y h
  refine Subtype.ext (DiagonalProjection.injOn (simple_separates D k' hk)
    (fun p : 𝔤 × ℕ => B.op p.2 p.1) (x₁ := x.val) ?_ (x₂ := y.val) ?_ h)
  · exact DiagonalProjection.mem_iff.mpr fun ⟨a, m⟩ => x.property m (Int.natCast_nonneg m) a
  · exact DiagonalProjection.mem_iff.mpr fun ⟨a, m⟩ => y.property m (Int.natCast_nonneg m) a

end
end VOA.AffineGeneral.VacuumCurrents
