/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Algebra.Lie.Killing
import VOA.Core.SuperBorcherdsIdentity
import VOA.Gauging.Currents
import VOA.Gauging.DualPair
import VOA.Gauging.StressTensor

/-!
# The conformal vector of relative cohomology

Let a gauge datum be given in a vertex superalgebra with a stress tensor `S` for which the ghosts
are primary of weights one and zero and the matter currents are primary of weight one. Then `S`
lies in the relative subspace, and

`Q S = -∑ₐ tr(ad eₐ) cᵃ₍₋₃₎𝟙`.

So `S` is closed if the gauge algebra is **unimodular**, meaning `tr (ad x) = 0` for all `x`, and
only then if the vacuum is nonzero. In that case the class of `S` is a conformal vector for the
relative cohomology, with the central charge of the total algebra.

## Main definitions and results

* `Unimodular`, with `Unimodular.of_form` for Lie algebras with an invariant nondegenerate form,
  `Unimodular.of_perfect` and `Unimodular.of_lieData`.
* `Gauge.Conformal`: the hypotheses on `S`.
* `Gauge.Conformal.stress_mem_relative`, `Gauge.Conformal.Q_stress`,
  `Gauge.Conformal.Q_stress_eq_zero_iff`: the statements above.
* `Gauge.Conformal.number_stress`: the stress tensor has ghost number zero.
* `Gauge.Conformal.nearVOA`: **relative cohomology as a super near-VOA**.
* `Gauging.Currents.nearVOA`: the case of matter tensored with ghosts, where the central charge
  is that of the matter minus twice the dimension of the gauge algebra.
* `Gauging.Currents.tensor_two`: if the stress tensors of two factors of the matter have vanishing
  second product with the currents, so does the sum.
* `Gauging.Currents.L_one_eq_zero`: if `L₁` vanishes on the matter states of weight one, it vanishes
  on relative cohomology in weight one.
-/

namespace VOA.AffineGeneral

open ComplexFermion Sl2SemiInfinite
open Module (End)
open scoped TensorProduct

noncomputable section

/-- A Lie algebra whose adjoint representation has vanishing trace. This is meant for
finite-dimensional Lie algebras, since `LinearMap.trace` is zero in infinite dimension. -/
def Unimodular (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] : Prop :=
  ∀ x : 𝔤, LinearMap.trace ℂ 𝔤 (LieAlgebra.ad ℂ 𝔤 x) = 0

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

theorem Unimodular.iff_basis {ι : Type*} (e : Module.Basis ι ℂ 𝔤) :
    Unimodular 𝔤 ↔ ∀ a, LinearMap.trace ℂ 𝔤 (LieAlgebra.ad ℂ 𝔤 (e a)) = 0 :=
  ⟨fun h a => h (e a), fun h x => LinearMap.congr_fun (e.ext h :
    LinearMap.trace ℂ 𝔤 ∘ₗ (LieAlgebra.ad ℂ 𝔤 : 𝔤 →ₗ[ℂ] End ℂ 𝔤) = 0) x⟩

/-- A Lie algebra with an invariant nondegenerate form is unimodular. This includes all
reductive Lie algebras. -/
theorem Unimodular.of_form [FiniteDimensional ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    (hκ : κ.Nondegenerate) (hinv : κ.lieInvariant 𝔤) : Unimodular 𝔤 := fun x =>
  Gauging.DualPair.trace_eq_zero hκ fun u v => hinv x u v

theorem Unimodular.of_isKilling [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤] :
    Unimodular 𝔤 :=
  .of_form (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤)
    (LieModule.traceForm_lieInvariant ℂ 𝔤 𝔤)

/-- A perfect Lie algebra is unimodular. -/
theorem Unimodular.of_perfect (h : LieModule.lowerCentralSeries ℂ 𝔤 𝔤 1 = ⊤) : Unimodular 𝔤 :=
  fun x => LieModule.trace_toEnd_eq_zero_of_mem_lcs ℂ 𝔤 𝔤 le_rfl (h ▸ LieSubmodule.mem_top x)

theorem Unimodular.of_abelian [IsLieAbelian 𝔤] : Unimodular 𝔤 := fun x => by
  rw [show LieAlgebra.ad ℂ 𝔤 x = 0 from LinearMap.ext fun y => trivial_lie_zero 𝔤 𝔤 x y, map_zero]

theorem Unimodular.of_lieData {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (D : LieData κ ι) : Unimodular 𝔤 := (iff_basis D.basis).mpr fun a => by
  rw [← trace_adMatrix, ← neg_eq_zero, ← D.structureConstant_diag_sum a, Matrix.trace,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (D.structureConstant_antisymm i a i).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {U : Gauging.Space V}

open Gauging (Primary StressTensor)

section Fermions

variable {F : Family ι U.va} {w : V} (hw : w ∈ U.va.parity 0)
  (hb : ∀ a, Primary U w 1 (F.ψ a)) (hc : ∀ a, Primary U w 0 (F.χ a))

include hw hb hc in
/-- The second product of a stress tensor with a ghost bilinear is a trace. -/
theorem two_state (X : Matrix ι ι ℂ) :
    mode (U.va.Y w) 2 (F.state X) = Matrix.trace X • U.va.vacuum := by
  change mode (U.va.Y w) 2 (∑ i, ∑ j, X i j • mode (U.va.Y (F.ψ i)) (-1) (F.χ j)) = _
  have h (i j : ι) : mode (U.va.Y w) 2 (mode (U.va.Y (F.ψ i)) (-1) (F.χ j)) =
      if i = j then U.va.vacuum else 0 := by
    rw [(hb i).comm hw (F.odd i 0), (hc j).high 2 le_rfl, map_zero, zero_add,
      show (2 : ℤ) + -1 - 1 = 0 by norm_num, F.product i j 0 1 0 le_rfl]
    have : ((1 - 1 : ℂ) * ((2 : ℤ) : ℂ) - ((-1 : ℤ) : ℂ)) = 1 := by norm_num
    rw [this, one_smul]
    exact if_congr ⟨fun h => h.1, fun h => ⟨h, by decide, rfl⟩⟩ rfl rfl
  simp only [map_sum, map_smul, h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.trace, Matrix.diag_apply, Finset.sum_smul]

end Fermions

namespace Gauge

/-- The second product of the ghost stress tensor with a state of weight one vanishes if all
antighost zero modes annihilate the state. -/
theorem stress_two {c : ℂ} (S : StressTensor U c) (F : Family ι U.va) {x : V}
    (hx : x ∈ U.va.grading 1) (hb : ∀ a, mode (U.va.Y (F.ψ a)) 0 x = 0) :
    mode (U.va.Y (stress F)) 2 x = 0 := by
  -- A mode of a ghost field that lowers the weight by more than one annihilates `x`.
  have high (a : ι) (k : Fin 2) (n : ℤ) (hn : 2 ≤ n + k) : mode (U.va.Y (F.gen a k)) n x = 0 := by
    have h := U.va.grading_mode _ (F.weight a k) _ hx n
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rwa [ite_eq_left rfl, show (1 : ℂ) + 1 - n - 1 = ((1 - n : ℤ) : ℂ) by push_cast; ring,
        U.pos.int _ (by simp at hn; omega), Submodule.mem_bot] at h
    · rwa [ite_eq_right one_ne_zero, show (0 : ℂ) + 1 - n - 1 = ((-n : ℤ) : ℂ) by push_cast; ring,
        U.pos.int _ (by simp at hn; omega), Submodule.mem_bot] at h
  rw [stress, Family.mode_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  refine (S.nearVOA.mode_iterateε (F.odd a 1) (F.odd a 0) (-2) 2 x).trans
    (finsum_eq_zero_of_forall_eq_zero fun i => ?_)
  have h0 : mode (U.va.Y (F.ψ a)) (2 + i) x = 0 := high a 0 _ (by simp)
  have h1 : mode (U.va.Y (F.ψ a)) (-2 + 2 - i) (mode (U.va.Y (F.χ a)) i x) = 0 := by
    rcases i with _ | i
    · have h := LinearMap.congr_fun (F.car a a 0 1 0 0) x
      rw [ite_eq_right (by simp), LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
        hb, map_zero, add_zero] at h
      exact h
    · rw [show mode (U.va.Y (F.χ a)) ((i + 1 : ℕ) : ℤ) x = 0 from high a 1 _ (by simp; omega),
        map_zero]
  change _ • (mode (U.va.Y (F.χ a)) (-2 - i) (mode (U.va.Y (F.ψ a)) (2 + i) x) -
    _ • mode (U.va.Y (F.ψ a)) (-2 + 2 - i) (mode (U.va.Y (F.χ a)) i x)) = 0
  rw [h0, h1, map_zero, smul_zero, sub_zero, smul_zero]

variable {e : Module.Basis ι ℂ 𝔤} {F : Family ι U.va} {A : Gauge e F} {c : ℂ}
  {S : StressTensor U c}

/-- Compatibility of a gauge datum with a stress tensor. -/
structure Conformal (A : Gauge e F) (S : StressTensor U c) : Prop where
  antighost : ∀ a, Primary U S.vector 1 (F.ψ a)
  ghost : ∀ a, Primary U S.vector 0 (F.χ a)
  current : ∀ a, mode (U.va.Y S.vector) 2 (A.K a) = 0

namespace Conformal

variable (H : A.Conformal S)
include H

theorem two_total (a : ι) : mode (U.va.Y S.vector) 2 (A.total a) =
    LinearMap.trace ℂ 𝔤 (LieAlgebra.ad ℂ 𝔤 (e a)) • U.va.vacuum := by
  rw [total, map_add, H.current, zero_add, adjointGhost,
    two_state S.even H.antighost H.ghost, trace_adMatrix]

theorem two_q : mode (U.va.Y S.vector) 2 A.q =
    ∑ a, LinearMap.trace ℂ 𝔤 (LieAlgebra.ad ℂ 𝔤 (e a)) • F.χ a := by
  have h (a : ι) : mode (U.va.Y S.vector) 2 (mode (U.va.Y (F.χ a)) (-1) (A.K a + A.total a)) =
      LinearMap.trace ℂ 𝔤 (LieAlgebra.ad ℂ 𝔤 (e a)) • F.χ a +
        ∑ j, structureConstant e j a a • F.χ j := by
    rw [(H.ghost a).comm S.even (F.odd a 1), map_add, H.current, H.two_total, zero_add, map_smul,
      (U.va.creation _).1, show (2 : ℤ) + -1 - 1 = 0 by norm_num, total, map_add, map_add,
      A.free a 1 a 0 le_rfl, zero_add, zero_add, adjointGhost, F.reverse_χ _ _ 0 le_rfl,
      ite_eq_left rfl, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, adMatrix, structureConstant_antisymm e a j a]
    congr 1
    push_cast
    ring
  have h' (j : ι) : ∑ a, structureConstant e j a a =
      LinearMap.trace ℂ 𝔤 (LieAlgebra.ad ℂ 𝔤 (e j)) := (trace_adMatrix e j).symm ▸ rfl
  rw [q, map_smul, map_sum, Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun a j => structureConstant e j a a • F.χ j)]
  simp only [← Finset.sum_smul, h']
  rw [← two_smul ℂ, smul_smul]
  norm_num

/-- The stress tensor lies in the relative subspace. -/
theorem stress_mem_relative : S.vector ∈ A.relative := by
  refine (A.mem_relative _).mpr ⟨fun a => ?_, fun a => ?_⟩
  · rw [S.zeroMode_of_weight_one (F.weight a 0) (F.odd a 0), (H.antighost a).high 2 le_rfl,
      map_zero, mode_zero, LinearMap.zero_apply, neg_zero]
  · rw [S.zeroMode_of_weight_one (A.total_wt a) (A.total_even a), H.two_total, map_smul,
      mode_smul, LinearMap.smul_apply, mode_apply, U.va.vacuum_Y, FormalDist.one_apply,
      ite_eq_right (by decide), LinearMap.zero_apply, smul_zero, neg_zero]

/-- The stress tensor has ghost number zero. -/
theorem number_stress : F.number S.vector = 0 := by
  have hw : F.state 1 ∈ U.va.grading 1 := by
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have h := U.va.grading_mode _ (F.weight i 0) _ (F.weight j 1) (-1)
    norm_num at h
    exact h
  change -mode (U.va.Y (F.state 1)) 0 S.vector = 0
  rw [S.zeroMode_of_weight_one hw (F.even 1), two_state S.even H.antighost H.ghost, map_smul,
    mode_smul, LinearMap.smul_apply, mode_apply, U.va.vacuum_Y, FormalDist.one_apply,
    ite_eq_right (by decide), LinearMap.zero_apply, smul_zero, neg_zero, neg_zero]

/-- The BRST charge on the stress tensor. -/
theorem Q_stress : A.Q S.vector = -∑ a, LinearMap.trace ℂ 𝔤 (LieAlgebra.ad ℂ 𝔤 (e a)) •
    mode (U.va.Y (F.χ a)) (-3) U.va.vacuum := by
  rw [Q, S.zeroMode_of_weight_one A.weight A.odd, H.two_q, Family.mode_sum]
  simp only [map_smul, mode_smul, LinearMap.smul_apply]

/-- **The stress tensor is closed** if the gauge algebra is unimodular. -/
theorem Q_stress_eq_zero (hu : Unimodular 𝔤) : A.Q S.vector = 0 := by
  rw [H.Q_stress, Finset.sum_eq_zero fun a _ => by rw [hu, zero_smul], neg_zero]

/-- The stress tensor is closed only if the gauge algebra is unimodular. -/
theorem Q_stress_eq_zero_iff (hne : U.va.vacuum ≠ 0) : A.Q S.vector = 0 ↔ Unimodular 𝔤 := by
  refine ⟨fun h => (Unimodular.iff_basis e).mpr fun a => ?_, H.Q_stress_eq_zero⟩
  have hb (j : ι) : mode (U.va.Y (F.ψ a)) 2 (mode (U.va.Y (F.χ j)) (-3) U.va.vacuum) =
      if a = j then U.va.vacuum else 0 := by
    have := LinearMap.congr_fun (F.car a j 0 1 2 (-3)) U.va.vacuum
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      (U.va.creation _).2 2 zero_le_two, map_zero, add_zero] at this
    refine this.trans ?_
    by_cases h : a = j <;> simp [h]
  have : mode (U.va.Y (F.ψ a)) 2 (A.Q S.vector) = 0 := by rw [h, map_zero]
  rw [H.Q_stress, map_neg, map_sum, neg_eq_zero] at this
  simp only [map_smul, hb, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at this
  exact (smul_eq_zero.mp this).resolve_right hne

variable (hu : Unimodular 𝔤)

/-- **Relative BRST cohomology as a super near-VOA.** -/
def nearVOA : SuperNearVOA A.relativeComplex.Coh :=
  BRST.BRSTComplex.relativeNearVOA (W := S.nearVOA) A.absolute A.relativeSubalgebra A.relative_Q
    A.internal H.stress_mem_relative (H.Q_stress_eq_zero hu)

/-- The central charge is that of the total stress tensor. -/
@[simp] theorem nearVOA_centralCharge : (H.nearVOA hu).centralCharge = c := rfl

@[simp] theorem nearVOA_toSuperVertexAlgebra :
    (H.nearVOA hu).toSuperVertexAlgebra = A.cohomology := rfl

theorem nearVOA_conformalVector : (H.nearVOA hu).conformalVector =
    A.cls S.vector H.stress_mem_relative (H.Q_stress_eq_zero hu) := rfl

/-- `L₁` vanishes on the classes of weight one if it vanishes on the relative states of weight
one. -/
theorem L_one_eq_zero (h1 : ∀ x ∈ A.relative, x ∈ U.va.grading 1 →
    mode (U.va.Y S.vector) 2 x = 0) {y : A.relativeComplex.Coh}
    (hy : y ∈ (H.nearVOA hu).grading 1) : (H.nearVOA hu).L 1 y = 0 := by
  obtain ⟨x, hx, rfl⟩ := A.relativeComplex.mem_gradingH.mp hy
  refine (A.cls_mode (hx := H.stress_mem_relative) (hxQ := H.Q_stress_eq_zero hu) (hy := x.1.2)
    (hyQ := congrArg Subtype.val (A.relativeComplex.mem_kerQ.mp x.2)) 2).trans ?_
  exact A.cls_eq_zero.mpr ⟨0, A.relative.zero_mem, (map_zero _).trans (h1 _ x.1.2 hx).symm⟩

end Conformal
end Gauge

/-! ### Matter tensored with ghosts -/

namespace Gauging.Currents

open RelativeEnergy (GhostPower)

/-- If the stress tensors of two factors have vanishing second product with the currents, so does
the stress tensor of the tensor product with the sum of the currents. -/
theorem tensor_two {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {U : Space M} {W : Space N} {B C : LinearMap.BilinForm ℂ 𝔤} {c d : ℂ} {X : Currents U.va B}
    {Z : Currents W.va C} {S : StressTensor U c} {R : StressTensor W d}
    (hX : ∀ x, mode (U.va.Y S.vector) 2 (X.K x) = 0)
    (hZ : ∀ x, mode (W.va.Y R.vector) 2 (Z.K x) = 0) (x : 𝔤) :
    mode ((U.tensor W).va.Y (S.tensor R).vector) 2 ((X.tensor Z).K x) = 0 := by
  change mode ((U.tensor W).va.Y (S.vector ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] R.vector)) 2
    (X.K x ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.K x) = 0
  rw [map_add, tensor_mode_add _ R.even, tensor_mode_add _ R.even, hX, hZ,
    (W.va.creation _).2 2 zero_le_two, (U.va.creation _).2 2 zero_le_two,
    TensorProduct.tmul_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    TensorProduct.zero_tmul, add_zero, add_zero]

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {T : Space M} {c : ℂ} {n : ℕ}
  (X : Currents T.va (-killingForm ℂ 𝔤)) (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n)
  (S : StressTensor T c) (hX : ∀ x, mode (T.va.Y S.vector) 2 (X.K x) = 0) (hu : Unimodular 𝔤)

include hX in
/-- Matter currents that are primary of weight one, with the standard ghosts. -/
theorem conformal : (X.standardGauge e P).Conformal (S.tensor P.stressTensor) where
  antighost a := (P.primary_ψ a).vacuum_tmul P.stress_even S.vector
  ghost a := (P.primary_χ a).vacuum_tmul P.stress_even S.vector
  current a := by
    refine (tensor_mode_add (U := T) (W := ghostSpace P) S.vector P.stressTensor.even 2
      (X.K (e a)) P.sva.vacuum).trans ?_
    rw [hX, TensorProduct.zero_tmul, (P.sva.creation _).2 2 zero_le_two, TensorProduct.tmul_zero,
      add_zero]

/-- **Conformal structure.** If the matter currents are primary and the gauge algebra is
unimodular, relative cohomology is a super near-VOA. -/
def nearVOA : SuperNearVOA (X.standardGauge e P).relativeComplex.Coh :=
  (X.conformal e P S hX).nearVOA hu

/-- Its central charge is that of the matter minus twice the dimension of the gauge algebra. -/
theorem nearVOA_centralCharge : (X.nearVOA e P S hX hu).centralCharge = c - 2 * n := by
  change c + -2 * n = _
  ring

@[simp] theorem nearVOA_toSuperVertexAlgebra :
    (X.nearVOA e P S hX hu).toSuperVertexAlgebra = (X.standardGauge e P).cohomology := rfl

/-- If `L₁` vanishes on the matter states of weight one, it vanishes on relative cohomology in
weight one. -/
theorem L_one_eq_zero (h1 : ∀ x ∈ T.va.grading 1, mode (T.va.Y S.vector) 2 x = 0)
    {y : (X.standardGauge e P).relativeComplex.Coh} (hy : y ∈ (X.nearVOA e P S hX hu).grading 1) :
    (X.nearVOA e P S hX hu).L 1 y = 0 := by
  refine (X.conformal e P S hX).L_one_eq_zero hu (fun x hr hx => ?_) hy
  have hb := (((X.standardGauge e P).mem_relative x).mp hr).1
  change mode ((T.tensor (ghostSpace P)).va.Y (S.vector ⊗ₜ[ℂ] P.sva.vacuum +
    T.va.vacuum ⊗ₜ[ℂ] Gauge.stress P.fields)) 2 x = 0
  rw [map_add, mode_add, LinearMap.add_apply]
  refine (congrArg₂ (· + ·) ?_ ((congrArg (fun s => mode ((T.tensor (ghostSpace P)).va.Y s) 2 x)
    (stress_tensor T (ghostSpace P) P.fields)).symm.trans
      (Gauge.stress_two (S.tensor P.stressTensor) _ hx hb))).trans (add_zero _)
  -- The matter part: a state of weight one is a sum of products `x ⊗ y`, where `x` has weight one
  -- or a smaller weight.
  refine TensorVA.tenGrading_induction T.va P.sva (motive := fun x =>
    mode ((T.tensor (ghostSpace P)).va.Y (S.vector ⊗ₜ[ℂ] P.sva.vacuum)) 2 x = 0) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    (fun a x hx => by rw [map_smul, hx, smul_zero]) (fun a x hx y hy => ?_) hx
  refine (tenY_left_unit T.va P.sva S.vector x y (-2 - 1)).trans ?_
  change mode (T.va.Y S.vector) 2 x ⊗ₜ[ℂ] y = 0
  by_cases hk : ∃ k : ℕ, (k : ℂ) = 1 - a
  · obtain ⟨_ | k, hk⟩ := hk
    · obtain rfl : a = 1 := by rw [Nat.cast_zero] at hk; linear_combination hk
      rw [h1 x hx, TensorProduct.zero_tmul]
    · have h := T.va.grading_mode _ S.weight _ hx 2
      rw [show (2 : ℂ) + a - ((2 : ℤ) : ℂ) - 1 = ((-1 - k : ℤ) : ℂ) by
        push_cast at hk ⊢; linear_combination hk, T.pos.int _ (by omega), Submodule.mem_bot] at h
      rw [h, TensorProduct.zero_tmul]
  · rw [P.nat _ hk, Submodule.mem_bot] at hy
    rw [hy, TensorProduct.tmul_zero]

end Gauging.Currents

end
end VOA.AffineGeneral
