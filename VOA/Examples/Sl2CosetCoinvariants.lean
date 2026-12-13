/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2CosetSimplicity

/-!
# Counting diagonal sl₂ invariants by horizontal coinvariants

The quotient by the image of the diagonal Sugawara energy retains all
current invariants. In that quotient, negative and zero diagonal modes
vanish. This moves every negative current from a universal first factor
onto the second and bounds the commutant in each weight. The argument
does not require simplicity or a nonsingular form on the first factor.
-/

namespace VOA.Sl2Sugawara

open Sl2SemiInfinite Sl2Coset Sl2DiagonalProjection Sl2CosetSimplicity
open scoped TensorProduct

noncomputable section

section Energy

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {V : SuperVertexAlgebra M} {k : ℂ} (A : AffineSl2Action V k)
  (T : TranslationCovariant V) (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)

include T hk hV in
/-- The shifted energy is onto for every positive integral shift. -/
theorem shifted_energy_surjective (n : ℕ) (hn : 0 < n) (x : M) :
    ∃ y, energy A y + (n : ℂ) • y = x := by
  obtain ⟨S, _, hx, hS⟩ := finite_piece A x
  let f : Module.End ℂ S := (energy A).restrict (fun {_} hy => hS _ hy) +
    (n : ℂ) • LinearMap.id
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have e : energy A y.val + (n : ℂ) • y.val = 0 := congrArg Subtype.val hy
    have he : energy A y.val = -(n : ℂ) • y.val := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left e
    have hz := (eigen_nonpos_all A T hk hV he).2
    exact Subtype.ext ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne'))
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi (⟨x,hx⟩ : S)
  exact ⟨y, congrArg Subtype.val hy⟩

include T hk hV in
/-- Nonpositive current modes land in the image of the energy.
For a negative index this uses the absence of negative integral
eigenvalues. For index zero it uses the trivial horizontal action. -/
theorem current_mem_energy_range (a : Fin 3) (m : ℤ) (hm : m ≤ 0) (x : M) :
    Jop A a m x ∈ LinearMap.range (energy A) := by
  rcases hm.eq_or_lt with rfl | h
  · obtain ⟨u,hu,v,rfl⟩ := split_energy A T hk hV x
    have e := current_energy A T hk.ne a 0 v
    rw [Int.cast_zero, zero_smul, sub_eq_zero] at e
    rw [map_add, show Jop A a 0 u = 0 from hu a 0 le_rfl, zero_add, e]
    exact LinearMap.mem_range_self _ _
  · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    obtain ⟨y,rfl⟩ := shifted_energy_surjective A T hk hV n (by omega) x
    refine ⟨Jop A a m y, ?_⟩
    have e := current_energy A T hk.ne a m y
    have en : (m : ℂ) = -(n : ℂ) := by exact_mod_cast (by omega : m = -(n : ℤ))
    rw [en, neg_smul] at e
    rw [map_add, map_smul]
    linear_combination (norm := module) -e

include T hk hV in
theorem energy_quotient_injOn :
    Set.InjOn (LinearMap.range (energy A)).mkQ (cosetSubspace A : Set M) := by
  intro x hx y hy he
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq (LinearMap.range (energy A))).mp he
  have h : energy A z ∈ cosetSubspace A := hz.symm ▸ (cosetSubspace A).sub_mem hx hy
  have hz' := (energy_zero_iff A T hk hV z).mpr ((energy_mem_iff A T hk hV).mp h)
  exact sub_eq_zero.mp (hz.symm.trans hz')

end Energy

open Sl2CosetConcrete Sl2DiagonalQuotient

/-- Relations defining coinvariants for the horizontal Lie algebra. -/
def horizontalRelations {N : Type*} [AddCommGroup N] [Module ℂ N]
    {R : SuperVertexAlgebra N} {l : ℂ} (B : AffineSl2Action R l) : Submodule ℂ N :=
  ⨆ a, LinearMap.range (Jop B a 0)

section Diagonal

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N) {k l : ℂ}
  (A : AffineSl2Action V.toPreVertexAlgebra.toSuper k)
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)
  (hd : Nonresonant (k + l)) (hg : iterProdSpan V (Set.range A.current) = ⊤)

local notation "D" => TranslatedAffineSl2Action.toAffineSl2Action (diagonal V W A B)
local notation "T" => TranslatedAffineSl2Action.translation (diagonal V W A B)
local notation "G" => TensorVA.tenGrading V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
local notation "R" => LinearMap.range (energy D)
local notation "Q" => Submodule.mkQ R
local notation "U" => TensorProduct.mk ℂ M N V.vacuum

include hd in
theorem transfer (a : Fin 3) (n : ℤ) (hn : n ≤ 0) (x : M) (y : N) :
    Q (V.smul (A.current a) n x ⊗ₜ[ℂ] y) = Q (x ⊗ₜ[ℂ] (-W.smul (B.current a) n y)) := by
  apply (Submodule.Quotient.eq R).mpr
  rw [TensorProduct.tmul_neg, sub_neg_eq_add]
  have h := current_mem_energy_range D T hd
    (natSupported_tensorSVA _ _ _ _ _ (voaNatSupported V) (voaNatSupported W)) a n hn
    (x ⊗ₜ[ℂ] y)
  exact (tensorCurrentMode_tmul A B a n x y) ▸
    (show mode (TensorVA.tenY _ _ (tensorCurrentState A B a)) n (x ⊗ₜ[ℂ] y) ∈ R from h)

include hd in
theorem horizontal_le_ker : horizontalRelations B ≤ LinearMap.ker ((Q).comp U) := by
  apply iSup_le
  rintro a _ ⟨y,rfl⟩
  have h := transfer V W A B hd a 0 le_rfl V.vacuum y
  rw [PreVertexAlgebra.smul_vacuum_zero, TensorProduct.zero_tmul, map_zero,
    TensorProduct.tmul_neg, map_neg, eq_comm, neg_eq_zero] at h
  exact h

include hd hg in
theorem vacuum_representative (z : M ⊗[ℂ] N) : ∃ y, Q z = Q (U y) := by
  suffices h : Q z ∈ LinearMap.range ((Q).comp U) by
    obtain ⟨y,hy⟩ := h
    exact ⟨y,hy.symm⟩
  let S := LinearMap.range ((Q).comp U)
  induction z with
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | tmul x y =>
    have hx : x ∈ iterProdSpan V (Set.range A.current) := by rw [hg]; trivial
    unfold iterProdSpan at hx
    refine Submodule.span_induction (p := fun w _ => ∀ u, Q (w ⊗ₜ[ℂ] u) ∈ S)
      ?_ ?_ ?_ ?_ hx y
    · intro w hw
      change IsIterProd V (Set.range A.current) w at hw
      induction hw with
      | vacuum => exact fun u => ⟨u,rfl⟩
      | step s hs m hm w _ ih =>
        obtain ⟨a,rfl⟩ := hs
        intro u
        rw [transfer V W A B hd a (-m) (by omega)]
        exact ih _
    · intro u
      rw [TensorProduct.zero_tmul, map_zero]
      exact S.zero_mem
    · intro w t _ _ hw ht u
      rw [TensorProduct.add_tmul, map_add]
      exact S.add_mem (hw u) (ht u)
    · intro c w _ hw u
      rw [← TensorProduct.smul_tmul', map_smul]
      exact S.smul_mem _ (hw u)

private theorem proj_comm {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (P : ℂ → Submodule ℂ X) (S : ℂ → Submodule ℂ Y)
    [DirectSum.Decomposition P] [DirectSum.Decomposition S]
    (f : X →ₗ[ℂ] Y) (hf : ∀ d x, x ∈ P d → f x ∈ S d) (d : ℂ) (x : X) :
    homogProj S d (f x) = f (homogProj P d x) := by
  obtain ⟨s,hs,hs0⟩ := exists_sum_homogProj P x
  have eq : f x = ∑ i ∈ s, f (homogProj P i x) := by rw [← map_sum, hs]
  rw [eq, map_sum, Finset.sum_eq_single d]
  · exact homogProj_of_mem S (hf _ _ (homogProj_mem P d x))
  · exact fun i _ hi => homogProj_of_mem_ne S hi (hf i _ (homogProj_mem P i x))
  · intro hi
    rw [hs0 d hi, map_zero, map_zero]

include hd hg in
theorem graded_representative (d : ℂ) {z : M ⊗[ℂ] N} (hz : z ∈ G d) :
    ∃ y ∈ W.toPreVertexAlgebra.gradingC d, Q z = Q (U y) := by
  let P := W.toPreVertexAlgebra.gradingC
  let X := TensorVA.tensorSVA V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
    (voaParityCompatible V) (voaParityCompatible W) (voaTensorGradingHyp V W)
  let : DirectSum.Decomposition G := X.isInternal.chooseDecomposition G
  let : DirectSum.Decomposition P := W.toPreVertexAlgebra.toSuper.isInternal.chooseDecomposition P
  have hu (i : ℂ) (y : N) (hy : y ∈ P i) : U y ∈ G i := by
    have h := tmul_mem_tenGrading_add V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      (k := i) V.toPreVertexAlgebra.toSuper.vacuum_mem hy
    rw [zero_add] at h
    exact h
  obtain ⟨y,hy⟩ := vacuum_representative V W A B hd hg z
  have he := BRST.homogProj_mem_range G (e := Equiv.refl ℂ) (energy_grade D) d
    ((Submodule.Quotient.eq R).mp hy)
  rw [map_sub, homogProj_of_mem G hz, proj_comm P G U hu] at he
  exact ⟨_, homogProj_mem P d y, (Submodule.Quotient.eq R).mpr he⟩

include hd hg in
/-- Uniform coefficientwise bound by the horizontal coinvariants of the
second factor. There is no generic-level or specialization step. -/
theorem coset_finrank_le_coinvariants (d : ℂ) :
    Module.finrank ℂ (cosetSubspace D ⊓ G d : Submodule ℂ (M ⊗[ℂ] N)) ≤
      Module.finrank ℂ ((W.toPreVertexAlgebra.gradingC d).map (horizontalRelations B).mkQ) := by
  let S := cosetSubspace D ⊓ G d
  let P := (W.toPreVertexAlgebra.gradingC d).map (horizontalRelations B).mkQ
  let f := (horizontalRelations B).liftQ ((Q).comp U) (horizontal_le_ker V W A B hd)
  have : FiniteDimensional ℂ (W.toPreVertexAlgebra.gradingC d) :=
    W.toPreVertexAlgebra.toSuper.finrank d
  have h (z : S) : Q z.val ∈ P.map f := by
    obtain ⟨y,hy,he⟩ := graded_representative V W A B hd hg d z.property.2
    exact ⟨_, Submodule.mem_map_of_mem hy, he.symm⟩
  let g : S →ₗ[ℂ] P.map f := ((Q).comp S.subtype).codRestrict _ h
  refine le_trans (LinearMap.finrank_le_finrank_of_injective (f := g) ?_)
    (Submodule.finrank_map_le f P)
  intro x y he
  exact Subtype.ext (energy_quotient_injOn D T hd
    (natSupported_tensorSVA _ _ _ _ _ (voaNatSupported V) (voaNatSupported W))
    x.property.1 y.property.1 (congrArg Subtype.val he))

end Diagonal

open AffineVOA AffineVOA.Inst AffineSl2GeneralRigidity

/-- The universal first factor meets the generation hypothesis at every
noncritical level, including levels with singular vectors. -/
theorem universal_generated (k : ℂ) (hk : k + 2 ≠ 0) :
    iterProdSpan (universal k hk) (Set.range (universalAction k hk).current) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← wordStateA_span k]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  induction w with
  | nil => exact vacuum_mem_iterProdSpan _ _
  | cons ai w ih =>
    rw [wordStateA_cons, ← smul_currentState_eq_J k hk,
      show -(ai.2 : ℤ) - 1 = -((ai.2 : ℤ) + 1) by omega]
    exact smul_mem_iterProdSpan _ _ (Set.mem_range_self ai.1) (by omega) ih

end
end VOA.Sl2Sugawara
