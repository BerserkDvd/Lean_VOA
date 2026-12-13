/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2CosetPBW
import VOA.Examples.Sl2HorizontalCount
import VOA.Examples.Sl2CosetConcreteVertex
import VOA.Examples.VirasoroTopSymbol
import VOA.Examples.VirasoroInstance
import VOA.Examples.Sl2CosetDescent

/-!
# The partition count for the diagonal sl₂ coset

The vacuum descendants supply a uniform lower bound. When horizontal
coinvariants of the second factor satisfy the corresponding upper bound,
these descendants form a basis of the entire commutant.
-/

namespace VOA.Sl2Sugawara

open AffineVOA AffineSl2GeneralRigidity Sl2SemiInfinite Sl2Coset Sl2CosetConcrete
open Sl2DiagonalQuotient VirModule Module

noncomputable section

variable (k : ℂ) (hk : k + 2 ≠ 0) {M : Type*} [AddCommGroup M] [Module ℂ M]
  (W : VertexOperatorAlgebra M) {l : ℂ} (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)
  (hl : l + 2 ≠ 0) (hd : k + l + 2 ≠ 0) (hv : W.vacuum ≠ 0) (h : l ≠ 0)

local notation "U" => universal k hk
local notation "A" => TranslatedAffineSl2Action.toAffineSl2Action (universalAction k hk)
local notation "D" => TranslatedAffineSl2Action.toAffineSl2Action (diagonal U W A B)
local notation "S" => TensorVA.tensorSVA (universalSVA k hk) W.toPreVertexAlgebra.toSuper
  (voaParityCompatible U) (voaParityCompatible W) (voaTensorGradingHyp U W)
local notation "F" => cosetWord k hk W B hl hd

theorem cosetWord_grade (w : List ℕ) :
    F w ∈ cosetGradingC D (energyVir w) := by
  induction w with
  | nil =>
    rw [energyVir, Nat.cast_zero]
    exact (S).vacuum_mem
  | cons n w ih =>
    have hw : (F w).val ∈ (S).grading (energyVir w) := ih
    have ht := tensorCosetConformalState_weight A B hk hl hd (voaParityCompatible U)
      (voaParityCompatible W) (voaTensorGradingHyp U W)
    have he := (S).grading_mode _ ht _ hw (-(n : ℤ)-1)
    rw [show (2 : ℂ) + energyVir w - ((-(n : ℤ)-1 : ℤ) : ℂ) - 1 = energyVir (n::w) by
      rw [energyVir]; push_cast; ring] at he
    exact he

/-- One vector for each partition into parts at least two. -/
def gradedCosetWord (n : ℕ) (w : SortedOfEnergy n) : cosetGradingC D n :=
  ⟨F w.val, by simpa only [w.property.2] using cosetWord_grade k hk W B hl hd w.val⟩

include hv h in
theorem gradedCosetWord_independent (n : ℕ) :
    LinearIndependent ℂ (gradedCosetWord k hk W B hl hd n) := by
  apply LinearIndependent.of_comp (cosetGradingC D n).subtype
  exact (cosetWord_independent k hk W B hl hd hv h).comp
    (fun w : SortedOfEnergy n => ⟨w.val, w.property.1⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun z : {w : List ℕ // SortedWord w} => z.val) e))

include hl hd hv h in
/-- A lower bound by the universal Virasoro character in every weight. -/
theorem virasoro_finrank_le_coset (c : ℂ) (n : ℕ) :
    finrank ℂ (gradingVir c n) ≤ finrank ℂ (cosetGradingC D n) := by
  rw [finrank_gradingVir]
  exact (gradedCosetWord_independent k hk W B hl hd hv h n).fintype_card_le_finrank

theorem cosetGradingC_le_coinvariants (hr : Nonresonant (k + l)) (n : ℕ) :
    finrank ℂ (cosetGradingC D n) ≤
      finrank ℂ ((W.grading n).map (horizontalRelations B).mkQ) := by
  rw [(Submodule.equivSubtypeMap (cosetSubspace D) (cosetGradingC D n)).finrank_eq,
    cosetGradingC, Submodule.map_comap_subtype, ← W.toPreVertexAlgebra.gradingC_intCast,
    Int.cast_natCast]
  exact coset_finrank_le_coinvariants U W A B hr (universal_generated k hk) n

/-- The only counting hypothesis concerns the ordinary horizontal action on W. -/
def PartitionBound : Prop :=
  ∀ n : ℕ, finrank ℂ ((W.grading n).map (horizontalRelations B).mkQ) ≤
    Fintype.card (SortedOfEnergy n)

/-- It suffices to compare the two lowest nonnegative even charges. -/
theorem partitionBound_of_charges (hg : VacuumMoments.Cyclic W B.current)
    (hc : ∀ n : ℕ, finrank ℂ (chargeSpace W B n 0) ≤
      Fintype.card (SortedOfEnergy n) + finrank ℂ (chargeSpace W B n 2)) :
    PartitionBound W B := by
  intro n
  exact Nat.le_of_add_le_add_right ((coinvariants_add_two_le_zero W B hg n).trans (hc n))

variable (hr : Nonresonant (k + l)) (hb : PartitionBound W B)

include hv h hr hb in
theorem gradedCosetWord_span (n : ℕ) :
    Submodule.span ℂ (Set.range (gradedCosetWord k hk W B hl hd n)) = ⊤ := by
  have hi := gradedCosetWord_independent k hk W B hl hd hv h n
  exact hi.span_eq_top_of_card_eq_finrank' (le_antisymm hi.fintype_card_le_finrank
    ((cosetGradingC_le_coinvariants k hk W B hr n).trans (hb n)))

include hv h hr hb in
theorem cosetWord_span :
    Submodule.span ℂ (Set.range (fun w : {w : List ℕ // SortedWord w} => F w.val)) = ⊤ := by
  classical
  have hg : DirectSum.IsInternal (fun n : ℕ => cosetGradingC D n) := by
    apply isInternal_comp_of_bot (fun _ _ e => Nat.cast_injective e)
      (cosetGradingC_isInternal D)
    intro d hd'
    have hzero := natSupported_tensorSVA _ _ (voaParityCompatible U)
      (voaParityCompatible W) (voaTensorGradingHyp U W) (voaNatSupported U) (voaNatSupported W)
      d hd'
    change ((S).grading d).comap (cosetSubspace D).subtype = ⊥
    rw [hzero, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _)
  apply eq_top_iff.mpr
  rw [← hg.submodule_iSup_eq_top]
  apply iSup_le
  intro n x hx
  change (cosetGradingC D n).subtype ⟨x,hx⟩ ∈ _
  apply (show (⊤ : Submodule ℂ (cosetGradingC D n)) ≤
    (Submodule.span ℂ (Set.range (fun w : {w : List ℕ // SortedWord w} => F w.val))).comap
      (cosetGradingC D n).subtype from ?_) (Submodule.mem_top (x := ⟨x,hx⟩))
  rw [← gradedCosetWord_span k hk W B hl hd hv h hr hb n]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact Submodule.subset_span ⟨⟨w.val,w.property.1⟩, rfl⟩


variable (c : ℂ)

/-- The linear map fixed by matching the two families of ordered words.
No Virasoro relations are required for this definition. -/
def descendantMap : VirUniv c →ₗ[ℂ] cosetSubspace D :=
  (sortedBasisVir c).constr ℂ (fun w => F w.val)

local notation "φ" => descendantMap k hk W B hl hd c

theorem descendantMap_apply (w : {w : List ℕ // SortedWord w}) :
    φ (negWordVir c w.val) = F w.val := by
  rw [← sortedBasisVir_apply c w, descendantMap, Module.Basis.constr_basis]

include hv h in
theorem descendantMap_injective : Function.Injective φ := by
  apply LinearMap.injective_of_linearIndependent (f := φ) (sortedBasisVir c).span_eq
  convert cosetWord_independent k hk W B hl hd hv h using 1
  funext w
  rw [Function.comp_apply, sortedBasisVir_apply, descendantMap_apply]

include hv h hr hb in
theorem descendantMap_surjective : Function.Surjective φ := by
  apply LinearMap.range_eq_top.mp
  apply eq_top_iff.mpr
  rw [← cosetWord_span k hk W B hl hd hv h hr hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  exact ⟨_, descendantMap_apply k hk W B hl hd c w⟩

local notation "T" => TranslatedAffineSl2Action.translation (diagonal U W A B)
local notation "ω" => tensorCosetConformalState A B hk hl hd (voaParityCompatible U)
  (voaParityCompatible W) (voaTensorGradingHyp U W)

/-- Matching only the vacuum and the negative products of the stress tensor
already identifies any proposed Virasoro homomorphism with the explicit map. -/
theorem eq_descendantMap (f : VirUniv c →ₗ[ℂ] cosetSubspace D)
    (fv : f (virasoroVOA c).vacuum = cosetVacuum D)
    (fm : ∀ (n : ℕ) x,
      f ((virasoroVOA c).smul (virasoroVOA c).conformalVector (-(n : ℤ) - 1) x) =
        cosetMode D T ω (-(n : ℤ) - 1) (f x)) :
    f = φ := by
  have e (w : List ℕ) : f (negWordVir c w) = F w := by
    induction w with
    | nil => exact fv
    | cons n w ih =>
      rw [cosetWord, ← ih, ← fm, negWordVir_cons]
      change f _ = f (mode (virYA c (omegaVir c)) _ _)
      rw [virYA_omega, mode_YomegaVir, show -(n : ℤ)-1-1 = -(n : ℤ)-2 by ring]
  apply (sortedBasisVir c).ext
  intro w
  rw [sortedBasisVir_apply, descendantMap_apply, e]

theorem descendantMap_vacuum : φ (virasoroVOA c).vacuum = cosetVacuum D :=
  descendantMap_apply k hk W B hl hd c ⟨[], sortedWord_nil⟩

theorem descendantMap_conformal : φ (virasoroVOA c).conformalVector = ω := by
  have e := descendantMap_apply k hk W B hl hd c ⟨[0], sortedWord_singleton 0⟩
  refine e.trans ?_
  exact Subtype.ext ((S).smul_neg_one_vacuum (ω).val)

end
end VOA.Sl2Sugawara
