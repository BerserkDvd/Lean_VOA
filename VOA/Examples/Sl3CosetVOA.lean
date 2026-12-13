/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DiagonalCurrentVOA
import VOA.Examples.SpinThreeRestriction
import VOA.Examples.Sl3WThree

/-!
# The coset-defined W₃ algebra

The ordinary VOA structure is defined for the universal first factor
at all pairs of noncritical levels. Outside the indicated exceptional
sets its normalized cubic satisfies the W₃ relations and its graded
spaces have bases of the corresponding ordered creation words.
For two simple factors the relations hold whenever the two levels
are noncritical and the charge is neither zero nor −22/5.
-/

namespace VOA
open SpinThree AffineGeneral AffineGeneral.VacuumCurrents
open scoped TensorProduct
noncomputable section

namespace AffineGeneral.VacuumCurrents

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l c : ℂ} (D : LieData κ ι) (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (A : VacuumCurrents κ k V.vacuum) (B : VacuumCurrents κ l W.vacuum)
  (ra : Realized V.toPreVertexAlgebra.toSuper A)
  (rb : Realized W.toPreVertexAlgebra.toSuper B)
  (ht : cosetOmega D V W A B ∈ (A.tensor B).invariants)
  (hv : VirasoroModes (ambient V W) (cosetOmega D V W A B) c)

local notation "J" => A.tensor B
local notation "R" => diagonalVOA V W D A B ra rb ht hv

theorem diagonal_inclusion :
    Inclusion R (ambient_translation V W) (J).invariants.subtype where
  inj := Submodule.subtype_injective _
  vac := rfl
  modes _ _ _ := rfl
  trans x := diagonal_trans D V W A B ra rb x.property

/-- Identification of the internal integer grading with the ambient
intersection used in projection estimates. -/
def diagonal_grade_equiv (n : ℕ) :
    (R).grading n ≃ₗ[ℂ] piece (ambient V W) J n where
  toFun x := ⟨x.val.val, by
    have h : x.val.val ∈ (ambient V W).grading (↑(n : ℤ)) := x.property
    rw [Int.cast_natCast] at h
    exact ⟨h, x.val.property⟩⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, by
    change x.val ∈ (ambient V W).grading (↑(n : ℤ))
    rw [Int.cast_natCast]
    exact x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem internal_relations (w : M ⊗[ℂ] N) (hw : w ∈ (J).invariants)
    (hp : Pair (ambient_translation V W) (cosetOmega D V W A B) w c)
    (hq : Products (ambient_translation V W) (cosetOmega D V W A B) w c) :
    Relations R ⟨w, hw⟩ :=
  (diagonal_inclusion D V W A B ra rb ht hv).restrict ⟨w, hw⟩ hp.primary hq

end AffineGeneral.VacuumCurrents

namespace Sl3CubicCoset

variable (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)

local notation "V" => affineVOA sl3Data k hk
local notation "A" => universal sl3Data k
local notation "J" => VacuumCurrents.tensor A levelOneAction
local notation "P" => universal_pair_noncritical k hk hd
local notation "X" => universal_realized sl3Data k hk
local notation "Y" => simple_realized sl3Data 1 level_one
local notation "C" => tensorCubic sl3Data (traceCubic (Fin 3)) A levelOneAction

/-- The diagonal current coset with universal first factor. -/
def wThree : VertexOperatorAlgebra (J).invariants :=
  diagonalVOA V levelOneVOA sl3Data A levelOneAction X Y (P).stress_mem (P).virasoro

@[simp] theorem wThree_charge : (wThree k hk hd).centralCharge = charge k := rfl

/-- The scaled trace cubic as a state of the coset. -/
def spinThree (r : ℂ) : (J).invariants :=
  ⟨r • C, Submodule.smul_mem _ r (P).cubic_mem⟩

theorem relations (he : k ∉ singularCharges) (h4 : k ∉ exceptional 4)
    {r : ℂ} (hr : r ^ 2 = scaleSquare k) :
    Relations (wThree k hk hd) (spinThree k hk hd r) := by
  obtain ⟨hp, hq⟩ := universal_products k hk hd he h4 hr
  exact internal_relations sl3Data V levelOneVOA A levelOneAction X Y (P).stress_mem
    (P).virasoro _ (spinThree k hk hd r).property hp hq


/-- Every indexed word is evaluated by the internal state-field map. -/
def OrderedBasis {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (w : M) (n : ℕ) : Prop :=
  ∃ b : Module.Basis (Partitions n) ℂ (Z.grading n), ∀ i,
    (b i).val = CreationWord.state Z.toPreVertexAlgebra.toSuper
      (fun j : Fin 2 => if j = 0 then Z.conformalVector else w) (ordered i.val)

private theorem scale_fields (r : ℂ) (hr : r ≠ 0) (i : Fin 2) :
    (J).invariants.subtype (if i = 0 then (wThree k hk hd).conformalVector
        else spinThree k hk hd r) =
      ((if i = 0 then 1 else Units.mk0 r hr : ℂˣ) : ℂ) •
        CubicWords.fields sl3Data k (traceCubic (Fin 3)) hk levelOneVOA levelOneAction i := by
  unfold CubicWords.fields
  by_cases hi : i = 0
  · simp only [ite_eq_left hi, Units.val_one, one_smul]
    rfl
  · simp only [ite_eq_right hi, Units.val_mk0, spinThree, Submodule.subtype_apply]

/-- Basis after any nonzero rescaling, in a single nonresonant grade. -/
theorem ordered_basis {r : ℂ} (hr : r ≠ 0) (n : ℕ) (hn : k ∉ exceptional n) :
    OrderedBasis (wThree k hk hd) (spinThree k hk hd r) n := by
  let e := diagonal_grade_equiv sl3Data V levelOneVOA A levelOneAction X Y
    (P).stress_mem (P).virasoro n
  have E := diagonal_inclusion sl3Data V levelOneVOA A levelOneAction X Y
    (P).stress_mem (P).virasoro
  let b := Module.Basis.mk (graded_independent k hk hd n) (complete k hk hd n hn).1.ge
  let s (i : Fin 2) : ℂˣ := if i = 0 then 1 else Units.mk0 r hr
  unfold OrderedBasis
  refine E.word_basis n e (fun x => rfl)
    (fun j : Fin 2 => if j = 0 then (wThree k hk hd).conformalVector else spinThree k hk hd r)
    (CubicWords.fields sl3Data k (traceCubic (Fin 3)) hk levelOneVOA levelOneAction)
    s ?_ (fun i : Partitions n => ordered i.val) b ?_
  · exact scale_fields k hk hd r hr
  · intro i
    exact congrArg Subtype.val (congrFun (Module.Basis.coe_mk (graded_independent k hk hd n)
      (complete k hk hd n hn).1.ge) i)

def presentationExceptions : Set ℂ := singularCharges ∪ ⋃ n, exceptional n

theorem presentationExceptions_countable : presentationExceptions.Countable :=
  singularCharges_finite.countable.union exceptional_countable

/-- The normalized W₃ presentation of the universal diagonal current
coset. Both choices of sign give a basis in every grade. -/
theorem presentation (he : k ∉ presentationExceptions) {r : ℂ} (hr : r ^ 2 = scaleSquare k) :
    Relations (wThree k hk hd) (spinThree k hk hd r) ∧
    ∀ n : ℕ, OrderedBasis (wThree k hk hd) (spinThree k hk hd r) n := by
  have hs : k ∉ singularCharges := fun h => he (Or.inl h)
  have hn (n : ℕ) : k ∉ exceptional n :=
    fun h => he (Or.inr (Set.mem_iUnion.mpr ⟨n, h⟩))
  have hr' : r ≠ 0 := by
    intro hz
    have e := scale_central k hk hd hs hr
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at e
    exact (div_ne_zero (regular_charge k hk hd hs).1 (by norm_num : (3 : ℂ) ≠ 0)) e.symm
  exact ⟨relations k hk hd hs (hn 4) hr, fun n => ordered_basis k hk hd hr' n (hn n)⟩

/-- Existence without any choice of normalization as input. -/
theorem exists_presentation (he : k ∉ presentationExceptions) :
    ∃ w, Relations (wThree k hk hd) w ∧ ∀ n : ℕ, OrderedBasis (wThree k hk hd) w n :=
  (scale_exists k).elim fun r hr => ⟨spinThree k hk hd r, presentation k hk hd he hr⟩

section Simple

local notation "Vs" => simpleVOA sl3Data k hk
local notation "As" => simple sl3Data k hk
local notation "Js" => VacuumCurrents.tensor As levelOneAction
local notation "Xs" => simple_realized sl3Data k hk
local notation "Cs" => tensorCubic sl3Data (traceCubic (Fin 3)) As levelOneAction
local notation "Ωs" => cosetOmega sl3Data Vs levelOneVOA As levelOneAction

include hd in
private theorem simple_stress :
    Ωs ∈ (Js).invariants ∧ VirasoroModes (ambient Vs levelOneVOA) Ωs (charge k) := by
  have hh : sl3Data.h ≠ 0 := by change (3 : ℂ) ≠ 0; norm_num
  have hkl : k + 1 + sl3Data.h ≠ 0 := by
    change k + 1 + 3 ≠ 0
    rwa [show k + 1 + 3 = k + 4 by ring]
  have hx := simple_sugawara sl3Data k hk
  have hy := simple_sugawara sl3Data 1 level_one
  refine ⟨cosetOmega_mem sl3Data Vs levelOneVOA As levelOneAction hh hk level_one hkl hx hy, ?_⟩
  rw [← charge_eq k hk hd]
  exact coset_virasoro sl3Data Vs levelOneVOA As levelOneAction hh hk level_one hkl hx hy
    Xs Y (simple_covariant sl3Data k hk) (simple_covariant sl3Data 1 level_one)

/-- The coset with both affine factors simple. No simplicity assertion
about the coset itself is needed for the construction. -/
def simpleCoset : VertexOperatorAlgebra (Js).invariants :=
  diagonalVOA Vs levelOneVOA sl3Data As levelOneAction Xs Y
    (simple_stress k hk hd).1 (simple_stress k hk hd).2

@[simp] theorem simpleCoset_charge : (simpleCoset k hk hd).centralCharge = charge k := rfl

/-- The same normalized trace polynomial in the two simple factors. -/
def simpleSpinThree (r : ℂ) : (Js).invariants :=
  ⟨r • Cs, Submodule.smul_mem _ r (tensorCubic_mem sl3Data (traceCubic (Fin 3))
    (by change (3 : ℂ) ≠ 0; norm_num) As levelOneAction)⟩

theorem simple_relations (he : k ∉ singularCharges) {r : ℂ} (hr : r ^ 2 = scaleSquare k) :
    Relations (simpleCoset k hk hd) (simpleSpinThree k hk r) := by
  exact internal_relations sl3Data Vs levelOneVOA As levelOneAction Xs Y
    (simple_stress k hk hd).1 (simple_stress k hk hd).2 (r • Cs)
    (simpleSpinThree k hk r).property
    (simple_products k hk hd he hr).1 (simple_products k hk hd he hr).2

theorem exists_simple_relations (he : k ∉ singularCharges) :
    ∃ w, Relations (simpleCoset k hk hd) w :=
  (scale_exists k).elim fun r hr => ⟨simpleSpinThree k hk r, simple_relations k hk hd he hr⟩

/-- The two level-one factors give the W₃ relations at charge 4/5. -/
theorem level_one_relations :
    let Z := simpleCoset 1 (by norm_num) (by norm_num)
    Z.centralCharge = 4/5 ∧ ∃ w, Relations Z w :=
  ⟨(simpleCoset_charge 1 (by norm_num) (by norm_num)).trans (by norm_num [charge]),
    exists_simple_relations 1 (by norm_num) (by norm_num) (by norm_num [singularCharges])⟩

end Simple

end Sl3CubicCoset
end
end VOA
