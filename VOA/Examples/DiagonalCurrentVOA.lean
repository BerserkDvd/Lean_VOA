/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.GradedVARestriction
import VOA.Examples.DiagonalVirasoro
import VOA.Examples.CurrentWordGrading
import VOA.Examples.Sl2DiagonalVOA

/-!
# The ordinary tensor product and diagonal current commutant as VOAs

The ambient tensor grading is supported on natural numbers. Restricting
its state-field map to the current kernel and replacing the conformal
vector by the Sugawara difference gives an ordinary VOA.
-/

namespace VOA

open Sl2CosetConcrete Sl2SemiInfinite
open scoped TensorProduct
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)

open AffineGeneral.VacuumCurrents

local notation "U" => ambient V W

namespace VertexOperatorAlgebra

private def tensorPre : PreVertexAlgebra (M ⊗[ℂ] N) where
  grading n := (U).grading n
  isInternal := by
    classical
    apply isInternal_comp_of_bot (fun _ _ h => Int.cast_injective h) (U).isInternal
    intro z hz
    exact Sl2DiagonalQuotient.tensorNat V W z (fun ⟨n,hn⟩ => hz ⟨n, by exact_mod_cast hn⟩)
  finrank n := (U).finrank n
  Y := (U).Y
  vacuum := (U).vacuum
  vacuum_mem := by rw [Int.cast_zero]; exact (U).vacuum_mem
  grading_mode := by
    intro p q x hx y hy n
    push_cast
    exact (U).grading_mode _ hx _ hy n
  vacuum_Y := (U).vacuum_Y
  creation := (U).creation
  locality := by
    intro x y
    have h := (U).locality x (ambient_even V W x) y (ambient_even V W y)
    rw [koszul_zero_left] at h
    exact (localε_one_iff _ _).mp h
  regularity := (U).regularity

private theorem tensor_weight (X : VertexOperatorAlgebra M) :
    X.conformalVector ∈ X.toPreVertexAlgebra.toSuper.grading ((2 : ℤ) : ℂ) := by
  change X.conformalVector ∈ X.toPreVertexAlgebra.gradingC _
  rw [PreVertexAlgebra.gradingC_intCast]
  exact X.conformal_mem

/-- Ordinary tensor product with the sum conformal vector. -/
def tensor : VertexOperatorAlgebra (M ⊗[ℂ] N) where
  toPreVertexAlgebra := tensorPre V W
  conformalVector := tensorConformal V W
  conformal_mem := by
    change tensorConformal V W ∈ (U).grading ((2 : ℤ) : ℂ)
    apply Submodule.add_mem
    · simpa only [add_zero] using! tmul_mem_tenGrading_add _ _
        (tensor_weight V) W.toPreVertexAlgebra.toSuper.vacuum_mem
    · simpa only [zero_add] using! tmul_mem_tenGrading_add _ _
        V.toPreVertexAlgebra.toSuper.vacuum_mem (tensor_weight W)
  centralCharge := V.centralCharge + W.centralCharge
  virasoro := tensorConformal_virasoro V W
  L0_grading := fun {_} x hx => tensorConformal_L0 V W _ x hx
  translation := by
    intro x
    change (U).Y (mode ((U).Y (tensorConformal V W)) 0 x) = _
    have h : mode ((U).Y (tensorConformal V W)) 0 = (ambient_translation V W).T :=
      tensorConformal_zero_mode V W
    rw [h]
    exact translation_state (ambient_translation V W) _
  vacuum_grade := by
    change (U).grading ((0 : ℤ) : ℂ) = _
    rw [Int.cast_zero]
    exact Sl2DiagonalQuotient.tensorGradeZero V W
  positivity := by
    intro n hn
    apply Sl2DiagonalQuotient.tensorNat V W
    rintro ⟨m, hm⟩
    have : (m : ℤ) = n := by exact_mod_cast hm
    omega

@[simp] theorem tensor_smul (x : M ⊗[ℂ] N) (n : ℤ) (y : M ⊗[ℂ] N) :
    (V.tensor W).smul x n y = mode ((U).Y x) n y := rfl

end VertexOperatorAlgebra

namespace AffineGeneral.VacuumCurrents

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {k l : ℂ} (D : LieData κ ι) (A : VacuumCurrents κ k V.vacuum)
  (B : VacuumCurrents κ l W.vacuum)
  (ra : Realized V.toPreVertexAlgebra.toSuper A)
  (rb : Realized W.toPreVertexAlgebra.toSuper B)

local notation "J" => A.tensor B
local notation "Ω" => cosetOmega D V W A B

include ra rb in
theorem tensor_agreement {x : M ⊗[ℂ] N} (hx : x ∈ (J).invariants)
    (n : ℤ) (hn : 0 ≤ n) :
    (V.tensor W).smul Ω n x = (V.tensor W).smul (V.tensor W).conformalVector n x := by
  have h := coset_mode D V W A B ra rb hx (n-1) (by omega)
  rw [sub_add_cancel] at h
  rw [VertexOperatorAlgebra.tensor_smul, h]
  change _ = mode (TensorVA.tenY _ _ (tensorConformal V W)) n x
  rw [tensorConformal_mode, ambientL, VertexOperatorAlgebra.L_def, VertexOperatorAlgebra.L_def,
    sub_add_cancel]

def diagonalRestriction (ht : Ω ∈ (J).invariants)
    (ra : Realized V.toPreVertexAlgebra.toSuper A)
    (rb : Realized W.toPreVertexAlgebra.toSuper B) : GradedVARestriction (V.tensor W) where
  carrier := (J).invariants
  vacuum_mem := fun n hn a => (J).vacuum n hn a
  smul_mem := fun _ hx _ _ hy => mode_mem U J (ambient_translation V W)
    (tensor_realized V W A B ra rb) (ambient_even V W) hx hy _
  graded := by
    intro n x hx
    apply piHom_mem_of_L0_stable (W := V.tensor W) _ n hx
    intro y hy
    change (V.tensor W).smul (V.tensor W).conformalVector 1 y ∈ _
    rw [← tensor_agreement V W D A B ra rb hy 1 (by decide)]
    exact mode_mem U J (ambient_translation V W) (tensor_realized V W A B ra rb)
      (ambient_even V W) ht hy 1

/-- The diagonal coset on the actual submodule of affine invariants. -/
def diagonalVOA (ra : Realized V.toPreVertexAlgebra.toSuper A)
    (rb : Realized W.toPreVertexAlgebra.toSuper B)
    (ht : Ω ∈ (J).invariants) {c : ℂ} (hv : VirasoroModes U Ω c) :
    VertexOperatorAlgebra (J).invariants :=
  (diagonalRestriction V W D A B ht ra rb).toVOA Ω c ht hv
    (fun _ hx => tensor_agreement V W D A B ra rb hx 0 le_rfl)
    (fun _ hx => tensor_agreement V W D A B ra rb hx 1 (by decide))

end AffineGeneral.VacuumCurrents
end
end VOA
