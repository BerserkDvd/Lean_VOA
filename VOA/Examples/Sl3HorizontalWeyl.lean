/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3WeylExtraction
import VOA.Examples.HorizontalProjection

/-!
# The Weyl formula on an actual homogeneous space of affine currents

The zero modes preserve the grade. Restricting to that finite-dimensional
module gives a formula for its horizontal invariants in terms of six
simultaneous Cartan eigenspaces, without a choice of basis or splitting.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open AffineSl3 LieModule
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ}
  (V : VertexOperatorAlgebra M) (A : VacuumCurrents form k V.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (d : ℕ)

local notation "S" => V.toPreVertexAlgebra.toSuper.grading d

/-- Simple-root coordinates on the grade d subspace. -/
def cartanWeight (a b : ℕ) : Submodule ℂ (S) where
  carrier := {v | A.op 0 h1 v.val = (2 * (a : ℂ) - b) • v.val ∧
    A.op 0 h2 v.val = (2 * (b : ℂ) - a) • v.val}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨h, k⟩ ⟨p, q⟩
    simp [h, k, p, q, smul_add]
  smul_mem' := by
    rintro c v ⟨h, k⟩
    simp [h, k, smul_comm c]

include hr hw in
theorem horizontal_weyl :
    (Module.finrank ℂ (horizontal V A d) : ℤ) =
      (Module.finrank ℂ (cartanWeight V A d 0 0) : ℤ) -
      Module.finrank ℂ (cartanWeight V A d 1 0) - Module.finrank ℂ (cartanWeight V A d 0 1) +
      Module.finrank ℂ (cartanWeight V A d 2 1) + Module.finrank ℂ (cartanWeight V A d 1 2) -
      Module.finrank ℂ (cartanWeight V A d 2 2) := by
  let : FiniteDimensional ℂ (S) := V.toPreVertexAlgebra.toSuper.finrank d
  have stable (x : Sl3) (v : S) : A.op 0 x v.val ∈ S := by
    have h := current_shift V A hr hw 0 x d v.val v.property
    rwa [Int.cast_zero, sub_zero] at h
  let : Bracket Sl3 (S) := ⟨fun x v => ⟨_, stable x v⟩⟩
  let : LieRingModule Sl3 (S) :=
    { add_lie := by
        intro x y v
        apply Subtype.ext
        change A.op 0 (x + y) v.val = A.op 0 x v.val + A.op 0 y v.val
        rw [map_add, LinearMap.add_apply]
      lie_add := by
        intro x v w
        exact Subtype.ext (map_add (A.op 0 x) v.val w.val)
      leibniz_lie := by
        intro x y v
        apply Subtype.ext
        change A.op 0 x (A.op 0 y v.val) =
          A.op 0 ⁅x,y⁆ v.val + A.op 0 y (A.op 0 x v.val)
        rw [A.comm 0 0]
        simp [add_comm] }
  let : LieModule ℂ Sl3 (S) :=
    { smul_lie := by
        intro c x v
        apply Subtype.ext
        change A.op 0 (c • x) v.val = c • A.op 0 x v.val
        rw [map_smul, LinearMap.smul_apply]
      lie_smul := by
        intro c x v
        exact Subtype.ext (map_smul (A.op 0 x) c v.val) }
  let I := maxTrivSubmodule ℂ Sl3 (S)
  let f : I →ₗ[ℂ] M := (S).subtype.comp I.toSubmodule.subtype
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext e)
  have he : horizontal V A d = LinearMap.range f := by
    ext v
    constructor
    · rintro ⟨hv, hx⟩
      have h : (⟨v, hv⟩ : S) ∈ I := by
        rw [show I = maxTrivSubmodule ℂ Sl3 (S) from rfl, mem_maxTrivSubmodule]
        exact fun a => Subtype.ext ((Submodule.mem_iInf _).mp hx a)
      exact ⟨⟨_, h⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨v.val.property, (Submodule.mem_iInf _).mpr fun a => ?_⟩
      exact congrArg Subtype.val ((mem_maxTrivSubmodule ℂ Sl3 (S) _).mp v.property a)
  rw [he, LinearMap.finrank_range_of_inj hi]
  have e (a b : ℕ) : Weyl.wt (S) a b = cartanWeight V A d a b := by
    ext v
    exact and_congr Subtype.ext_iff Subtype.ext_iff
  have dim (a b : ℕ) : Module.finrank ℂ (Weyl.wt (S) a b) =
      Module.finrank ℂ (cartanWeight V A d a b) :=
    congrArg (fun T : Submodule ℂ (S) => Module.finrank ℂ T) (e a b)
  rw [← dim, ← dim, ← dim, ← dim, ← dim, ← dim]
  exact Weyl.multiplicity (S)

end
end VOA.AffineGeneral.VacuumCurrents
