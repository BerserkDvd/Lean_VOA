/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.FieldImage
import VOA.Core.TensorVacuumProjection
import VOA.Examples.Sl2DiagonalQuotient

/-!
# Simplicity of diagonal sl₂ cosets

Let x be a nonzero coset state. The span of all coefficient images of
Y(x) in the ambient tensor product contains the vacuum, by locality,
first-factor vacuum projection and simplicity of the second factor.
Splitting off the image of the diagonal Sugawara energy lets us take
the arguments of those coefficients in the commutant itself.
-/

namespace VOA.Sl2CosetSimplicity

open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete Sl2Sugawara DiagonalProjection VacuumMoments
open scoped TensorProduct

noncomputable section

section Splitting

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {V : SuperVertexAlgebra M} {k : ℂ} (A : AffineSl2Action V k)
  (T : TranslationCovariant V)

include T in
theorem split_energy (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading) (x : M) :
    ∃ u ∈ cosetSubspace A, ∃ v, x = u + energy A v := by
  obtain ⟨S, _, hx, hS⟩ := finite_piece A x
  let Q := (LinearMap.range (energy A)).mkQ
  have hq (y : M) : Q (energy A y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩
  have hh (z : M) (_ : z ∈ S) (hz : energy A (energy A z) = 0) : energy A z = 0 := by
    rw [energy_zero_iff A T hk hV] at hz ⊢
    exact (energy_mem_iff A T hk hV).mp hz
  obtain ⟨u, _, hu, he⟩ := ZeroEigenspace.lift (energy A) Q S hS (fun y _ => hq y)
    hh hx (hq x)
  have hm : x - u ∈ LinearMap.range (energy A) :=
    (Submodule.Quotient.mk_eq_zero _).mp (show Q (x - u) = 0 by rw [map_sub, he, sub_self])
  obtain ⟨v,hv⟩ := hm
  exact ⟨u, (energy_zero_iff A T hk hV _).mp hu, v, by rw [hv, add_sub_cancel]⟩

include T in
/-- The vacuum can be obtained using only arguments in the commutant. -/
theorem restrict_vacuum (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)
    (x : cosetSubspace A) (hx : V.vacuum ∈ FieldImage.span (V.Y x))
    (I : Submodule ℂ (cosetSubspace A))
    (hi : ∀ n y, cosetMode A T x n y ∈ I) : cosetVacuum A ∈ I := by
  have hle : FieldImage.span (V.Y x) ≤
      I.map (cosetSubspace A).subtype ⊔ LinearMap.range (energy A) := by
    apply iSup_le
    rintro m _ ⟨a,rfl⟩
    obtain ⟨u, hu, v, rfl⟩ := split_energy A T hk hV a
    have eq : V.Y x m = mode (V.Y x) (-m-1) := by
      rw [mode_apply, show -(-m-1)-1 = m by omega]
    rw [map_add, eq]
    apply Submodule.add_mem_sup
    · exact ⟨_, hi (-m-1) ⟨u,hu⟩, rfl⟩
    · exact ⟨_, congrArg (fun f : Module.End ℂ M => f v)
        (sugawara_mode_coset_mode_commute A T x.property 1 (-m-1))⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v,rfl⟩, he⟩ := Submodule.mem_sup.mp (hle hx)
  have hv : energy A v ∈ cosetSubspace A := by
    rw [eq_sub_of_add_eq' he]
    exact (cosetSubspace A).sub_mem (vacuum_mem_cosetSubspace A) u.property
  have hz := (energy_zero_iff A T hk hV v).mpr ((energy_mem_iff A T hk hV).mp hv)
  rw [hz, add_zero] at he
  exact (show u = cosetVacuum A from Subtype.ext he) ▸ hu

include T in
theorem vacuum_mode (y : cosetSubspace A) : cosetMode A T (cosetVacuum A) (-1) y = y := by
  apply Subtype.ext
  change V.Y V.vacuum 0 y.val = y.val
  rw [DSMor.Y_vacuum_applySVA, ite_eq_left rfl]

end Splitting

section Tensor

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)

local notation "U" => V.toPreVertexAlgebra.toSuper
local notation "R" => W.toPreVertexAlgebra.toSuper
local notation "D" => TensorVA.tensorSVA U R (voaParityCompatible V)
  (voaParityCompatible W) (voaTensorGradingHyp V W)

private theorem even (x : M ⊗[ℂ] N) : x ∈ (D).parity 0 := by
  induction x with
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul a b =>
    exact TensorVA.tmul_mem_tenParity U R (DSMor.mem_parity_zero_toSuper _ _)
      (DSMor.mem_parity_zero_toSuper _ _)

/-- A field with nonzero first vacuum projection reaches the tensor vacuum. -/
theorem tensor_vacuum (hv : V.vacuum ≠ 0) (hs : W.IsSimple) {x : M ⊗[ℂ] N}
    (hx : project (bra V hv) x ≠ 0) :
    (D).vacuum ∈ FieldImage.span ((D).Y x) := by
  let S := FieldImage.span ((D).Y x)
  have stable (a : M ⊗[ℂ] N) (m : ℤ) (y : M ⊗[ℂ] N) (hy : y ∈ S) :
      (D).Y a m y ∈ S :=
    FieldImage.stable ((D).locality a (even V W a) x (even V W x))
      (TensorVA.isField_superY D x) m hy
  have left (y : M ⊗[ℂ] N) (hy : y ∈ S) : (V.L 0).rTensor N y ∈ S := by
    have he : (V.L 0).rTensor N = (D).Y (V.conformalVector ⊗ₜ[ℂ] W.vacuum) (-2) := by
      apply TensorProduct.ext'
      intro a b
      rw [LinearMap.rTensor_tmul]
      exact (tenY_left_unit U R V.conformalVector a b (-2)).symm
    rw [he]
    exact stable _ _ _ hy
  let I := S.comap (TensorProduct.mk ℂ M N V.vacuum)
  have hi : W.IsIdeal I := by
    intro a b n hb
    change (U).vacuum ⊗ₜ[ℂ] ((R).Y a (-n-1) b) ∈ S
    rw [← tenY_right_unit U R a b (-n-1)]
    exact stable _ _ _ hb
  have hxs : x ∈ S := by
    have e := FieldImage.mem ((D).Y x) 0 (D).vacuum
    rwa [show (D).Y x 0 (D).vacuum = x from ((D).creation x).1] at e
  have hm : project (bra V hv) x ∈ I := vacuum_tmul_project_mem V hv S left hxs
  have ht := (hs.2 I hi).resolve_left (fun h => hx (by rwa [h, Submodule.mem_bot] at hm))
  exact (show W.vacuum ∈ I by rw [ht]; trivial)

end Tensor

section Diagonal

open AffineSl2GeneralRigidity Sl2DiagonalQuotient

variable {N : Type*} [AddCommGroup N] [Module ℂ N] (k : ℂ) (hk : k + 2 ≠ 0)
  (W : VertexOperatorAlgebra N) {l : ℂ} (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)

local notation "A" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction k hk)
local notation "D" => diagonal (simple k hk) W A B
local notation "C" => TranslatedAffineSl2Action.toAffineSl2Action D
local notation "T" => TranslatedAffineSl2Action.translation D

/-- A nonzero coset state generates the vacuum by taking its products
with coset states. No character computation enters the statement. -/
theorem generates_vacuum (hs : W.IsSimple) (hd : Nonresonant (k + l))
    {x : cosetSubspace C} (hx : x ≠ 0) (I : Submodule ℂ (cosetSubspace C))
    (hi : ∀ n y, cosetMode C T x n y ∈ I) : cosetVacuum C ∈ I := by
  apply restrict_vacuum C T hd
    (natSupported_tensorSVA _ _ _ _ _ (simpleNatSupported k hk) (voaNatSupported W)) x _ I hi
  apply tensor_vacuum (simple k hk) W (simple_vacuum_ne_zero k hk) hs
  intro h
  apply hx
  apply Sl2DiagonalProjection.projection_injective k hk B (voaParityCompatible W)
    (voaTensorGradingHyp (simple k hk) W)
  exact Subtype.ext (h.trans (map_zero (project (bra (simple k hk)
    (simple_vacuum_ne_zero k hk)))).symm)

/-- Simplicity for the actual restricted products. Even closure under
products with the ideal element in the first slot alone suffices. -/
theorem ideal_dichotomy (hs : W.IsSimple) (hd : Nonresonant (k + l))
    (I : Submodule ℂ (cosetSubspace C))
    (hi : ∀ x ∈ I, ∀ n y, cosetMode C T x n y ∈ I) : I = ⊥ ∨ I = ⊤ := by
  by_cases h : I = ⊥
  · exact Or.inl h
  obtain ⟨x, hxi, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hv := generates_vacuum k hk W B hs hd hx I (hi x hxi)
  right
  apply top_unique
  intro y _
  have hy := hi _ hv (-1) y
  rwa [vacuum_mode] at hy

end Diagonal
end
end VOA.Sl2CosetSimplicity
