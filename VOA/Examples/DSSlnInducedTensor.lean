/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.TensorHom
import VOA.Examples.DSSlnInducedCohomology
import VOA.Examples.DSSlnTensorInvariants
import VOA.Modules.SquareZero
import Mathlib.RingTheory.Flat.Basic

/-!
# The complex of an induced module of matter with currents of `𝔰𝔩_N`

Let `W` be a vertex operator algebra with currents of `𝔰𝔩_N` and `X` a graded module.  The
square-zero extension `W × X` (`Modules.SquareZero`) has the same currents, so its tensor product
with the ghosts carries the data of the Drinfeld–Sokolov complex (`DSSln.Data.ofModule`).  The part
`X ⊗ ghosts` is the complex of the module.

Let `E` be a space with operators `e_rs`, and let `r φ : W → X`, `φ ∈ E`, be linear maps that
commute with the creation modes of the currents, such that the positive modes of the currents vanish
on the vectors `r φ 𝟙` and the zero modes act on them through the operators `e_rs`.  If the map
`E ⊗ W → X` is injective, this is the complex of an induced module with the bottom `E`
(`DSSln.Data.Induced.ofModule`); if it is bijective, the space of the complex is all of `X ⊗ ghosts`
(`DSSln.Data.Induced.ofModule_space`).

## Main declarations

* `rTensor_mem_tenParity`, `rTensor_ghost`, `lift_rTensorHom`.
* **`DSSln.Data.Induced.ofTensor`** — for any extension of the matter.
* `extension_j_j`, `DSSln.Data.ofModule`, **`DSSln.Data.Induced.ofModule`**.
* `DSSln.Data.Induced.ofModule_bot`, `DSSln.Data.Induced.ofModule_space`,
  `DSSln.Data.Induced.ofModule_scalar`.
-/

namespace VOA.DSSln

open Sl2SemiInfinite
open TensorVA (mode_left_tmul)
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  Tensor products with the ghosts -/

section

variable {A A' B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup A'] [Module ℂ A']
  [AddCommGroup B] [Module ℂ B]

/-- A homomorphism tensored with the identity preserves the parity. -/
theorem rTensor_mem_tenParity (V : SuperVertexAlgebra A) (V' : SuperVertexAlgebra A')
    (G : SuperVertexAlgebra B) {f : A →ₗ[ℂ] A'}
    (hf : ∀ (p : ZMod 2) (u : A), u ∈ V.parity p → f u ∈ V'.parity p) (p : ZMod 2) {a : A ⊗[ℂ] B}
    (ha : a ∈ TensorVA.tenParity V G p) : f.rTensor B a ∈ TensorVA.tenParity V' G p := by
  refine TensorVA.tenParity_induction V G (motive := fun a => f.rTensor B a ∈
    TensorVA.tenParity V' G p) ?_ ?_ ?_ ?_ ha
  · rw [map_zero]; exact Submodule.zero_mem _
  · exact fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy
  · exact fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro p₁ a ha b hb
    rw [LinearMap.rTensor_tmul]
    exact TensorVA.tmul_mem_tenParity V' G (hf _ _ ha) hb

variable (V : SuperVertexAlgebra A) (V' : SuperVertexAlgebra A') (G : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hV' : TensorVA.ParityCompatible V')
  (hG : TensorVA.ParityCompatible G) (hg : TensorVA.TensorGradingHyp V G)
  (hg' : TensorVA.TensorGradingHyp V' G) (HV : TranslationCovariant V)
  (HV' : TranslationCovariant V') {ι : Type*} [DecidableEq ι] (F : ComplexFermion.Family ι G)
  {N : ℕ} (e : Root N ≃ ι) (ℓ : ℂ)
  (j : Fin N → Fin N → A) (j_even : ∀ r s, j r s ∈ V.parity 0)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (V.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • V.vacuum else 0)
  (j' : Fin N → Fin N → A') (j'_even : ∀ r s, j' r s ∈ V'.parity 0)
  (j'_j : ∀ (r s t u : Fin N) (n : ℕ), mode (V'.Y (j' r s)) n (j' t u) =
    if n = 0 then (if s = t then j' r u else 0) - (if u = r then j' t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • V'.vacuum else 0)

/-- The states of the ghosts commute with a map of the matter to even states. -/
theorem rTensor_ghost (heven : V.parity 0 = ⊤) {r : A →ₗ[ℂ] A'} (hr : ∀ u, r u ∈ V'.parity 0)
    (b : B) (m : ℤ) (v : A ⊗[ℂ] B) :
    r.rTensor B (mode ((TensorVA.tensorSVA V G hV hG hg).Y (V.vacuum ⊗ₜ[ℂ] b)) m v) =
      mode ((TensorVA.tensorSVA V' G hV' hG hg').Y (V'.vacuum ⊗ₜ[ℂ] b)) m (r.rTensor B v) := by
  induction v with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y =>
    rw [mode_right_tmul_of_even_left V G hV hG hg b m (heven ▸ Submodule.mem_top),
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      mode_right_tmul_of_even_left V' G hV' hG hg' b m (hr x)]

/-- The map `φ ⊗ (x ⊗ y) ↦ r φ x ⊗ y`. -/
theorem lift_rTensorHom {E : Type*} [AddCommGroup E] [Module ℂ E] (r : E →ₗ[ℂ] A →ₗ[ℂ] A') :
    TensorProduct.lift (LinearMap.rTensorHom B ∘ₗ r) =
      (TensorProduct.lift r).rTensor B ∘ₗ (TensorProduct.assoc ℂ E A B).symm.toLinearMap := by
  refine TensorProduct.ext' fun φ v => ?_
  rw [TensorProduct.lift.tmul]
  change (r φ).rTensor B v = (TensorProduct.lift r).rTensor B
    ((TensorProduct.assoc ℂ E A B).symm (φ ⊗ₜ[ℂ] v))
  induction v with
  | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lift.tmul]

/-- **The complex of an induced module of matter with currents.**  Let `V` be an even vertex
superalgebra with currents `j`, let `f : V → V'` be a homomorphism to a vertex superalgebra, and for
the vectors `φ` of a space `E` let `r φ : V → V'` be linear maps that commute with the creation
modes of the currents, such that the vectors `r φ 𝟙` are killed by the positive modes and are
transformed by the zero modes through operators on `E`.  If the map `E ⊗ V → V'` is injective, the
tensor product of `V'` with the ghosts is the complex of an induced module. -/
def Data.Induced.ofTensor (heven : V.parity 0 = ⊤) (f : A →ₗ[ℂ] A')
    (f_vacuum : f V.vacuum = V'.vacuum) (f_Y : ∀ u s x, f (V.Y u s x) = V'.Y (f u) s (f x))
    (f_parity : ∀ (p : ZMod 2) (u : A), u ∈ V.parity p → f u ∈ V'.parity p)
    (f_j : ∀ a b, f (j a b) = j' a b) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (act : Fin N → Fin N → End ℂ E) (r : E →ₗ[ℂ] A →ₗ[ℂ] A')
    (r_parity : ∀ φ u, r φ u ∈ V'.parity 0)
    (r_j : ∀ φ a b (n : ℕ) v, r φ (mode (V.Y (j a b)) (-(n : ℤ) - 1) v) =
      mode (V'.Y (j' a b)) (-(n : ℤ) - 1) (r φ v))
    (r_bottom : ∀ φ a b (n : ℕ), mode (V'.Y (j' a b)) n (r φ V.vacuum) =
      if n = 0 then r (act a b φ) V.vacuum else 0)
    (r_injective : Function.Injective (TensorProduct.lift r)) :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).Induced
      (Data.ofTensor V' G hV' hG hg' HV' F e ℓ j' j'_even j'_j) E where
  ι := f.rTensor B
  ι_vacuum := by
    change f.rTensor B (V.vacuum ⊗ₜ[ℂ] G.vacuum) = V'.vacuum ⊗ₜ[ℂ] G.vacuum
    rw [LinearMap.rTensor_tmul, f_vacuum]
  ι_mode a n b := TensorVA.rTensor_tenY V V' G f f_Y f_parity a _ b
  ι_parity p a ha := rTensor_mem_tenParity V V' G f_parity p ha
  ι_J a b := by
    rw [Data.ofTensor_J, Data.ofTensor_J, LinearMap.rTensor_tmul, f_j]
  ι_b a b := by
    by_cases h : a < b
    · rw [Data.b_of_lt _ h, Data.b_of_lt _ h, Data.ofTensor_gen, Data.ofTensor_gen,
        LinearMap.rTensor_tmul, f_vacuum]
    · rw [Data.b_of_not_lt _ h, Data.b_of_not_lt _ h, map_zero]
  ι_c a b := by
    by_cases h : a < b
    · rw [Data.c_of_lt _ h, Data.c_of_lt _ h, Data.ofTensor_gen, Data.ofTensor_gen,
        LinearMap.rTensor_tmul, f_vacuum]
    · rw [Data.c_of_not_lt _ h, Data.c_of_not_lt _ h, map_zero]
  e := act
  R := LinearMap.rTensorHom B ∘ₗ r
  R_J φ a b n v := by
    rw [Data.ofTensor_J, Data.ofTensor_J, LinearMap.comp_apply, LinearMap.coe_rTensorHom]
    induction v with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [mode_left_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, mode_left_tmul, r_j]
  R_b φ a b m v := by
    by_cases h : a < b
    · rw [Data.b_of_lt _ h, Data.b_of_lt _ h, Data.ofTensor_gen, Data.ofTensor_gen]
      exact rTensor_ghost V V' G hV hV' hG hg hg' heven (r_parity φ) _ m v
    · rw [Data.b_of_not_lt _ h, Data.b_of_not_lt _ h, map_zero, map_zero, mode_zero, mode_zero,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  R_c φ a b m v := by
    by_cases h : a < b
    · rw [Data.c_of_lt _ h, Data.c_of_lt _ h, Data.ofTensor_gen, Data.ofTensor_gen]
      exact rTensor_ghost V V' G hV hV' hG hg hg' heven (r_parity φ) _ m v
    · rw [Data.c_of_not_lt _ h, Data.c_of_not_lt _ h, map_zero, map_zero, mode_zero, mode_zero,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  bottom φ a b n := by
    have h : ∀ ψ, (LinearMap.rTensorHom B ∘ₗ r) ψ (V.vacuum ⊗ₜ[ℂ] G.vacuum) =
        r ψ V.vacuum ⊗ₜ[ℂ] G.vacuum := fun ψ => LinearMap.rTensor_tmul _ _ _ _
    change mode ((TensorVA.tensorSVA V' G hV' hG hg').Y (j' a b ⊗ₜ[ℂ] G.vacuum)) n
      ((LinearMap.rTensorHom B ∘ₗ r) φ (V.vacuum ⊗ₜ[ℂ] G.vacuum)) =
        if n = 0 then (LinearMap.rTensorHom B ∘ₗ r) (act a b φ) (V.vacuum ⊗ₜ[ℂ] G.vacuum) else 0
    rw [h, h, mode_left_tmul, r_bottom]
    split_ifs
    · rfl
    · exact TensorProduct.zero_tmul _ _
  R_injective := by
    rw [lift_rTensorHom]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ r_injective).comp
      (TensorProduct.assoc ℂ E A B).symm.injective

end

/-! ## §2  The square-zero extension by a module -/

section SquareZero

/-- Every linear map between purely even vertex algebras preserves the parity. -/
theorem map_mem_parity_toSuper {A A' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup A']
    [Module ℂ A'] (V : PreVertexAlgebra A) (V' : PreVertexAlgebra A') (f : A →ₗ[ℂ] A') (p : ZMod 2)
    (u : A) (hu : u ∈ V.toSuper.parity p) : f u ∈ V'.toSuper.parity p := by
  by_cases hp : p = 0
  · subst hp
    exact DSMor.mem_parity_zero_toSuper V' _
  · have h : u ∈ (if p = 0 then ⊤ else ⊥ : Submodule ℂ A) := hu
    rw [ite_eq_right hp, Submodule.mem_bot] at h
    rw [h, map_zero]
    exact Submodule.zero_mem _

variable {A X B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra A} {P : WeakModule W X} (Gr : P.Graded)
  (G : SuperVertexAlgebra B) (hG : TensorVA.ParityCompatible G)
  (hg : TensorVA.TensorGradingHyp W.toPreVertexAlgebra.toSuper G)
  (hg' : TensorVA.TensorGradingHyp Gr.extension.toSuper G) {ι : Type*} [DecidableEq ι]
  (F : ComplexFermion.Family ι G) {N : ℕ} (e : Root N ≃ ι) (ℓ : ℂ) (j : Fin N → Fin N → A)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (W.toPreVertexAlgebra.toSuper.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • W.toPreVertexAlgebra.toSuper.vacuum else 0)

include j_j in
/-- The products of the currents in the extension. -/
theorem extension_j_j (r s t u : Fin N) (n : ℕ) :
    mode (Gr.extension.toSuper.Y (j r s, 0)) n (j t u, 0) =
      if n = 0 then (if s = t then (j r u, 0) else 0) - (if u = r then (j t s, 0) else 0)
      else if n = 1 then (ℓ * kd N r s t u) • Gr.extension.toSuper.vacuum else 0 := by
  have h : ∀ (p : Prop) [Decidable p] (a : A),
      (if p then ((a, 0) : A × X) else 0) = (if p then a else 0, 0) := fun p _ a => by
    split_ifs <;> rfl
  have h1 : mode (Gr.extension.toSuper.Y (j r s, 0)) n (j t u, 0) =
      (mode (W.toPreVertexAlgebra.toSuper.Y (j r s)) n (j t u), 0) :=
    (Gr.extension_mode_inl (j r s) (j t u, 0) n).trans (Prod.ext rfl (map_zero _))
  have hv : Gr.extension.toSuper.vacuum = (W.toPreVertexAlgebra.toSuper.vacuum, 0) := rfl
  rw [h1, j_j, h, h, hv]
  by_cases h0 : n = 0
  · rw [ite_eq_left h0, ite_eq_left h0, Prod.mk_sub_mk, sub_zero]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : n = 1
    · rw [ite_eq_left h1, ite_eq_left h1, Prod.smul_mk, smul_zero]
    · rw [ite_eq_right h1, ite_eq_right h1]
      rfl

/-- **The data of the complex of a module** of matter with currents of `𝔰𝔩_N`: the square-zero
extension by the module, tensored with the ghosts. -/
def Data.ofModule : Data (TensorVA.tensorSVA Gr.extension.toSuper G
    (DSMor.parityCompatible_toSuper _) hG hg') N ℓ :=
  Data.ofTensor Gr.extension.toSuper G (DSMor.parityCompatible_toSuper _) hG hg'
    Gr.extensionTranslation F e ℓ (fun r s => (j r s, 0))
    (fun _ _ => DSMor.mem_parity_zero_toSuper _ _) (extension_j_j Gr ℓ j j_j)

/-- **The complex of an induced module of matter with currents.**  Let `W` be a vertex operator
algebra with currents `j`, and let `X` be a module with linear maps `r φ : W → X`, for the vectors
`φ` of a space `E`, that commute with the creation modes of the currents, such that the vectors
`r φ 𝟙` are killed by the positive modes and are transformed by the zero modes through operators on
`E`.  If the map `E ⊗ W → X` is injective, the complex of `X` is that of an induced module. -/
def Data.Induced.ofModule (HW : TranslationCovariant W.toPreVertexAlgebra.toSuper)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (act : Fin N → Fin N → End ℂ E) (r : E →ₗ[ℂ] A →ₗ[ℂ] X)
    (r_j : ∀ φ a b (n : ℕ) v, r φ (mode (W.toPreVertexAlgebra.toSuper.Y (j a b)) (-(n : ℤ) - 1) v) =
      mode (P.YM (j a b)) (-(n : ℤ) - 1) (r φ v))
    (r_bottom : ∀ φ a b (n : ℕ), mode (P.YM (j a b)) n (r φ W.toPreVertexAlgebra.toSuper.vacuum) =
      if n = 0 then r (act a b φ) W.toPreVertexAlgebra.toSuper.vacuum else 0)
    (r_injective : Function.Injective (TensorProduct.lift r)) :
    (Data.ofTensor W.toPreVertexAlgebra.toSuper G (DSMor.parityCompatible_toSuper _) hG hg HW F e ℓ
      j (fun _ _ => DSMor.mem_parity_zero_toSuper _ _) j_j).Induced
      (Data.ofModule Gr G hG hg' F e ℓ j j_j) E :=
  Data.Induced.ofTensor W.toPreVertexAlgebra.toSuper Gr.extension.toSuper G
    (DSMor.parityCompatible_toSuper _) (DSMor.parityCompatible_toSuper _) hG hg hg' HW
    Gr.extensionTranslation F e ℓ j (fun _ _ => DSMor.mem_parity_zero_toSuper _ _) j_j
    (fun r s => (j r s, 0)) (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
    (extension_j_j Gr ℓ j j_j) ParityGrading.even_parity_zero (LinearMap.inl ℂ A X) rfl
    (fun u s x => by
      have h := Gr.extension_mode_inl u (x, 0) (-s - 1)
      rw [map_zero, mode_apply, mode_apply, show -(-s - 1) - 1 = s by ring] at h
      exact h.symm)
    (map_mem_parity_toSuper _ _ _) (fun _ _ => rfl) act
    (LinearMap.llcomp ℂ A X (A × X) (LinearMap.inr ℂ A X) ∘ₗ r)
    (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
    (fun φ a b n v => by
      refine Eq.trans ?_ (Gr.extension_mode_inl (j a b) (0, r φ v) (-(n : ℤ) - 1)).symm
      refine Prod.ext (map_zero _).symm ?_
      exact r_j φ a b n v)
    (fun φ a b n => by
      refine (Gr.extension_mode_inl (j a b) (0, r φ W.toPreVertexAlgebra.toSuper.vacuum) n).trans ?_
      have h := r_bottom φ a b n
      by_cases h0 : n = 0
      · rw [ite_eq_left h0] at h ⊢
        exact Prod.ext (map_zero _) h
      · rw [ite_eq_right h0] at h ⊢
        exact Prod.ext (map_zero _) h)
    (by
      have h : TensorProduct.lift (LinearMap.llcomp ℂ A X (A × X) (LinearMap.inr ℂ A X) ∘ₗ r) =
          LinearMap.inr ℂ A X ∘ₗ TensorProduct.lift r := TensorProduct.ext' fun φ v => rfl
      rw [h]
      exact LinearMap.inr_injective.comp r_injective)

section OfModule

variable (HW : TranslationCovariant W.toPreVertexAlgebra.toSuper)
  {E : Type*} [AddCommGroup E] [Module ℂ E]
  (act : Fin N → Fin N → End ℂ E) (r : E →ₗ[ℂ] A →ₗ[ℂ] X)
  (r_j : ∀ φ a b (n : ℕ) v, r φ (mode (W.toPreVertexAlgebra.toSuper.Y (j a b)) (-(n : ℤ) - 1) v) =
    mode (P.YM (j a b)) (-(n : ℤ) - 1) (r φ v))
  (r_bottom : ∀ φ a b (n : ℕ), mode (P.YM (j a b)) n (r φ W.toPreVertexAlgebra.toSuper.vacuum) =
    if n = 0 then r (act a b φ) W.toPreVertexAlgebra.toSuper.vacuum else 0)
  (r_injective : Function.Injective (TensorProduct.lift r))

/-- The bottom of the complex of the module. -/
theorem Data.Induced.ofModule_bot (φ : E) :
    (Data.Induced.ofModule Gr G hG hg hg' F e ℓ j j_j HW act r r_j r_bottom r_injective).bot φ =
      ((0, r φ W.toPreVertexAlgebra.toSuper.vacuum) : A × X) ⊗ₜ[ℂ] G.vacuum :=
  LinearMap.rTensor_tmul _ _ _ _

/-- **The space of the complex** is the copy of `X ⊗ G` in the extension, if the vectors `r φ v`
span the module `X`. -/
theorem Data.Induced.ofModule_space (hsurj : Function.Surjective (TensorProduct.lift r)) :
    (Data.Induced.ofModule Gr G hG hg hg' F e ℓ j j_j HW act r r_j r_bottom r_injective).space =
      LinearMap.range ((LinearMap.inr ℂ A X).rTensor B) := by
  have h : TensorProduct.lift (LinearMap.llcomp ℂ A X (A × X) (LinearMap.inr ℂ A X) ∘ₗ r) =
      LinearMap.inr ℂ A X ∘ₗ TensorProduct.lift r := TensorProduct.ext' fun φ v => rfl
  change LinearMap.range (TensorProduct.lift (LinearMap.rTensorHom B ∘ₗ
    LinearMap.llcomp ℂ A X (A × X) (LinearMap.inr ℂ A X) ∘ₗ r)) = _
  rw [lift_rTensorHom, h, LinearMap.rTensor_comp, LinearMap.comp_assoc]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    ((LinearMap.rTensor_surjective B hsurj).comp (TensorProduct.assoc ℂ E A B).symm.surjective))

/-- A state of the matter whose mode is a scalar on the vectors `r φ 𝟙` is a scalar on the bottom of
the complex. -/
theorem Data.Induced.ofModule_scalar {T : A} {m : ℤ} {e₀ : ℂ}
    (hT : ∀ φ, mode (P.YM T) m (r φ W.toPreVertexAlgebra.toSuper.vacuum) =
      e₀ • r φ W.toPreVertexAlgebra.toSuper.vacuum) (φ : E) :
    mode ((TensorVA.tensorSVA Gr.extension.toSuper G (DSMor.parityCompatible_toSuper _) hG hg').Y
      ((Data.Induced.ofModule Gr G hG hg hg' F e ℓ j j_j HW act r r_j r_bottom r_injective).ι
        (T ⊗ₜ[ℂ] G.vacuum))) m
      ((Data.Induced.ofModule Gr G hG hg hg' F e ℓ j j_j HW act r r_j r_bottom r_injective).bot φ) =
    e₀ • (Data.Induced.ofModule Gr G hG hg hg' F e ℓ j j_j HW act r r_j r_bottom
      r_injective).bot φ := by
  rw [Data.Induced.ofModule_bot]
  change mode ((TensorVA.tensorSVA Gr.extension.toSuper G _ hG hg').Y
    ((LinearMap.inl ℂ A X).rTensor B (T ⊗ₜ[ℂ] G.vacuum))) m _ = _
  rw [LinearMap.rTensor_tmul, mode_left_tmul]
  have h : mode (Gr.extension.toSuper.Y (LinearMap.inl ℂ A X T)) m
      (0, r φ W.toPreVertexAlgebra.toSuper.vacuum) =
        e₀ • ((0, r φ W.toPreVertexAlgebra.toSuper.vacuum) : A × X) := by
    refine (Gr.extension_mode_inl T (0, r φ W.toPreVertexAlgebra.toSuper.vacuum) m).trans ?_
    rw [Prod.smul_mk, smul_zero]
    exact Prod.ext (map_zero _) (hT φ)
  rw [h, TensorProduct.smul_tmul']

end OfModule

end SquareZero

end

end VOA.DSSln
