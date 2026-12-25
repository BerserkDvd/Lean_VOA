/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnTensorNatural
import VOA.Examples.FockIntertwiner
import VOA.Examples.LevelOneModuleAction

/-!
# The Fock modules of `W_N` in a Fock module tensored with a level-one module

Let `W` be a vertex operator algebra with currents of `𝔰𝔩_N` at level one (`CartanModel`), let `M_w`
be the spectral flow of `W` by a weight `w` (`Examples.LevelOneModules`), and let `v` be an extremal
vector of `W` of weight `u`; as a vector of `M_w` it has the weight `μ = u + w`.  Let `F_p` be the
Fock module of momentum `p` of the bosons at a level `c`.

The polynomials in the relative bosons on the vacuum, in the bosons tensored with `W`, act on the
polynomials in the relative bosons on `1 ⊗ v`, in `F_p ⊗ M_w`.  **This action is that of the bosons
at the level `α + 1 = c/(c + 1)` on the Fock module of the momentum
`p/(c + 1) − (α + 1) μ ∘ rev`** (`ext_fock_mode_fock`).

The products are taken in the tensor product of the extensions of the bosons by `F_p` and of `W` by
`M_w`.

## Main declarations

* `DSSln.mode_rTensor_of_even` — a homomorphism of the first factor of a tensor product.
* `MatrixCurrent.mode_extVac_linX_fock`, **`ext_fock_mode_fock`**.
-/

namespace VOA

open Module (End)
open scoped TensorProduct

noncomputable section

section Natural

open Sl2SemiInfinite

variable {A A' B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup A'] [Module ℂ A']
  [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (V' : SuperVertexAlgebra A') (L : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hV' : TensorVA.ParityCompatible V')
  (hL : TensorVA.ParityCompatible L) (hg : TensorVA.TensorGradingHyp V L)
  (hg' : TensorVA.TensorGradingHyp V' L) (f : A →ₗ[ℂ] A')

/-- **A homomorphism of the first factor gives a homomorphism of the tensor products**, for an even
second factor. -/
theorem DSSln.mode_rTensor_of_even (hev : ∀ y, y ∈ L.parity 0)
    (hf : ∀ (a : A) (m : ℤ) (x : A), f (mode (V.Y a) m x) = mode (V'.Y (f a)) m (f x))
    (a u : A ⊗[ℂ] B) (m : ℤ) :
    f.rTensor B (mode ((TensorVA.tensorSVA V L hV hL hg).Y a) m u) =
      mode ((TensorVA.tensorSVA V' L hV' hL hg').Y (f.rTensor B a)) m (f.rTensor B u) := by
  induction a with
  | add a a' ha ha' =>
    rw [map_add, mode_add, LinearMap.add_apply, map_add, ha, ha', map_add, map_add, mode_add,
      LinearMap.add_apply]
  | tmul a b =>
    induction u with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | tmul x y =>
      have e1 : f.rTensor B (∑ᶠ j : ℤ, mode (V.Y a) (-j - 1) x ⊗ₜ[ℂ] mode (L.Y b) (m + j) y) =
          ∑ᶠ j : ℤ, f.rTensor B (mode (V.Y a) (-j - 1) x ⊗ₜ[ℂ] mode (L.Y b) (m + j) y) :=
        (f.rTensor B).toAddMonoidHom.map_finsum
          (DSSln.finite_support_mode_tmul_add V L a x b y m)
      rw [DSSln.mode_tmul_of_even V L hV hL hg a (hev b), e1, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, DSSln.mode_tmul_of_even V' L hV' hL hg' _ (hev _)]
      refine finsum_congr fun j => ?_
      rw [LinearMap.rTensor_tmul, hf]

end Natural

namespace AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl HeisenbergN MvPolynomial Miura DSSln
open Sl2SemiInfinite WeakModule

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
  (C : CartanModel W B) (hi : (matrixAction B).Integral) (w : Fin n → ℤ) (κ : ℂ)
  (hκ1 : κ - 1 + 1 ≠ 0) (p : Fin n → ℂ)
  (hX : TensorVA.ParityCompatible (fockExt (κ - 1) hκ1 p))
  (hE : TensorVA.ParityCompatible (flowExt C hi w).toSuper)
  (hgX : TensorVA.TensorGradingHyp (fockExt (κ - 1) hκ1 p) (flowExt C hi w).toSuper)

/-- The modes of the image of a boson with coefficients adding up to zero, on the vectors of
`F_p ⊗ M_w`, are the modes of the relative boson plus the momentum. -/
theorem mode_extVac_linX_fock {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) (m : ℤ) (z : FockN n ⊗[ℂ] V) :
    mode ((TensorVA.tensorSVA (fockExt (κ - 1) hκ1 p) (flowExt C hi w).toSuper hX hE hgX).Y
        ((LinearMap.inl ℂ (FockN n) (FockN n)).rTensor (V × V) (extVac κ B (linX θ 0)))) m
        ((LinearMap.inr ℂ (FockN n) (FockN n)).rTensor (V × V)
          ((LinearMap.inr ℂ V V).lTensor (FockN n) z)) =
      (LinearMap.inr ℂ (FockN n) (FockN n)).rTensor (V × V)
        ((LinearMap.inr ℂ V V).lTensor (FockN n) (relMode κ (flowCur C hi w) θ m z +
          (if m = 0 then (κ + 1)⁻¹ * ∑ a, θ a * p a else 0) • z)) := by
  have h0 : (LinearMap.inl ℂ (FockN n) (FockN n)).rTensor (V × V) (extVac κ B (linX θ 0)) =
      (κ + 1)⁻¹ • ((linX θ 0, (0 : FockN n)) ⊗ₜ[ℂ] (flowExt C hi w).toSuper.vacuum -
        κ • (fockExt (κ - 1) hκ1 p).vacuum ⊗ₜ[ℂ]
          (B.op (-1) (cartanElt θ) W.vacuum, (0 : V))) := by
    rw [extVac_apply, relOp_linX κ B hθ, relMode_tmul,
      show (-((0 : ℕ) : ℤ) - 1) = -1 by norm_num,
      show oscθ κ θ (-1) (1 : FockN n) = linX θ 0 by
        rw [show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num, oscθ_creation, mul_one]; rfl, map_smul,
      map_sub, map_smul, map_smul, map_sub, map_smul]
    rfl
  have hr : ∀ y : V, mode ((flowExt C hi w).toSuper.Y (B.op (-1) (cartanElt θ) W.vacuum, (0 : V))) m
      ((0 : V), y) = (0, (flowCur C hi w).op m (cartanElt θ) y) := by
    intro y
    refine ((flowGraded C hi w).extension_mode_inl _ _ m).trans ?_
    exact Prod.ext (map_zero _) rfl
  have hl : ∀ P : FockN n, mode ((fockExt (κ - 1) hκ1 p).Y (linX θ 0, (0 : FockN n))) m
      ((0 : FockN n), P) = (0, oscθ κ θ m P + if m = 0 then (∑ a, θ a * p a) • P else 0) := by
    intro P
    rw [ext_mode_inl_inr]
    refine Prod.ext rfl ?_
    have h1 : mode ((fock (κ - 1) hκ1 p).YM (linX θ 0)) m = fockCur (κ - 1) p θ m :=
      fock_currentStateN (κ - 1) hκ1 p θ m
    change mode ((fock (κ - 1) hκ1 p).YM (linX θ 0)) m P = _
    rw [h1, fockCur_eq, sub_add_cancel]
    rfl
  induction z with
  | add z z' h h' =>
    simp only [map_add, smul_add] at h h' ⊢
    rw [h, h']
    abel
  | tmul P y =>
    rw [h0, map_smul, mode_smul, LinearMap.smul_apply, map_sub, mode_sub, LinearMap.sub_apply,
      map_smul, mode_smul, LinearMap.smul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.inr_apply, LinearMap.inr_apply, TensorVA.mode_left_tmul,
      DSSln.mode_right_tmul_even' _ _ hX hE hgX (DSMor.mem_parity_zero_toSuper _ _), hr, hl,
      relMode_tmul, map_add, map_smul, map_sub, map_smul, map_smul, map_add, map_smul, map_sub,
      map_smul, map_smul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    split_ifs with hm
    · have h1 : ((0 : FockN n), oscθ κ θ m P + (∑ a, θ a * p a) • P) =
          ((0 : FockN n), oscθ κ θ m P) + (∑ a, θ a * p a) • ((0 : FockN n), P) := by
        ext <;> simp
      rw [h1, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', mul_smul]
      change (κ + 1)⁻¹ • (((0 : FockN n), oscθ κ θ m P) ⊗ₜ[ℂ] ((0 : V), y) +
        (∑ a, θ a * p a) • ((0 : FockN n), P) ⊗ₜ[ℂ] ((0 : V), y) -
          κ • ((0 : FockN n), P) ⊗ₜ[ℂ] ((0 : V), (flowCur C hi w).op m (cartanElt θ) y)) =
        (κ + 1)⁻¹ • (((0 : FockN n), oscθ κ θ m P) ⊗ₜ[ℂ] ((0 : V), y) -
          κ • ((0 : FockN n), P) ⊗ₜ[ℂ] ((0 : V), (flowCur C hi w).op m (cartanElt θ) y)) +
        (κ + 1)⁻¹ • (∑ a, θ a * p a) • ((0 : FockN n), P) ⊗ₜ[ℂ] ((0 : V), y)
      module
    · rw [add_zero, zero_smul, add_zero]
      rfl

/-- **The polynomials in the relative bosons on a Fock module tensored with a level-one module: the
action.**  Let `v` be an extremal vector of `W` of weight `u`, regarded as a vector of `M_w`.  For a
polynomial `P` without the sum of the bosons and any polynomial `Q`, the product of the value of `P`
at the relative bosons on the vacuum with the value of `Q` on `1 ⊗ v` in `F_p ⊗ M_w` is the value on
`1 ⊗ v` of the action of `P` on `Q` in the Fock module of the momentum
`p/(κ + 1) − (α + 1) μ ∘ rev`, `μ = u + w`, of the bosons at the level `α + 1 = κ/(κ + 1)`. -/
theorem ext_fock_mode_fock {α : ℂ} (hα : α + 1 ≠ 0) (hrel : (α + 1) * (κ + 1) = κ) (hκ : κ ≠ 0)
    (hκ' : κ + 1 ≠ 0) {u μ : Fin n → ℤ} (hμ : u + w = μ) {v : V} (hv : Extremal W B u v)
    {p' : Fin n → ℂ} (hp : ∀ θ : Fin n → ℂ, ∑ a, θ a = 0 → ∑ a, θ a * p' a =
      ∑ a, θ a * relMomentum α μ a + (κ + 1)⁻¹ * ∑ a, θ a * p a)
    {P : FockN n} (hP : ∀ l, sumDerivN n l P = 0) (m : ℤ) (Q : FockN n) :
    mode ((TensorVA.tensorSVA (fockExt (κ - 1) hκ1 p) (flowExt C hi w).toSuper hX hE hgX).Y
        ((LinearMap.inl ℂ (FockN n) (FockN n)).rTensor (V × V)
          ((LinearMap.inl ℂ V V).lTensor (FockN n) (relOp κ B P (1 ⊗ₜ[ℂ] W.vacuum))))) m
        ((LinearMap.inr ℂ (FockN n) (FockN n)).rTensor (V × V)
          ((LinearMap.inr ℂ V V).lTensor (FockN n) (relOp κ B Q (1 ⊗ₜ[ℂ] v)))) =
      (LinearMap.inr ℂ (FockN n) (FockN n)).rTensor (V × V)
        ((LinearMap.inr ℂ V V).lTensor (FockN n)
          (relOp κ B (mode ((fock α hα p').YM P) m Q) (1 ⊗ₜ[ℂ] v))) := by
  subst hμ
  have hU := Sl2CosetConcrete.voaParityCompatible W
  have hFV := Sl2CosetConcrete.voaParityCompatible (Miura.ambient (κ - 1) hκ1 n)
  have hgF := Sl2CosetConcrete.voaTensorGradingHyp (Miura.ambient (κ - 1) hκ1 n) W
  have hgE : TensorVA.TensorGradingHyp (FV (κ - 1) hκ1 n) (flowExt C hi w).toSuper :=
    DSMor.tensorGradingHyp_of_natSupported _ _
      (Sl2CosetConcrete.voaNatSupported (Miura.ambient (κ - 1) hκ1 n)) (flowExt_natSupported C hi w)
  have he : ∀ z, z ∈ (TensorVA.tensorSVA (fockExt (κ - 1) hκ1 p) (flowExt C hi w).toSuper
      hX hE hgX).parity 0 := by
    intro z
    induction z with
    | add z z' h h' => exact Submodule.add_mem _ h h'
    | tmul P y =>
      exact TensorVA.tmul_mem_tenParity _ _ (DSMor.mem_parity_zero_toSuper _ P)
        (by rw [sub_zero]; exact DSMor.mem_parity_zero_toSuper _ y)
  have key := fock_mode_of_currents
    (translationCovariant_tensorSVA (fockGraded (κ - 1) hκ1 p).extensionTranslation
      (flowGraded C hi w).extensionTranslation hX hE hgX) he hα p'
    ((LinearMap.inl ℂ (FockN n) (FockN n)).rTensor (V × V) ∘ₗ extVac κ B)
    ((LinearMap.inr ℂ (FockN n) (FockN n)).rTensor (V × V) ∘ₗ extVec κ B v)
    (by rw [LinearMap.comp_apply, extVac_apply, map_one, Module.End.one_apply]; rfl)
    (fun θ hθ m x => by
      have h1 : mode ((fock α hα p').YM (linX θ 0)) m = fockCur α p' θ m :=
        fock_currentStateN α hα _ θ m
      have h2 : fockCur α p' θ m x = fockCur α (relMomentum α (u + w)) θ m x +
          (if m = 0 then (κ + 1)⁻¹ * ∑ a, θ a * p a else 0) • x := by
        rw [fockCur_eq, fockCur_eq, hp θ hθ]
        split_ifs
        · rw [add_smul, add_assoc]
        · simp only [zero_smul, add_zero]
      rw [h1, h2, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, extVec_apply,
        extVec_apply, mode_extVac_linX_fock C hi w κ hκ1 p hX hE hgX hθ,
        ← relOp_flowCur C hi w κ, ← relOp_flowCur C hi w κ, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, relOp_fockCur κ hrel hκ' (hv.flow_axis_zero C hi w)
          (fun m hm t => hv.flow_axis_pos C hi w hm t) hθ])
    (fun θ hθ j P => by
      have h1 := relOp_mode C κ hκ1 hFV hU hgF hα hrel hκ hκ' (fun l => sumDerivN_linX hθ 0 l)
        (-(j : ℤ) - 1) (cen P)
      have h2 := (congrArg ((LinearMap.inl ℂ V V).lTensor (FockN n)) h1).trans
        (mode_lTensor_of_even _ _ _ hFV hU hE hgF hgE (LinearMap.inl ℂ V V)
          (fun y => DSMor.mem_parity_zero_toSuper _ y) (fun y => DSMor.mem_parity_zero_toSuper _ y)
          (fun a m y => by
            refine Eq.trans ?_ ((flowGraded C hi w).extension_mode_inl a (y, 0) m).symm
            exact Prod.ext rfl (map_zero _).symm) _ _ _)
      refine (congrArg ((LinearMap.inl ℂ (FockN n) (FockN n)).rTensor (V × V)) h2).trans ?_
      exact mode_rTensor_of_even _ _ _ hFV hX hE hgE hgX (LinearMap.inl ℂ (FockN n) (FockN n))
        (fun y => DSMor.mem_parity_zero_toSuper _ y)
        (fun a m y => by
          refine Eq.trans ?_ ((fockGraded (κ - 1) hκ1 p).extension_mode_inl a (y, 0) m).symm
          exact Prod.ext rfl (map_zero _).symm) _ _ _) P m Q
  rw [cen_eq_self κ B hκ hκ' C.nonzero hP] at key
  exact key.symm

end AffineGeneral.MatrixCurrent

end

end VOA
