/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.EmbeddedModule
import VOA.Examples.SpectralFlowSln
import VOA.Examples.TypeACosetWAlgebra
import VOA.Examples.TypeACosetWeylMultiplicity

/-!
# The products of a Weyl module with a level-one module as modules of the coset

Let `N = n + 2`, let `F` be an irreducible finite-dimensional representation of `𝔰𝔩_N`, `V^k(F)` its
Weyl module, `W` a vertex operator algebra with currents of `𝔰𝔩_N` at level one, and `M_w` the
module of `W` given by the spectral flow with an integral weight `w`.  The tensor product
`V^k ⊗ W` acts on `V^k(F) ⊗ M_w` by the products `a₍ₘ₎u` (`Examples.TypeACosetWeylMultiplicity`).

The tensor product of the square-zero extensions of `V^k` by `V^k(F)` and of `W` by `M_w` contains
the algebra `V^k ⊗ W` (`extAlg`, `extAlg_mode`) and the space `V^k(F) ⊗ M_w` (`extVec`), and the
action is given by its products (`extVec_weylCosetAct`).

**Theorem** (`cosetWeylModule`).  At every level `k` of the coset construction (`TraceLevel`), that
is for `k + N + 1 ≠ 0` and `d(k + N) ≠ 0, N` for all integers `d ≥ 1`, the space
`V^k(F) ⊗ M_w` is a module of the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, by the products `a₍ₘ₎u`.  The
highest weight vectors of the diagonal currents of a given weight are a submodule (`cosetWeylSub`).

## Main declarations

* `DSSln.weylCosetActₗ`, `extAlg`, `extVec`, `extVec_weylCosetAct`, `extAlg_mode`.
* **`DSSln.cosetWeylAct`**, `cosetWeylAct_tmul`, `op_cosetWeylAct`, `cosetWeylAct_mem`.
* **`DSSln.cosetWeylModule`**, `cosetWeylModule_mode`, `cosetWeylSub`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl WeakModule
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §1  The embedding in the tensor product of the extensions -/

section General

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ)
  {F : Type*} [AddCommGroup F] [Module ℂ F] {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F}

/-- The states of `V^k ⊗ W` in the tensor product of the extensions of `V^k` by `V^k(F)` and of `W`
by `M_w`. -/
abbrev extAlg (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) : Vacuum (slD n) k ⊗[ℂ] V →ₗ[ℂ]
    (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] (V × V) :=
  SecondFactor.algIn (V × V) k σ ∘ₗ inAlg k

/-- The vectors of `V^k(F) ⊗ M_w` in the tensor product of the extensions. -/
abbrev extVec (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) : WeylModule (slD n).invariant k σ ⊗[ℂ] V →ₗ[ℂ]
    (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] (V × V) :=
  SecondFactor.weylIn (V × V) k σ ∘ₗ weylVec k σ

theorem extVec_injective : Function.Injective (extVec (V := V) k σ) :=
  (SecondFactor.weylIn_injective k).comp inr_lTensor_injective

variable (hk : k + (slD n).h ≠ 0) [FiniteDimensional ℂ F] {z : ℂ}
  (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-- The action of `V^k ⊗ W` on `V^k(F) ⊗ M_w` as a linear map in the state. -/
def weylCosetActₗ (m : ℤ) : Vacuum (slD n) k ⊗[ℂ] V →ₗ[ℂ]
    End ℂ (WeylModule (slD n).invariant k σ ⊗[ℂ] V) where
  toFun a := weylCosetAct C hi w k hk hz a m
  map_add' a b := by
    refine LinearMap.ext fun u => ?_
    simp only [weylCosetAct, SecondFactor.weylAct, map_add, mode_add, LinearMap.comp_apply,
      LinearMap.add_apply]
  map_smul' c a := by
    refine LinearMap.ext fun u => ?_
    simp only [weylCosetAct, SecondFactor.weylAct, map_smul, mode_smul, LinearMap.comp_apply,
      LinearMap.smul_apply, RingHom.id_apply]

/-- **The action is given by the products** of the tensor product of the extensions. -/
theorem extVec_weylCosetAct (a : Vacuum (slD n) k ⊗[ℂ] V) (m : ℤ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    extVec k σ (weylCosetAct C hi w k hk hz a m u) =
      mode (((modFactor C hi w).weylAmb k hk hz).Y (extAlg k σ a)) m (extVec k σ u) :=
  (congrArg (SecondFactor.weylIn (V × V) k σ) (weylVec_weylCosetAct C hi w k hk hz a m u)).trans
    ((modFactor C hi w).weylIn_weylAct k hk hz (inAlg k a) m (weylVec k σ u))

/-- **The states of `V^k ⊗ W` form a vertex subalgebra** of the tensor product of the extensions. -/
theorem extAlg_mode (a b : Vacuum (slD n) k ⊗[ℂ] V) (m : ℤ) :
    extAlg k σ (mode ((TensorVA.tensorSVA (affSVA n k hk) W.toPreVertexAlgebra.toSuper
        (Sl2CosetConcrete.voaParityCompatible _) (Sl2CosetConcrete.voaParityCompatible _)
          (Sl2CosetConcrete.voaTensorGradingHyp _ _)).Y a) m b) =
      mode (((modFactor C hi w).weylAmb k hk hz).Y (extAlg k σ a)) m (extAlg k σ b) := by
  have hg : TensorVA.TensorGradingHyp (affSVA n k hk) (modFactor C hi w).alg :=
    DSMor.tensorGradingHyp_of_natSupported _ _
      (Sl2CosetConcrete.voaNatSupported (affineVOA (slD n) k hk)) (modFactor C hi w).supported
  have e1 : ∀ (a : V) (m : ℤ) (y : V), LinearMap.inl ℂ V V (mode (W.Y a) m y) =
      mode ((modFactor C hi w).alg.Y (LinearMap.inl ℂ V V a)) m (LinearMap.inl ℂ V V y) :=
    fun a m y => (congrArg (Prod.mk (mode (W.Y a) m y))
      (map_zero (mode ((flowModule C hi w).YM a) m)).symm).trans
        ((flowGraded C hi w).extension_mode_inl a (y, 0) m).symm
  have e2 : ∀ (a : Vacuum (slD n) k) (m : ℤ) (y : Vacuum (slD n) k),
      LinearMap.inl ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)
        (mode ((affSVA n k hk).Y a) m y) = mode ((weylExt k hk hz).Y (LinearMap.inl ℂ
          (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) a)) m
            (LinearMap.inl ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) y) :=
    fun a m y => (congrArg (Prod.mk (mode ((affSVA n k hk).Y a) m y))
      (map_zero (mode ((weylMod n k hk σ).YM a) m)).symm).trans
        ((weylGraded (slD n) hk hz).extension_mode_inl a (y, 0) m).symm
  have h1 := mode_lTensor_of_even (affSVA n k hk) (baseFactor C).alg (modFactor C hi w).alg
    (Sl2CosetConcrete.voaParityCompatible _) (baseFactor C).compatible (modFactor C hi w).compatible
    (Sl2CosetConcrete.voaTensorGradingHyp _ W) hg (LinearMap.inl ℂ V V)
    (baseFactor C).even (modFactor C hi w).even e1 a b m
  have h2 := mode_rTensor_of_even (affSVA n k hk) (weylExt k hk hz) (modFactor C hi w).alg
    (Sl2CosetConcrete.voaParityCompatible _) (DSMor.parityCompatible_toSuper _)
    (modFactor C hi w).compatible hg ((modFactor C hi w).weylAmbHyp k hk hz)
    (LinearMap.inl ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ))
    (modFactor C hi w).even e2 (inAlg k a) (inAlg k b) m
  exact (congrArg (SecondFactor.algIn (V × V) k σ) h1).trans h2

end General

/-! ## §2  The coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` -/

variable {n : ℕ} (k : TraceLevel n) (w : Fin (n + 2) → ℤ) {F : Type*} [AddCommGroup F] [Module ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} [FiniteDimensional ℂ F] (hE : (repAction σ).Irreducible)

/-- **The action of `V^k ⊗ L₁` on `V^k(F) ⊗ M_w`**, `a₍ₘ₎u`: the tensor product of the action of
`V^k` on the Weyl module of an irreducible representation `F` and that of `L₁` on `M_w`
(`cosetWeylAct_tmul`). -/
def cosetWeylAct (a : Vacuum (slD n) k.val ⊗[ℂ] L1Space n) (m : ℤ) :
    End ℂ (WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n) :=
  weylCosetAct (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
    (exists_repCasimir σ hE).choose_spec a m

/-- **The action on pure tensors**: `(x ⊗ y)₍ₘ₎(u ⊗ y') = ∑_j x₍₋ⱼ₋₁₎u ⊗ y₍ₘ₊ⱼ₎y'`. -/
theorem cosetWeylAct_tmul (x : Vacuum (slD n) k.val) (y : L1Space n) (m : ℤ)
    (u : WeylModule (slD n).invariant k.val σ) (y' : L1Space n) :
    cosetWeylAct k w hE (x ⊗ₜ[ℂ] y) m (u ⊗ₜ[ℂ] y') =
      ∑ᶠ j : ℤ, mode ((weylMod n k.val (traceLevel_shift k) σ).YM x) (-j - 1) u ⊗ₜ[ℂ]
        mode ((flowModule (l1_cartanModel n) (l1_integral n) w).YM y) (m + j) y' :=
  weylCosetAct_tmul (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
    (exists_repCasimir σ hE).choose_spec x y m u y'

/-- **The coset commutes with the diagonal currents.** -/
theorem op_cosetWeylAct (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (j : ℤ)
    (x : sl (Fin (n + 2)) ℂ) (m : ℤ) (u : WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n) :
    (flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val σ).op j x
        (cosetWeylAct k w hE a.1 m u) =
      cosetWeylAct k w hE a.1 m
        ((flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val σ).op j x u) :=
  op_weylCosetAct (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
    (exists_repCasimir σ hE).choose_spec a.2 j x m u

/-- The coset preserves the highest weight vectors of the diagonal currents. -/
theorem cosetWeylAct_mem {μ : Fin (n + 2) → ℤ}
    (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ)
    {u : WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n}
    (hu : u ∈ weylMultiplicity (l1_cartanModel n) (l1_integral n) w k.val σ μ) :
    cosetWeylAct k w hE a.1 m u ∈
      weylMultiplicity (l1_cartanModel n) (l1_integral n) w k.val σ μ :=
  weylCosetAct_mem (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
    (exists_repCasimir σ hE).choose_spec a.2 m hu

/-- **`V^k(F) ⊗ M_w` as a module of the coset** of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, at every level `k` of the
coset construction (`TraceLevel`): a state `a` acts by the products `a₍ₘ₎u` (`cosetWeylAct`). -/
def cosetWeylModule :
    WeakModule (cosetVOA k) (WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n) :=
  WeakModule.ofEmbedding ((modFactor (l1_cartanModel n) (l1_integral n) w).weylAmbTranslation k.val
      (traceLevel_shift k) (exists_repCasimir σ hE).choose_spec)
    (j := extAlg k.val σ ∘ₗ ((universal (slD n) k.val).tensor (l1Cur n)).invariants.subtype) rfl
    (fun _ => (modFactor (l1_cartanModel n) (l1_integral n) w).weylAmb_even k.val
      (traceLevel_shift k) (exists_repCasimir σ hE).choose_spec _)
    (fun a m b => extAlg_mode (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
      (exists_repCasimir σ hE).choose_spec a.1 b.1 m)
    (extVec_injective k.val)
    (fun m => weylCosetActₗ (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
      (exists_repCasimir σ hE).choose_spec m ∘ₗ
        ((universal (slD n) k.val).tensor (l1Cur n)).invariants.subtype)
    (fun m a u => extVec_weylCosetAct (l1_cartanModel n) (l1_integral n) w k.val
      (traceLevel_shift k) (exists_repCasimir σ hE).choose_spec a.1 m u)

theorem cosetWeylModule_mode (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ) :
    mode ((cosetWeylModule k w hE).YM a) m = cosetWeylAct k w hE a.1 m :=
  WeakModule.ofEmbedding_mode _ _ _ _ _ _ _ a m

/-- **The highest weight vectors of the diagonal currents** of a given weight form a submodule for
the coset. -/
def cosetWeylSub (μ : Fin (n + 2) → ℤ) : WeakModule.Submodule' (cosetWeylModule k w hE) where
  carrier := weylMultiplicity (l1_cartanModel n) (l1_integral n) w k.val σ μ
  act_mem a m u hu := by
    have h : (cosetWeylModule k w hE).act a m u = cosetWeylAct k w hE a.1 m u :=
      LinearMap.congr_fun (cosetWeylModule_mode k w hE a m) u
    rw [h]
    exact cosetWeylAct_mem k w hE a m hu

end

end VOA.DSSln
