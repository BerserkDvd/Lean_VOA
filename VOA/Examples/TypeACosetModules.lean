/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnTensorNatural
import VOA.Examples.LevelOneModules
import VOA.Examples.TypeACosetCoefficients

/-!
# A level-one module as a second factor

Let `W` be a vertex operator algebra with currents of `𝔰𝔩_N` at level one, `N = n + 2`, for example
`L₁(𝔰𝔩_N)`, and `M_w` its spectral flow by a weight `w` (`Examples.LevelOneModules`).  Both `W` and
the square-zero extension `W ⋉ M_w` are second factors for the complex of
`Examples.TypeACosetCoefficients` (`baseFactor`, `modFactor`).

The Miura map is natural in the second factor (`SecondFactor.miura_map`).  With the inclusion of `W`
in the extension it gives the Miura images of the states of `V^k(𝔰𝔩_N) ⊗ W` in the extension, and in
particular of the coset, the vectors killed by the nonnegative modes of the diagonal currents
(`inAlg_mem_invariants`).

## Main declarations

* `DSSln.tensor_op_lTensor`, `tensor_op_rTensor`, `SecondFactor.emb_lTensor`,
  **`SecondFactor.miura_map`**.
* **`baseFactor`**, **`modFactor`**, `inl_currents`, `inr_currents`.
* `inAlg`, `diag_inAlg`, `inAlg_mem`, `inAlg_mem_invariants`, `dgOp_snd`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura TypeAWeyl WeakModule
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  Naturality -/

/-- The insertion of a vector of a middle factor is natural in the last factor. -/
theorem insertMid_lTensor {A B C C' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] [AddCommGroup C'] [Module ℂ C'] (f : C →ₗ[ℂ] C')
    (g : B) (u : A ⊗[ℂ] C) :
    insertMid A C' g (f.lTensor A u) = f.lTensor (A ⊗[ℂ] B) (insertMid A C g u) := by
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y => rfl

/-- The diagonal currents are natural in the second factor. -/
theorem tensor_op_lTensor {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    {M N N' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup N']
    [Module ℂ N'] {k l : ℂ} {v : M} {w : N} {w' : N'} (A : VacuumCurrents κ k v)
    (B : VacuumCurrents κ l w) (B' : VacuumCurrents κ l w') (f : N →ₗ[ℂ] N')
    (hf : ∀ (m : ℤ) (x : 𝔤) (y : N), f (B.op m x y) = B'.op m x (f y)) (m : ℤ) (x : 𝔤)
    (u : M ⊗[ℂ] N) :
    (A.tensor B').op m x (f.lTensor M u) = f.lTensor M ((A.tensor B).op m x u) := by
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a y =>
    rw [LinearMap.lTensor_tmul, tensor_tmul, tensor_tmul, map_add, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, hf]

/-- The diagonal currents are natural in the first factor. -/
theorem tensor_op_rTensor {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    {k l : ℂ} {X X' Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    [AddCommGroup Y] [Module ℂ Y] {v : X} {v' : X'} {w : Y} (A : VacuumCurrents κ k v)
    (A' : VacuumCurrents κ k v') (B : VacuumCurrents κ l w) (e : X ≃ₗ[ℂ] X')
    (he : ∀ (m : ℤ) (x : 𝔤) (u : X), e (A.op m x u) = A'.op m x (e u)) (m : ℤ) (x : 𝔤)
    (z : X ⊗[ℂ] Y) :
    (A'.tensor B).op m x (TensorProduct.congr e (LinearEquiv.refl ℂ Y) z) =
      TensorProduct.congr e (LinearEquiv.refl ℂ Y) ((A.tensor B).op m x z) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul u y =>
    rw [TensorProduct.congr_tmul, tensor_tmul, tensor_tmul, map_add, TensorProduct.congr_tmul,
      TensorProduct.congr_tmul, he]
    rfl

namespace SecondFactor

variable {n : ℕ} {P P' : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup P'] [Module ℂ P']
  (F : SecondFactor n P) (G : SecondFactor n P') (f : P →ₗ[ℂ] P')
  (hf : ∀ (m : ℤ) (x : sl (Fin (n + 2)) ℂ) (y : P), f (F.currents.op m x y) =
    G.currents.op m x (f y))
  (k : ℂ) (hk : k + (slD n).h ≠ 0)

theorem emb_lTensor (u : Vacuum (slD n) k ⊗[ℂ] P) :
    emb P' k (f.lTensor _ u) = f.lTensor _ (emb P k u) :=
  insertMid_lTensor f _ u

include hf in
/-- **The Miura map on the closed vectors is natural in the second factor.** -/
theorem miura_map {z : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] P} (hz : (F.data k hk).Q 0 z = 0) :
    G.miura k hk (f.lTensor _ z) = f.lTensor (FockN (n + 2)) (F.miura k hk z) :=
  Data.cohMiura_map (dsSVA n k hk) F.alg G.alg (dsSVA_compatible n k hk) F.compatible G.compatible
    (F.gradingHyp k hk) (G.gradingHyp k hk) f (dsData n k hk) F.translation G.translation 1 F.J
    F.J_even F.J_J G.J G.J_even G.J_J
    (fun r s m y => (congrArg (fun T : End ℂ P => f (T y)) (F.J_mode r s m)).trans
      ((hf m _ y).trans (congrArg (fun T : End ℂ P' => T (f y)) (G.J_mode r s m)).symm))
    (dsData_free n k hk) hz

end SecondFactor

/-! ## §2  The extension of a level-one algebra by a level-one module as a second factor -/

section Split

variable {X V : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]

theorem snd_inr_lTensor (z : X ⊗[ℂ] V) :
    (LinearMap.snd ℂ V V).lTensor X ((LinearMap.inr ℂ V V).lTensor X z) = z := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.snd_comp_inr,
    LinearMap.lTensor_id,
    LinearMap.id_apply]

theorem fst_inr_lTensor (z : X ⊗[ℂ] V) :
    (LinearMap.fst ℂ V V).lTensor X ((LinearMap.inr ℂ V V).lTensor X z) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.fst_comp_inr,
    LinearMap.lTensor_zero,
    LinearMap.zero_apply]

theorem inr_lTensor_injective : Function.Injective ((LinearMap.inr ℂ V V).lTensor X) :=
  Function.LeftInverse.injective snd_inr_lTensor

theorem inl_fst_add_inr_snd (z : X ⊗[ℂ] (V × V)) :
    (LinearMap.inl ℂ V V).lTensor X ((LinearMap.fst ℂ V V).lTensor X z) +
      (LinearMap.inr ℂ V V).lTensor X ((LinearMap.snd ℂ V V).lTensor X z) = z := by
  induction z with
  | add z z' hz hz' =>
    simp only [map_add]
    rw [add_add_add_comm, hz, hz']
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, ← TensorProduct.tmul_add]
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)

/-- A vector without a component along the first summand lies in the second. -/
theorem eq_inr_of_fst {z : X ⊗[ℂ] (V × V)} (h : (LinearMap.fst ℂ V V).lTensor X z = 0) :
    (LinearMap.inr ℂ V V).lTensor X ((LinearMap.snd ℂ V V).lTensor X z) = z := by
  have h1 := inl_fst_add_inr_snd z
  rwa [h, map_zero, zero_add] at h1

end Split

section Factors

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)

/-- The level-one algebra as a second factor. -/
def baseFactor : SecondFactor n V where
  alg := W.toPreVertexAlgebra.toSuper
  translation := Sl2CosetConcrete.voaTranslation W
  even y := DSMor.mem_parity_zero_toSuper _ y
  supported := Sl2CosetConcrete.voaNatSupported W
  currents := B
  real := C.real
  weight := C.one

variable (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ)

/-- **The extension of the level-one algebra by the level-one module `M_w`, as a second factor.** -/
def modFactor : SecondFactor n (V × V) where
  alg := (flowExt C hi w).toSuper
  translation := (flowGraded C hi w).extensionTranslation
  even y := DSMor.mem_parity_zero_toSuper _ y
  supported := flowExt_natSupported C hi w
  currents := extCur C hi w
  real := extCur_realized C hi w
  weight x := by
    have h1 : B.op (-1) x W.vacuum ∈ W.grading 1 := by
      have h := C.one x
      have h2 := W.toPreVertexAlgebra.gradingC_intCast 1
      rw [Int.cast_one] at h2
      change _ ∈ W.toPreVertexAlgebra.gradingC 1 at h
      rwa [h2] at h
    rw [B.onExtension_op_vacuum]
    change _ ∈ (flowExt C hi w).gradingC 1
    have h3 := (flowExt C hi w).gradingC_intCast 1
    rw [Int.cast_one] at h3
    rw [h3]
    exact ⟨h1, Submodule.zero_mem _⟩

theorem inl_currents (m : ℤ) (x : sl (Fin (n + 2)) ℂ) (y : V) :
    LinearMap.inl ℂ V V ((baseFactor C).currents.op m x y) =
      (modFactor C hi w).currents.op m x (LinearMap.inl ℂ V V y) :=
  Prod.ext rfl (map_zero ((flowCur C hi w).op m x)).symm

theorem inr_currents (m : ℤ) (x : sl (Fin (n + 2)) ℂ) (y : V) :
    LinearMap.inr ℂ V V ((flowCur C hi w).op m x y) =
      (modFactor C hi w).currents.op m x (LinearMap.inr ℂ V V y) :=
  Prod.ext (map_zero (B.op m x)).symm rfl

variable (k : ℂ) (hk : k + (slD n).h ≠ 0)

/-! ## §3  The states of the algebra in the extension -/

/-- The inclusion of `V^k ⊗ W` in the tensor product of `V^k` with the extension. -/
abbrev inAlg : Vacuum (slD n) k ⊗[ℂ] V →ₗ[ℂ] Vacuum (slD n) k ⊗[ℂ] (V × V) :=
  (LinearMap.inl ℂ V V).lTensor _

theorem diag_inAlg (m : ℤ) (x : sl (Fin (n + 2)) ℂ) (u : Vacuum (slD n) k ⊗[ℂ] V) :
    ((modFactor C hi w).diag k).op m x (inAlg k u) =
      inAlg k (((baseFactor C).diag k).op m x u) :=
  tensor_op_lTensor _ (baseFactor C).currents (modFactor C hi w).currents (LinearMap.inl ℂ V V)
    (fun m x y => inl_currents C hi w m x y) m x u

theorem inAlg_mem {a : Vacuum (slD n) k ⊗[ℂ] V} (ha : a ∈ ((baseFactor C).diag k).invariants) :
    inAlg k a ∈ (modFactor C hi w).closedVec k := fun _ _ _ m hm =>
  (diag_inAlg C hi w k m _ a).trans ((congrArg (inAlg k) (ha m hm _)).trans (map_zero _))

/-- An invariant of the diagonal currents of `V^k ⊗ W` is one in the extension. -/
theorem inAlg_mem_invariants {a : Vacuum (slD n) k ⊗[ℂ] V}
    (ha : a ∈ ((baseFactor C).diag k).invariants) :
    inAlg k a ∈ ((modFactor C hi w).diag k).invariants := fun m hm x =>
  (diag_inAlg C hi w k m x a).trans ((congrArg (inAlg k) (ha m hm x)).trans (map_zero _))

/-- The projection to the module intertwines the diagonal Cartan currents. -/
theorem dgOp_snd (κ : ℂ) (t : Fin (n + 2)) (m : ℤ) (z : FockN (n + 2) ⊗[ℂ] (V × V)) :
    (LinearMap.snd ℂ V V).lTensor _ (dgOp κ (modFactor C hi w).currents t m z) =
      dgOp κ (flowCur C hi w) t m ((LinearMap.snd ℂ V V).lTensor _ z) := by
  induction z with
  | add z z' h h' => simp only [map_add, h, h']
  | tmul P y =>
    rw [dgOp_tmul, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      dgOp_tmul]
    rfl

end Factors

end

end VOA.DSSln
