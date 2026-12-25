/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LevelOneFockAction
import VOA.Examples.TypeACosetHom
import VOA.Examples.TypeACosetWeylAction

/-!
# The multiplicity spaces of the diagonal currents in `V^k(F) ⊗ M`

Let `W` be a vertex operator algebra with currents of `𝔰𝔩_N` at level one, `N = n + 2`, for example
`L₁(𝔰𝔩_N)`, `M_w` its spectral flow by a weight `w`, and `V^k(F)` the Weyl module of an irreducible
representation `F` with the highest weight `λ`.  The *multiplicity space* of a weight `μ` is the
space of the highest weight vectors of weight `μ` of the diagonal currents of `V^k(F) ⊗ M_w`
(`weylMultiplicity`).

The coset of `V^k(𝔰𝔩_N) ⊗ W`, the vectors killed by the nonnegative modes of the diagonal currents,
acts on it by the products `a₍ₘ₎u` (`weylCosetAct`, `weylCosetAct_mem`).

A vector killed by the nonnegative modes of the diagonal currents of the strictly upper triangular
matrices has a *Miura image* in the bosons at the level `k + N` tensored with `M_w` (`weylImage`).

* It does not see the sum of the bosons (`weylImage_centred`), and it intertwines the nonnegative
  modes of the diagonal Cartan currents with those of the bosons, on a Fock module whose momentum is
  given by `λ`, plus those of `M_w` (`weylImage_axis`).
* **The Miura image of a product with a vector of the coset** (`weylImage_cosetAct`): if `a` is a
  vector of the coset with the polynomial `P` and the Miura image of `u` is the value of a
  polynomial `Q` at the relative bosons on `1 ⊗ v`, for an extremal vector `v`, then the Miura image
  of `a₍ₘ₎u` is the value of `P₍ₘ₎Q`, for the bosons at the level `α + 1 = (k + N)/(k + N + 1)` on
  a Fock module.

## Main declarations

* `SecondFactor.weylAct_map`, `SecondFactor.weylMiura_mode`.
* `flowWeylDiag`, **`weylMultiplicity`**, `weylCosetAct`, `weylCosetAct_tmul`, `op_weylCosetAct`,
  `weylCosetAct_mem`.
* `weylImage`, `inr_weylImage`, `weylImage_centred`, `weylImage_axis`, **`weylImage_cosetAct`**.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl WeakModule
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §1  Naturality of the action in the second factor -/

section Natural

variable {X Y Z T : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup T] [Module ℂ T]

theorem lTensor_rTensor_apply (f : X →ₗ[ℂ] Y) (g : Z →ₗ[ℂ] T) (u : X ⊗[ℂ] Z) :
    g.lTensor Y (f.rTensor Z u) = f.rTensor T (g.lTensor X u) := by
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y => rfl

/-- The projection of the last factor to its second summand fixes the vectors of that summand, also
after the insertion of a middle factor. -/
theorem insertMid_inr_snd (A X G V : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup X]
    [Module ℂ X] [AddCommGroup G] [Module ℂ G] [AddCommGroup V] [Module ℂ V] (g : G)
    (u : X ⊗[ℂ] V) :
    insertMid (A × X) (V × V) g ((LinearMap.inr ℂ A X).rTensor (V × V)
        ((LinearMap.inr ℂ V V).lTensor X u)) =
      (LinearMap.inr ℂ V V ∘ₗ LinearMap.snd ℂ V V).lTensor ((A × X) ⊗[ℂ] G)
        (insertMid (A × X) (V × V) g ((LinearMap.inr ℂ A X).rTensor (V × V)
          ((LinearMap.inr ℂ V V).lTensor X u))) := by
  induction u with
  | add u v hu hv => simp only [map_add]; rw [← hu, ← hv]
  | tmul u y => rfl

theorem inr_rTensor_injective : Function.Injective ((LinearMap.inr ℂ X X).rTensor Y) :=
  Function.LeftInverse.injective (g := (LinearMap.snd ℂ X X).rTensor Y) fun u => by
    induction u with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y => rfl

theorem snd_eigen {z' : X ⊗[ℂ] (Y × Y)} {D : X ⊗[ℂ] (Y × Y)} {D' : X ⊗[ℂ] Y} {c d : ℂ}
    (hD : (LinearMap.snd ℂ Y Y).lTensor X D = D') (h : c • z' = D + d • z') :
    D' + d • (LinearMap.snd ℂ Y Y).lTensor X z' = c • (LinearMap.snd ℂ Y Y).lTensor X z' := by
  rw [← map_smul, ← map_smul, h, map_add, hD]

theorem add_smul_one_apply {T T' : End ℂ X} (h : T = T') (c : ℂ) (x : X) :
    (T + c • (1 : End ℂ X)) x = T' x + c • x := by rw [h]; rfl

/-- If a linear map takes `x` to `c x` and factors through `y`, it takes the value `c y`. -/
theorem smul_of_eq (f : X →ₗ[ℂ] Y) {x x' : X} {c : ℂ} (h : x' = c • x) : f x' = c • f x := by
  rw [h, map_smul]

end Natural

namespace SecondFactor

variable {n : ℕ} {P P' : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup P'] [Module ℂ P']
  (G : SecondFactor n P) (G' : SecondFactor n P')
  (k : ℂ) (hk : k + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} [FiniteDimensional ℂ F] {z : ℂ}
  (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-- **The action on `V^k(F) ⊗ P` is natural in `P`**, for the homomorphisms of vertex algebras. -/
theorem weylAct_map (f : P →ₗ[ℂ] P')
    (hf : ∀ (a : P) (m : ℤ) (y : P), f (mode (G.alg.Y a) m y) = mode (G'.alg.Y (f a)) m (f y))
    (a : Vacuum (slD n) k ⊗[ℂ] P) (m : ℤ) (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    f.lTensor _ (G.weylAct k hk hz a m u) =
      G'.weylAct k hk hz (f.lTensor _ a) m (f.lTensor _ u) := by
  have h1 := mode_lTensor_of_even (weylExt k hk hz) G.alg G'.alg (DSMor.parityCompatible_toSuper _)
    G.compatible G'.compatible (G.weylAmbHyp k hk hz) (G'.weylAmbHyp k hk hz) f G.even G'.even hf
    (algIn P k σ a) (weylIn P k σ u) m
  have h2 : f.lTensor _ (algIn P k σ a) = algIn P' k σ (f.lTensor _ a) :=
    lTensor_rTensor_apply (LinearMap.inl ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ))
      f a
  have h3 : f.lTensor _ (weylIn P k σ u) = weylIn P' k σ (f.lTensor _ u) :=
    lTensor_rTensor_apply (LinearMap.inr ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ))
      f u
  have h4 := lTensor_rTensor_apply
    (LinearMap.snd ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)) f
      (mode ((G.weylAmb k hk hz).Y (algIn P k σ a)) m (weylIn P k σ u))
  refine h4.trans (congrArg ((LinearMap.snd ℂ (Vacuum (slD n) k)
    (WeylModule (slD n).invariant k σ)).rTensor P') (h1.trans ?_))
  exact congrArg₂ (fun X Z => mode ((G'.weylAmb k hk hz).Y X) m Z) h2 h3

/-- The ghost number of the vectors without ghosts, in the complex of `V^k ⊗ P`, is zero. -/
theorem Gh_emb (u : Vacuum (slD n) k ⊗[ℂ] P) : (G.data k hk).Gh (emb P k u) = 0 :=
  Gh_insertMid (affSVA n k hk) (ghM n).W G.alg (affSVA_compatible n k hk) (ghM n).compatible
    (ds_gradingHyp n k hk) (dsSVA_compatible n k hk) G.compatible (G.gradingHyp k hk)
    (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) k hk)) (ghM n).fields (rootEquiv n)
    (fun r s => cur n k (proj (unit (r, s)))) (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
    (cur_J_J n k hk) G.translation 1 G.J G.J_even G.J_J
    (fun x => DSMor.mem_parity_zero_toSuper _ x) u

section Mode

variable {J : Type*} [Finite J] {b : Module.Basis J ℂ F} {δ : J → ℕ} {c₀ : ℂ} {j₀ : J}
  {lam : Fin (n + 2) → ℂ} (H : (weylInduced n k hk hz).Weights b δ c₀ j₀ lam)
  {p : Fin (n + 2) → ℂ} (hp : ∀ t, ∑ a, theta t a * p a = lam t)
  (hX : TensorVA.ParityCompatible
    (fockExt (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) p))
  (hgX : TensorVA.TensorGradingHyp
    (fockExt (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) p) G.alg)

include H hp in
/-- **The Miura map intertwines the products** of the closed vectors with the closed states of ghost
number zero of the complex of `V^k ⊗ P`. -/
theorem weylMiura_mode {a : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] P}
    (ha : (G.data k hk).Q 0 a = 0) (hGa : (G.data k hk).Gh a = 0) (m : ℤ)
    {y y' : G.weylClosed k hk hz} (h : y'.1 = mode ((G.weylCplx k hk hz).Y
      ((weylInduced n k hk hz).ι.rTensor P a)) m y.1) :
    (LinearMap.inr ℂ (FockN (n + 2)) (FockN (n + 2))).rTensor P
        (G.weylMiura k hk hz (b.coord j₀) y') =
      mode ((TensorVA.tensorSVA (fockExt (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) p)
        G.alg hX G.compatible hgX).Y
          ((LinearMap.inl ℂ (FockN (n + 2)) (FockN (n + 2))).rTensor P (G.miura k hk a))) m
            ((LinearMap.inr ℂ (FockN (n + 2)) (FockN (n + 2))).rTensor P
              (G.weylMiura k hk hz (b.coord j₀) y)) := by
  have h1 := H.closedMiura_mode G.alg (dsSVA_compatible n k hk) (weylSVA_compatible k hk hz)
    G.compatible (G.gradingHyp k hk) (G.weylHyp k hk hz) G.translation 1 G.J G.J_even G.J_J G.even
    (dsData_free n k hk) (coset_kappa_ne' n k hk) p hp hX hgX ha hGa m y
  refine Eq.trans ?_ h1
  exact congrArg (fun y => (LinearMap.inr ℂ (FockN (n + 2)) (FockN (n + 2))).rTensor P
    (G.weylMiura k hk hz (b.coord j₀) y)) (Subtype.ext h)

end Mode

end SecondFactor

theorem fockExt_natSupported {N : ℕ} (α : ℂ) (hα : α + 1 ≠ 0) (p : Fin N → ℂ) :
    DSMor.NatSupported (fockExt α hα p).grading :=
  (fockGraded α hα p).extension_natSupported fun _ hd => gradingZN_of_neg hd

/-! ## §2  The diagonal currents -/

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ)
  {F : Type*} [AddCommGroup F] [Module ℂ F] (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F)

/-- **The diagonal currents** on `V^k(F) ⊗ M_w`, at the level `k + 1`. -/
def flowWeylDiag : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) (k + 1)
    ((0 : WeylModule (slD n).invariant k σ) ⊗ₜ[ℂ] (0 : V)) :=
  (weylSmooth (slD n).invariant (k := k) σ).currents.tensor (flowCur C hi w)

/-- **The multiplicity space** of the weight `μ` in `V^k(F) ⊗ M_w`: the highest weight vectors of
weight `μ` of the diagonal currents. -/
abbrev weylMultiplicity (μ : Fin (n + 2) → ℤ) :
    Submodule ℂ (WeylModule (slD n).invariant k σ ⊗[ℂ] V) :=
  highest (flowWeylDiag C hi w k σ) μ

/-- The inclusion of `V^k(F) ⊗ M_w` in the tensor product of `V^k(F)` with the extension. -/
abbrev weylVec : WeylModule (slD n).invariant k σ ⊗[ℂ] V →ₗ[ℂ]
    WeylModule (slD n).invariant k σ ⊗[ℂ] (V × V) := (LinearMap.inr ℂ V V).lTensor _

variable {σ}

theorem flowWeylDiag_tmul (m : ℤ) (x : sl (Fin (n + 2)) ℂ) (u : WeylModule (slD n).invariant k σ)
    (y : V) : (flowWeylDiag C hi w k σ).op m x (u ⊗ₜ[ℂ] y) =
      (weylSmooth (slD n).invariant (k := k) σ).op m x u ⊗ₜ[ℂ] y +
        u ⊗ₜ[ℂ] (flowCur C hi w).op m x y := rfl

theorem weylDiag_weylVec (m : ℤ) (x : sl (Fin (n + 2)) ℂ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    ((modFactor C hi w).weylDiag k σ).op m x (weylVec k σ u) =
      weylVec k σ ((flowWeylDiag C hi w k σ).op m x u) :=
  tensor_op_lTensor (weylSmooth (slD n).invariant (k := k) σ).currents (flowCur C hi w)
    (modFactor C hi w).currents (LinearMap.inr ℂ V V)
    (fun m x y => inr_currents C hi w m x y) m x u

theorem weylVec_mem {u : WeylModule (slD n).invariant k σ ⊗[ℂ] V}
    (hu : u ∈ upper (flowWeylDiag C hi w k σ)) :
    weylVec k σ u ∈ upper ((modFactor C hi w).weylDiag k σ) := fun r s hrs m hm =>
  (weylDiag_weylVec C hi w k m (proj (unit (r, s))) u).trans
    ((congrArg (weylVec k σ) (hu r s hrs m hm)).trans (map_zero _))

/-! ## §3  The action of the coset -/

variable (hk : k + (slD n).h ≠ 0) [FiniteDimensional ℂ F] {z : ℂ}
  (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-- **The action of `V^k ⊗ W` on `V^k(F) ⊗ M_w`**, `a₍ₘ₎u`: the tensor product of the action of
`V^k` on the Weyl module and that of `W` on `M_w` (`weylCosetAct_tmul`). -/
def weylCosetAct (a : Vacuum (slD n) k ⊗[ℂ] V) (m : ℤ) :
    End ℂ (WeylModule (slD n).invariant k σ ⊗[ℂ] V) :=
  (LinearMap.snd ℂ V V).lTensor _ ∘ₗ (modFactor C hi w).weylAct k hk hz (inAlg k a) m ∘ₗ
    weylVec k σ

theorem weylVec_weylCosetAct (a : Vacuum (slD n) k ⊗[ℂ] V) (m : ℤ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    weylVec k σ (weylCosetAct C hi w k hk hz a m u) =
      (modFactor C hi w).weylAct k hk hz (inAlg k a) m (weylVec k σ u) := by
  refine eq_inr_of_fst ?_
  have h1 := (modFactor C hi w).weylAct_map (baseFactor C) k hk hz (LinearMap.fst ℂ V V)
    (fun _ _ _ => rfl) (inAlg k a) m (weylVec k σ u)
  have h2 : (LinearMap.fst ℂ V V).lTensor (WeylModule (slD n).invariant k σ) (weylVec k σ u) = 0 :=
    fst_inr_lTensor u
  exact h1.trans ((congrArg _ h2).trans (map_zero _))

/-- **The action on pure tensors**: `(x ⊗ y)₍ₘ₎(u ⊗ y') = ∑_j x₍₋ⱼ₋₁₎u ⊗ y₍ₘ₊ⱼ₎y'`, with the action
of `V^k` on the Weyl module and that of `W` on `M_w`. -/
theorem weylCosetAct_tmul (x : Vacuum (slD n) k) (y : V) (m : ℤ)
    (u : WeylModule (slD n).invariant k σ) (y' : V) :
    weylCosetAct C hi w k hk hz (x ⊗ₜ[ℂ] y) m (u ⊗ₜ[ℂ] y') =
      ∑ᶠ j : ℤ, mode ((weylMod n k hk σ).YM x) (-j - 1) u ⊗ₜ[ℂ]
        mode ((flowModule C hi w).YM y) (m + j) y' := by
  have h1 := (modFactor C hi w).weylAct_tmul k hk hz x (y, (0 : V)) m u ((0 : V), y')
  have h2 := (((LinearMap.snd ℂ V V).lTensor
    (WeylModule (slD n).invariant k σ)).toAddMonoidHom.map_finsum
    (f := fun j : ℤ => mode ((weylMod n k hk σ).YM x) (-j - 1) u ⊗ₜ[ℂ]
      mode ((modFactor C hi w).alg.Y (y, (0 : V))) (m + j) ((0 : V), y')) ?_)
  · refine (congrArg ((LinearMap.snd ℂ V V).lTensor _) h1).trans (h2.trans ?_)
    refine finsum_congr fun j => ?_
    exact congrArg (mode ((weylMod n k hk σ).YM x) (-j - 1) u ⊗ₜ[ℂ] ·)
      (congrArg Prod.snd ((flowGraded C hi w).extension_mode_inl y ((0 : V), y') (m + j)))
  · obtain ⟨K, hK⟩ := (weylMod n k hk σ).truncation x u
    obtain ⟨K', hK'⟩ := (modFactor C hi w).alg.regularity (y, (0 : V)) ((0 : V), y')
    refine (Set.finite_Ico (-K) (K' - m)).subset fun j hj => ?_
    rw [Function.mem_support] at hj
    rw [Set.mem_Ico]
    by_contra hcon
    refine hj ?_
    by_cases h4 : K ≤ -j - 1
    · rw [hK _ h4, TensorProduct.zero_tmul]
    · rw [hK' (m + j) (by omega), TensorProduct.tmul_zero]

/-- **The coset commutes with the diagonal currents** on `V^k(F) ⊗ M_w`. -/
theorem op_weylCosetAct {a : Vacuum (slD n) k ⊗[ℂ] V} (ha : a ∈ ((baseFactor C).diag k).invariants)
    (j : ℤ) (x : sl (Fin (n + 2)) ℂ) (m : ℤ) (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    (flowWeylDiag C hi w k σ).op j x (weylCosetAct C hi w k hk hz a m u) =
      weylCosetAct C hi w k hk hz a m ((flowWeylDiag C hi w k σ).op j x u) := by
  refine inr_lTensor_injective ?_
  have h1 := (modFactor C hi w).op_weylAct k hk hz (inAlg_mem_invariants C hi w k ha) j x m
    (weylVec k σ u)
  have h2 := (weylDiag_weylVec C hi w k j x (weylCosetAct C hi w k hk hz a m u)).symm.trans
    (congrArg (((modFactor C hi w).weylDiag k σ).op j x)
      (weylVec_weylCosetAct C hi w k hk hz a m u))
  have h3 := (weylVec_weylCosetAct C hi w k hk hz a m ((flowWeylDiag C hi w k σ).op j x u)).trans
    (congrArg ((modFactor C hi w).weylAct k hk hz (inAlg k a) m)
      (weylDiag_weylVec C hi w k j x u).symm)
  exact h2.trans (h1.trans h3.symm)

/-- **The multiplicity spaces are stable under the coset.** -/
theorem weylCosetAct_mem {a : Vacuum (slD n) k ⊗[ℂ] V}
    (ha : a ∈ ((baseFactor C).diag k).invariants) (m : ℤ) {μ : Fin (n + 2) → ℤ}
    {u : WeylModule (slD n).invariant k σ ⊗[ℂ] V} (hu : u ∈ weylMultiplicity C hi w k σ μ) :
    weylCosetAct C hi w k hk hz a m u ∈ weylMultiplicity C hi w k σ μ :=
  map_mem_highest (fun j x u => op_weylCosetAct C hi w k hk hz ha j x m u) hu

/-! ## §4  The Miura image -/

/-- A vector killed by the nonnegative modes of the diagonal currents of the strictly upper
triangular matrices, as a closed vector of the complex. -/
def weylCloseVec : upper (flowWeylDiag C hi w k σ) →ₗ[ℂ] (modFactor C hi w).weylClosed k hk hz :=
  LinearMap.codRestrict _ ((SecondFactor.weylEmb (V × V) k σ ∘ₗ weylVec k σ).comp
    (upper (flowWeylDiag C hi w k σ)).subtype)
      fun u => (modFactor C hi w).weylEmb_mem k hk hz (weylVec_mem C hi w k u.2)

/-- **The Miura image of a vector of `V^k(F) ⊗ M_w`**, for a linear form on `F`, in the bosons at
the level `k + N` tensored with `M_w`. -/
def weylImage (ε : F →ₗ[ℂ] ℂ) : upper (flowWeylDiag C hi w k σ) →ₗ[ℂ] FockN (n + 2) ⊗[ℂ] V :=
  (LinearMap.snd ℂ V V).lTensor _ ∘ₗ (modFactor C hi w).weylMiura k hk hz ε ∘ₗ
    weylCloseVec C hi w k hk hz

theorem weylCloseVec_snd (u : upper (flowWeylDiag C hi w k σ)) :
    (weylCloseVec C hi w k hk hz u).1 = (LinearMap.inr ℂ V V ∘ₗ LinearMap.snd ℂ V V).lTensor _
      (weylCloseVec C hi w k hk hz u).1 :=
  insertMid_inr_snd (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) (ghM n).V V
    (ghM n).W.vacuum u.1

/-- The Miura image, in the bosons tensored with the extension, has no component along the
algebra. -/
theorem inr_weylImage (ε : F →ₗ[ℂ] ℂ) (u : upper (flowWeylDiag C hi w k σ)) :
    (LinearMap.inr ℂ V V).lTensor _ (weylImage C hi w k hk hz ε u) =
      (modFactor C hi w).weylMiura k hk hz ε (weylCloseVec C hi w k hk hz u) :=
  (LinearMap.lTensor_comp_apply (FockN (n + 2)) (LinearMap.inr ℂ V V) (LinearMap.snd ℂ V V)
    ((modFactor C hi w).weylMiura k hk hz ε (weylCloseVec C hi w k hk hz u))).symm.trans
  ((weylInduced n k hk hz).closedMiura_map (modFactor C hi w).alg
    (dsSVA_compatible n k hk) (weylSVA_compatible k hk hz) (modFactor C hi w).compatible
    ((modFactor C hi w).gradingHyp k hk) ((modFactor C hi w).weylHyp k hk hz)
    (modFactor C hi w).translation 1 (modFactor C hi w).J (modFactor C hi w).J_even
    (modFactor C hi w).J_J (dsData_free n k hk) ε (LinearMap.inr ℂ V V ∘ₗ LinearMap.snd ℂ V V)
    (fun r s m y => by
      rw [(modFactor C hi w).J_mode]
      exact inr_currents C hi w m (proj (unit (r, s))) y.2)
    (weylCloseVec C hi w k hk hz u) (weylCloseVec C hi w k hk hz u)
    (weylCloseVec_snd C hi w k hk hz u)).symm

/-- The Miura image does not see the sum of the bosons. -/
theorem weylImage_centred (ε : F →ₗ[ℂ] ℂ) (u : upper (flowWeylDiag C hi w k σ)) (l : ℕ) :
    (sumDerivN (n + 2) l : FockN (n + 2) →ₗ[ℂ] FockN (n + 2)).rTensor V
      (weylImage C hi w k hk hz ε u) = 0 := by
  have h1 := (weylInduced n k hk hz).closedMiura_centred (B := V × V) (modFactor C hi w).alg
    (dsSVA_compatible n k hk) (weylSVA_compatible k hk hz) (modFactor C hi w).compatible
    ((modFactor C hi w).gradingHyp k hk) ((modFactor C hi w).weylHyp k hk hz)
    (modFactor C hi w).translation 1 (modFactor C hi w).J (modFactor C hi w).J_even
    (modFactor C hi w).J_J (dsData_free n k hk) ε (weylCloseVec C hi w k hk hz u) l
  exact (lTensor_rTensor_apply (sumDerivN (n + 2) l : FockN (n + 2) →ₗ[ℂ] FockN (n + 2))
    (LinearMap.snd ℂ V V) ((modFactor C hi w).weylMiura k hk hz ε
      (weylCloseVec C hi w k hk hz u))).symm.trans
    ((congrArg ((LinearMap.snd ℂ V V).lTensor (FockN (n + 2))) h1).trans (map_zero _))

section Weights

variable {J : Type*} [Finite J] {b : Module.Basis J ℂ F} {δ : J → ℕ} {c₀ : ℂ} {j₀ : J}
  {lam : Fin (n + 2) → ℂ} (H : (weylInduced n k hk hz).Weights b δ c₀ j₀ lam)
  {p : Fin (n + 2) → ℂ} (hp : ∀ t, ∑ a, theta t a * p a = lam t)

/-- An eigenvector of a nonnegative mode of a diagonal Cartan current is an eigenvector of the mode
of the hatted current of the complex. -/
theorem weylCloseVec_smul {u : upper (flowWeylDiag C hi w k σ)} {t : Fin (n + 2)} {m : ℤ}
    (hm : 0 ≤ m) {c : ℂ} (hu : (flowWeylDiag C hi w k σ).op m (axis t) u.1 = c • u.1) :
    mode (((modFactor C hi w).weylCplx k hk hz).Y (((modFactor C hi w).weylTen k hk hz).Jhat t t))
        m (weylCloseVec C hi w k hk hz u).1 = c • (weylCloseVec C hi w k hk hz u).1 := by
  have e1 := (modFactor C hi w).Jhat_weylEmb k hk hz t t hm (weylVec k σ u.1)
  have e2 := (weylDiag_weylVec C hi w k m (proj (unit (t, t))) u.1).trans
    (smul_of_eq (weylVec k σ) hu)
  exact e1.trans (smul_of_eq (SecondFactor.weylEmb (V × V) k σ) e2)

include H hp in
/-- **The Miura image intertwines the nonnegative modes of the diagonal Cartan currents**, on their
eigenvectors. -/
theorem weylImage_axis {u : upper (flowWeylDiag C hi w k σ)} {t : Fin (n + 2)} {m : ℤ} (hm : 0 ≤ m)
    {c : ℂ} (hu : (flowWeylDiag C hi w k σ).op m (axis t) u.1 = c • u.1) :
    dgOp (k + ((n + 2 : ℕ) : ℂ)) (flowCur C hi w) t m (weylImage C hi w k hk hz (b.coord j₀) u) +
        (if m = 0 then lam t else 0) • weylImage C hi w k hk hz (b.coord j₀) u =
      c • weylImage C hi w k hk hz (b.coord j₀) u := by
  have h1 := H.closedMiura_Jhat (modFactor C hi w).alg (dsSVA_compatible n k hk)
    (weylSVA_compatible k hk hz) (modFactor C hi w).compatible ((modFactor C hi w).gradingHyp k hk)
    ((modFactor C hi w).weylHyp k hk hz) (modFactor C hi w).translation 1 (modFactor C hi w).J
    (modFactor C hi w).J_even (modFactor C hi w).J_J (modFactor C hi w).even (dsData_free n k hk)
    (coset_kappa_ne' n k hk) p hp t m (weylCloseVec C hi w k hk hz u)
    (c • weylCloseVec C hi w k hk hz u) (weylCloseVec_smul C hi w k hk hz hm hu).symm
  have h2 : Data.Induced.diagTenX (ℓ := k) (modFactor C hi w).alg (modFactor C hi w).J lam t m
      ((modFactor C hi w).weylMiura k hk hz (b.coord j₀) (weylCloseVec C hi w k hk hz u)) =
        dgOp (k + ((n + 2 : ℕ) : ℂ)) (modFactor C hi w).currents t m
          ((modFactor C hi w).weylMiura k hk hz (b.coord j₀) (weylCloseVec C hi w k hk hz u)) +
        (if m = 0 then lam t else 0) •
          (modFactor C hi w).weylMiura k hk hz (b.coord j₀) (weylCloseVec C hi w k hk hz u) :=
    add_smul_one_apply ((modFactor C hi w).diagTen_eq_dgOp k t m) _ _
  exact snd_eigen (dgOp_snd C hi w (k + ((n + 2 : ℕ) : ℂ)) t m _)
    ((map_smul ((modFactor C hi w).weylMiura k hk hz (b.coord j₀)) c _).symm.trans (h1.trans h2))

/-- The product with a vector of the coset, in the complex. -/
theorem weylCloseVec_cosetAct {a : Vacuum (slD n) k ⊗[ℂ] V} (m : ℤ)
    {u u' : upper (flowWeylDiag C hi w k σ)} (hu' : u'.1 = weylCosetAct C hi w k hk hz a m u.1) :
    (weylCloseVec C hi w k hk hz u').1 = mode (((modFactor C hi w).weylCplx k hk hz).Y
      ((weylInduced n k hk hz).ι.rTensor (V × V) (SecondFactor.emb (V × V) k (inAlg k a)))) m
        (weylCloseVec C hi w k hk hz u).1 := by
  have h1 := congrArg (weylVec k σ) hu'
  have h2 := h1.trans (weylVec_weylCosetAct C hi w k hk hz a m u.1)
  exact (congrArg (SecondFactor.weylEmb (V × V) k σ) h2).trans
    ((modFactor C hi w).weylEmb_weylAct k hk hz (inAlg k a) m (weylVec k σ u.1))

variable {α : ℂ} (hα : α + 1 ≠ 0)
  (hrel : (α + 1) * (k + ((n + 2 : ℕ) : ℂ) + 1) = k + ((n + 2 : ℕ) : ℂ))
  (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0) {ξ : Fin (n + 2) → ℤ} {v : V}
  (hv : Extremal W B (ξ - w) v) {p' : Fin (n + 2) → ℂ}
  (hp' : ∀ θ : Fin (n + 2) → ℂ, ∑ a, θ a = 0 → ∑ a, θ a * p' a =
    ∑ a, θ a * relMomentum α ξ a + (k + ((n + 2 : ℕ) : ℂ) + 1)⁻¹ * ∑ a, θ a * p a)

include H hp hrel hk1 hv hp' in
/-- **The Miura image of a product with a vector of the coset**: if the Miura image of `u` is the
value of a polynomial `Q` at the relative bosons, on `1 ⊗ v`, and `a` is a vector of the coset with
the polynomial `P`, then the Miura image of `a₍ₘ₎u` is the value of `P₍ₘ₎Q`, for the action of the
bosons at the level `α + 1 = (k + N)/(k + N + 1)` on the Fock module of the momentum `p'`. -/
theorem weylImage_cosetAct {a : Vacuum (slD n) k ⊗[ℂ] V}
    (ha : a ∈ ((baseFactor C).diag k).invariants)
    {P : FockN (n + 2)} (hP : P ∈ centred (n + 2))
    (hPa : relOp (k + ((n + 2 : ℕ) : ℂ)) B P (1 ⊗ₜ[ℂ] W.vacuum) =
      (baseFactor C).miura k hk (SecondFactor.emb V k a)) (m : ℤ)
    (u u' : upper (flowWeylDiag C hi w k σ)) (hu' : u'.1 = weylCosetAct C hi w k hk hz a m u.1)
    {Q : FockN (n + 2)} (hQ : relOp (k + ((n + 2 : ℕ) : ℂ)) B Q (1 ⊗ₜ[ℂ] v) =
      weylImage C hi w k hk hz (b.coord j₀) u) :
    weylImage C hi w k hk hz (b.coord j₀) u' =
      relOp (k + ((n + 2 : ℕ) : ℂ)) B (mode ((fock α hα p').YM P) m Q) (1 ⊗ₜ[ℂ] v) := by
  have hX : TensorVA.ParityCompatible
      (fockExt (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) p) :=
    DSMor.parityCompatible_toSuper _
  have hgX : TensorVA.TensorGradingHyp
      (fockExt (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) p) (modFactor C hi w).alg :=
    DSMor.tensorGradingHyp_of_natSupported _ _
      (fockExt_natSupported (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) p)
      (modFactor C hi w).supported
  -- the product in the complex
  have h2 := weylCloseVec_cosetAct C hi w k hk hz m hu'
  have h3 := (modFactor C hi w).weylMiura_mode k hk hz H hp hX hgX
    ((modFactor C hi w).emb_closed k hk (inAlg_mem C hi w k ha))
    ((modFactor C hi w).Gh_emb k hk (inAlg k a)) m h2
  -- the Miura images of the factors
  have hac : a ∈ (baseFactor C).closedVec k := fun _ _ _ j hj => ha j hj _
  have h4 : (modFactor C hi w).miura k hk (SecondFactor.emb (V × V) k (inAlg k a)) =
      (LinearMap.inl ℂ V V).lTensor _
        (relOp (k + ((n + 2 : ℕ) : ℂ)) B P (1 ⊗ₜ[ℂ] W.vacuum)) :=
    (congrArg ((modFactor C hi w).miura k hk)
      (SecondFactor.emb_lTensor (LinearMap.inl ℂ V V) k a)).trans
      (((baseFactor C).miura_map (modFactor C hi w) (LinearMap.inl ℂ V V)
        (fun m x y => inl_currents C hi w m x y) k hk ((baseFactor C).emb_closed k hk hac)).trans
        (congrArg ((LinearMap.inl ℂ V V).lTensor (FockN (n + 2))) hPa.symm))
  have h5 : (modFactor C hi w).weylMiura k hk hz (b.coord j₀) (weylCloseVec C hi w k hk hz u) =
      (LinearMap.inr ℂ V V).lTensor _ (relOp (k + ((n + 2 : ℕ) : ℂ)) B Q (1 ⊗ₜ[ℂ] v)) :=
    (inr_weylImage C hi w k hk hz (b.coord j₀) u).symm.trans
      (congrArg ((LinearMap.inr ℂ V V).lTensor (FockN (n + 2))) hQ.symm)
  have h6 := ext_fock_mode_fock C hi w (k + ((n + 2 : ℕ) : ℂ)) (coset_kappa_ne' n k hk) p hX
    (modFactor C hi w).compatible hgX hα hrel (coset_kappa_ne n k hk) hk1 (sub_add_cancel ξ w) hv
    hp' (mem_centred.mp hP) m Q
  have h7 := congrArg₂ (fun X Z => mode ((TensorVA.tensorSVA
      (fockExt (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) p) (modFactor C hi w).alg
        hX (modFactor C hi w).compatible hgX).Y
          ((LinearMap.inl ℂ (FockN (n + 2)) (FockN (n + 2))).rTensor (V × V) X)) m
            ((LinearMap.inr ℂ (FockN (n + 2)) (FockN (n + 2))).rTensor (V × V) Z)) h4 h5
  refine inr_lTensor_injective (inr_rTensor_injective ?_)
  exact (congrArg ((LinearMap.inr ℂ (FockN (n + 2)) (FockN (n + 2))).rTensor (V × V))
    (inr_weylImage C hi w k hk hz (b.coord j₀) u')).trans (h3.trans (h7.trans h6))

end Weights

end

end VOA.DSSln
