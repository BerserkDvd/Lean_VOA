/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetWeylComplex
import VOA.Examples.TypeACosetEnergy

/-!
# The action of `V^k ⊗ P` on `V^k(F) ⊗ P`

Let `V^k(F)` be a Weyl module of `𝔰𝔩_N` and `P` an even vertex algebra with currents of `𝔰𝔩_N` at
level one (`SecondFactor`).  The vertex algebra `V^k(𝔰𝔩_N) ⊗ P` acts on `V^k(F) ⊗ P` by the products

  `(x ⊗ y)₍ₘ₎(u ⊗ y') = ∑_j x₍₋ⱼ₋₁₎u ⊗ y₍ₘ₊ⱼ₎y'`

(`SecondFactor.weylAct`, `SecondFactor.weylAct_tmul`).  They are products in the tensor product of
the square-zero extension of `V^k(𝔰𝔩_N)` by `V^k(F)` with `P`.

* The vectors of `V^k ⊗ P` killed by the nonnegative modes of the diagonal currents commute with the
  diagonal currents on `V^k(F) ⊗ P` (`SecondFactor.op_weylAct`).
* The embedding of `V^k(F) ⊗ P` in the complex of `Examples.TypeACosetWeylComplex` intertwines the
  action with the products of the complex (`SecondFactor.weylEmb_weylAct`).

## Main declarations

* `SecondFactor.weylAmb`, `SecondFactor.weylAmbDiag`, `SecondFactor.weylAmbDiag_realized`.
* **`SecondFactor.weylAct`**, `weylIn_weylAct`, `weylAct_tmul`, **`op_weylAct`**, `weylEmb_weylAct`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl WeakModule
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §1  General facts -/

section General

variable {A B C D X Z : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Z] [Module ℂ Z]

/-- Products of states and vectors that are given by tensors, from the pure tensors. -/
theorem mode_mem_of_tmul (U : SuperVertexAlgebra Z) (f : A ⊗[ℂ] B →ₗ[ℂ] Z) (g : C ⊗[ℂ] D →ₗ[ℂ] Z)
    (S : Submodule ℂ Z) (m : ℤ)
    (h : ∀ x y u v, mode (U.Y (f (x ⊗ₜ y))) m (g (u ⊗ₜ v)) ∈ S) (a : A ⊗[ℂ] B) (u : C ⊗[ℂ] D) :
    mode (U.Y (f a)) m (g u) ∈ S := by
  induction a with
  | add a a' ha ha' =>
    rw [map_add, map_add, mode_add, LinearMap.add_apply]
    exact S.add_mem ha ha'
  | tmul x y =>
    induction u with
    | add u v hu hv =>
      rw [map_add, map_add]
      exact S.add_mem hu hv
    | tmul u v => exact h x y u v

theorem section_apply (ι : X →ₗ[ℂ] Z) (π : Z →ₗ[ℂ] X) (h : ∀ u, π (ι u) = u) {z : Z}
    (hz : z ∈ LinearMap.range ι) : ι (π z) = z := by
  obtain ⟨t, rfl⟩ := hz
  rw [h]

theorem retract_apply (ι : X →ₗ[ℂ] Z) (π : Z →ₗ[ℂ] X) (h : ∀ u, π (ι u) = u) {z : Z} {t : X}
      (hz : z = ι t) : π z = t := by rw [hz, h]

/-- The diagonal currents of a tensor product are the modes of their fields. -/
theorem tensor_realized_of_even {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
    [Module ℂ M'] {c l : ℂ} (U : SuperVertexAlgebra M) (L : SuperVertexAlgebra M')
    (hU : TensorVA.ParityCompatible U) (hL : TensorVA.ParityCompatible L)
    (hg : TensorVA.TensorGradingHyp U L) (A : VacuumCurrents κ c U.vacuum)
    (D : VacuumCurrents κ l L.vacuum) (hLev : ∀ y, y ∈ L.parity 0) (hA : Realized U A)
    (hD : Realized L D) :
    Realized (TensorVA.tensorSVA U L hU hL hg)
      (A.tensor D : VacuumCurrents κ (c + l) (TensorVA.tensorSVA U L hU hL hg).vacuum) := by
  intro m x
  apply TensorProduct.ext'
  intro a b
  have e : (A.tensor D).op (-1) x (TensorVA.tensorSVA U L hU hL hg).vacuum =
      A.op (-1) x U.vacuum ⊗ₜ[ℂ] L.vacuum + U.vacuum ⊗ₜ[ℂ] D.op (-1) x L.vacuum := rfl
  have h1 : mode (U.Y (A.op (-1) x U.vacuum)) m a = A.op m x a :=
    LinearMap.congr_fun (hA m x) a
  have h2 : mode (L.Y (D.op (-1) x L.vacuum)) m b = D.op m x b :=
    LinearMap.congr_fun (hD m x) b
  rw [e, map_add, mode_add, LinearMap.add_apply, TensorVA.mode_left_tmul,
    mode_right_tmul_even' _ _ hU hL hg (hLev _), h1, h2]
  rfl

/-- **The modes of a state killed by the nonnegative modes of the currents commute with the
currents.** -/
theorem op_mode_of_invariant {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℂ}
    {U : SuperVertexAlgebra M} (H : TranslationCovariant U) (he : ∀ x, x ∈ U.parity 0)
    (A : VacuumCurrents κ c U.vacuum) (hA : Realized U A) {a : M} (ha : a ∈ A.invariants) (j : ℤ)
    (x : 𝔤) (m : ℤ) (z : M) :
    A.op j x (mode (U.Y a) m z) = mode (U.Y a) m (A.op j x z) := by
  have hr : ∀ (i : ℤ) (y : M), mode (U.Y (A.op (-1) x U.vacuum)) i y = A.op i x y := fun i y =>
    LinearMap.congr_fun (hA i x) y
  have h := NPCalc.comm_apply H (he (A.op (-1) x U.vacuum)) (he a) 0
    (fun i _ => by rw [hr]; exact ha i (Int.natCast_nonneg i) x) j m z
  rwa [Finset.sum_range_zero, add_zero, koszul_zero_left, one_smul, hr, hr] at h

end General

namespace SecondFactor

variable {n : ℕ} {P : Type*} [AddCommGroup P] [Module ℂ P] (G : SecondFactor n P)
  (k : ℂ) (hk : k + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} [FiniteDimensional ℂ F] {z : ℂ}
  (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-! ## §2  The extension tensored with the second factor -/

theorem weylAmbHyp : TensorVA.TensorGradingHyp (weylExt k hk hz) G.alg :=
  DSMor.tensorGradingHyp_of_natSupported _ _ (weylExt_supported k hk hz) G.supported

/-- The tensor product of the extension of `V^k(𝔰𝔩_N)` by the Weyl module with `P`. -/
abbrev weylAmb : SuperVertexAlgebra
    ((Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] P) :=
  TensorVA.tensorSVA (weylExt k hk hz) G.alg (DSMor.parityCompatible_toSuper _) G.compatible
    (G.weylAmbHyp k hk hz)

/-- The currents of the extension of `V^k(𝔰𝔩_N)` by the Weyl module. -/
def weylExtCur : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) k (weylExt k hk hz).vacuum :=
  (universal (slD n) k).onExtension (fun m x => cur_realized n k hk x m) (weylGraded (slD n) hk hz)

theorem weylExtCur_op (m : ℤ) (x : sl (Fin (n + 2)) ℂ)
    (u : Vacuum (slD n) k × WeylModule (slD n).invariant k σ) :
    (weylExtCur k hk hz).op m x u =
      ((universal (slD n) k).op m x u.1, (weylSmooth (slD n).invariant (k := k) σ).op m x u.2) :=
  Prod.ext rfl (LinearMap.congr_fun (weylMod_cur n k hk x m) u.2)

theorem weylExtCur_state (x : sl (Fin (n + 2)) ℂ) :
    (weylExtCur k hk hz).op (-1) x (weylExt k hk hz).vacuum = (cur n k x, 0) :=
  (weylExtCur_op k hk hz (-1) x (weylExt k hk hz).vacuum).trans (Prod.ext rfl (map_zero _))

theorem weylExtCur_realized : Realized (weylExt k hk hz) (weylExtCur k hk hz) := by
  intro m x
  refine LinearMap.ext fun u => ?_
  have h1 := congrArg (fun a => mode ((weylExt k hk hz).Y a) m u) (weylExtCur_state k hk hz x)
  have h2 := weylExtCur_op k hk hz m x u
  have h3 := (weylGraded (slD n) hk hz).extension_mode_inl (cur n k x) u m
  have h4 := LinearMap.congr_fun (cur_realized n k hk x m) u.1
  have h5 := LinearMap.congr_fun (weylMod_cur n k hk x m) u.2
  exact h1.trans (h3.trans ((Prod.ext h4 h5).trans h2.symm))

/-- **The diagonal currents** of the extension tensored with `P`. -/
abbrev weylAmbDiag : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) (k + 1)
    ((weylExt k hk hz).vacuum ⊗ₜ[ℂ] G.alg.vacuum) := (weylExtCur k hk hz).tensor G.currents

theorem weylAmbDiag_realized : Realized (G.weylAmb k hk hz) (G.weylAmbDiag k hk hz) :=
  tensor_realized_of_even (weylExt k hk hz) G.alg _ _ _ (weylExtCur k hk hz) G.currents G.even
    (weylExtCur_realized k hk hz) G.real

/-- The inclusion of `V^k ⊗ P` in the extension tensored with `P`. -/
abbrev algIn (P : Type*) [AddCommGroup P] [Module ℂ P] (k : ℂ)
    (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) : Vacuum (slD n) k ⊗[ℂ] P →ₗ[ℂ]
      (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] P :=
  (LinearMap.inl ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P

theorem weylAmbDiag_weylIn (m : ℤ) (x : sl (Fin (n + 2)) ℂ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    (G.weylAmbDiag k hk hz).op m x (weylIn P k σ u) =
      weylIn P k σ ((G.weylDiag k σ).op m x u) := by
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u y =>
    have h1 : (weylExtCur k hk hz).op m x ((0 : Vacuum (slD n) k), u) =
        (0, (weylSmooth (slD n).invariant (k := k) σ).op m x u) :=
      (weylExtCur_op k hk hz m x _).trans (Prod.ext (map_zero _) rfl)
    have h3 : weylIn P k σ ((G.weylDiag k σ).op m x (u ⊗ₜ[ℂ] y)) =
        ((0 : Vacuum (slD n) k), (weylSmooth (slD n).invariant (k := k) σ).op m x u) ⊗ₜ[ℂ] y +
            ((0 : Vacuum (slD n) k), u) ⊗ₜ[ℂ] G.currents.op m x y :=
      LinearMap.map_add (weylIn P k σ) _ _
    exact (tmul_add_congr (x := ((0 : Vacuum (slD n) k), u)) (y := y) h1 rfl).trans h3.symm

theorem weylAmbDiag_algIn (m : ℤ) (x : sl (Fin (n + 2)) ℂ) (u : Vacuum (slD n) k ⊗[ℂ] P) :
    (G.weylAmbDiag k hk hz).op m x (algIn P k σ u) = algIn P k σ ((G.diag k).op m x u) := by
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u y =>
    have h1 : (weylExtCur k hk hz).op m x (u, (0 : WeylModule (slD n).invariant k σ)) =
        ((universal (slD n) k).op m x u, 0) :=
      (weylExtCur_op k hk hz m x _).trans (Prod.ext rfl (map_zero _))
    have h3 : algIn P k σ ((G.diag k).op m x (u ⊗ₜ[ℂ] y)) =
        ((universal (slD n) k).op m x u, (0 : WeylModule (slD n).invariant k σ)) ⊗ₜ[ℂ] y +
            (u, (0 : WeylModule (slD n).invariant k σ)) ⊗ₜ[ℂ] G.currents.op m x y :=
      LinearMap.map_add (algIn P k σ) _ _
    exact (tmul_add_congr (x := (u, (0 : WeylModule (slD n).invariant k σ))) (y := y) h1 rfl).trans
      h3.symm

/-! ## §3  The action -/

/-- **The action of `V^k ⊗ P` on `V^k(F) ⊗ P`**: the tensor product of the action of `V^k` on the
Weyl module and that of `P` on itself (`weylAct_tmul`). -/
def weylAct (a : Vacuum (slD n) k ⊗[ℂ] P) (m : ℤ) :
    End ℂ (WeylModule (slD n).invariant k σ ⊗[ℂ] P) :=
  (LinearMap.snd ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P ∘ₗ
    mode ((G.weylAmb k hk hz).Y (algIn P k σ a)) m ∘ₗ weylIn P k σ

omit [FiniteDimensional ℂ F] in
theorem snd_weylIn (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    (LinearMap.snd ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P
      (weylIn P k σ u) = u := by
  induction u with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul u y => rfl

/-- The products of the states of `V^k ⊗ P` with the vectors of `V^k(F) ⊗ P`, on pure tensors. -/
theorem mode_algIn_weylIn (x : Vacuum (slD n) k) (y : P) (m : ℤ)
    (u : WeylModule (slD n).invariant k σ) (y' : P) :
    mode ((G.weylAmb k hk hz).Y (algIn P k σ (x ⊗ₜ[ℂ] y))) m (weylIn P k σ (u ⊗ₜ[ℂ] y')) =
      weylIn P k σ (∑ᶠ j : ℤ, mode ((weylMod n k hk σ).YM x) (-j - 1) u ⊗ₜ[ℂ]
        mode (G.alg.Y y) (m + j) y') := by
  have h1 := mode_tmul_of_even (weylExt k hk hz) G.alg (DSMor.parityCompatible_toSuper _)
    G.compatible (G.weylAmbHyp k hk hz) (x, (0 : WeylModule (slD n).invariant k σ)) (G.even y) m
      ((0 : Vacuum (slD n) k), u) y'
  have h2 : ∀ j : ℤ, mode ((weylExt k hk hz).Y (x, (0 : WeylModule (slD n).invariant k σ))) (-j - 1)
      ((0 : Vacuum (slD n) k), u) = (0, mode ((weylMod n k hk σ).YM x) (-j - 1) u) := fun j =>
    ((weylGraded (slD n) hk hz).extension_mode_inl x _ _).trans (Prod.ext (map_zero _) rfl)
  have h3 := ((weylIn P k σ).toAddMonoidHom.map_finsum
    (f := fun j : ℤ => mode ((weylMod n k hk σ).YM x) (-j - 1) u ⊗ₜ[ℂ]
      mode (G.alg.Y y) (m + j) y') ?_)
  · exact h1.trans ((finsum_congr fun j => congrArg (· ⊗ₜ[ℂ] mode (G.alg.Y y) (m + j) y')
      (h2 j)).trans h3.symm)
  · obtain ⟨K, hK⟩ := (weylMod n k hk σ).truncation x u
    obtain ⟨K', hK'⟩ := G.alg.regularity y y'
    refine (Set.finite_Ico (-K) (K' - m)).subset fun j hj => ?_
    rw [Function.mem_support] at hj
    rw [Set.mem_Ico]
    by_contra hcon
    refine hj ?_
    by_cases h4 : K ≤ -j - 1
    · rw [hK _ h4, TensorProduct.zero_tmul]
    · rw [hK' (m + j) (by omega), TensorProduct.tmul_zero]

/-- The products of the states of `V^k ⊗ P` with the vectors of `V^k(F) ⊗ P` are vectors of
`V^k(F) ⊗ P`. -/
theorem mode_mem_weylIn (a : Vacuum (slD n) k ⊗[ℂ] P) (m : ℤ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    mode ((G.weylAmb k hk hz).Y (algIn P k σ a)) m (weylIn P k σ u) ∈
      LinearMap.range (weylIn P k σ) :=
  mode_mem_of_tmul (G.weylAmb k hk hz) (algIn P k σ) (weylIn P k σ)
    (LinearMap.range (weylIn P k σ)) m
    (fun x y u y' => LinearMap.mem_range.mpr ⟨_, (G.mode_algIn_weylIn k hk hz x y m u y').symm⟩) a u

theorem weylIn_weylAct (a : Vacuum (slD n) k ⊗[ℂ] P) (m : ℤ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    weylIn P k σ (G.weylAct k hk hz a m u) =
      mode ((G.weylAmb k hk hz).Y (algIn P k σ a)) m (weylIn P k σ u) :=
  section_apply (weylIn P k σ)
    ((LinearMap.snd ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P)
    (snd_weylIn k) (G.mode_mem_weylIn k hk hz a m u)

/-- **The action on pure tensors**: `(x ⊗ y)₍ₘ₎(u ⊗ y') = ∑_j x₍₋ⱼ₋₁₎u ⊗ y₍ₘ₊ⱼ₎y'`, with the action
of `V^k` on the Weyl module and the products of `P`. -/
theorem weylAct_tmul (x : Vacuum (slD n) k) (y : P) (m : ℤ) (u : WeylModule (slD n).invariant k σ)
    (y' : P) : G.weylAct k hk hz (x ⊗ₜ[ℂ] y) m (u ⊗ₜ[ℂ] y') =
      ∑ᶠ j : ℤ, mode ((weylMod n k hk σ).YM x) (-j - 1) u ⊗ₜ[ℂ] mode (G.alg.Y y) (m + j) y' :=
  retract_apply (weylIn P k σ)
    ((LinearMap.snd ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P)
    (snd_weylIn k) (G.mode_algIn_weylIn k hk hz x y m u y')

omit [FiniteDimensional ℂ F] in
theorem weylIn_injective : Function.Injective (weylIn P k σ) :=
  Function.LeftInverse.injective (snd_weylIn k)

theorem algIn_mem_invariants {a : Vacuum (slD n) k ⊗[ℂ] P} (ha : a ∈ (G.diag k).invariants) :
    algIn P k σ a ∈ (G.weylAmbDiag k hk hz).invariants := fun m hm x =>
  (G.weylAmbDiag_algIn k hk hz m x a).trans ((congrArg (algIn P k σ) (ha m hm x)).trans
    (map_zero _))

/-- The translation of the extension tensored with `P`. -/
def weylAmbTranslation : TranslationCovariant (G.weylAmb k hk hz) :=
  translationCovariant_tensorSVA (weylGraded (slD n) hk hz).extensionTranslation G.translation
    (DSMor.parityCompatible_toSuper _) G.compatible (G.weylAmbHyp k hk hz)

theorem weylAmb_even (z' : (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] P) :
    z' ∈ (G.weylAmb k hk hz).parity 0 :=
  tensor_even _ _ _ _ _ (weylExt_even k hk hz) G.even z'

/-- **The commutant of the diagonal currents commutes with them** on `V^k(F) ⊗ P`. -/
theorem op_weylAct {a : Vacuum (slD n) k ⊗[ℂ] P} (ha : a ∈ (G.diag k).invariants) (j : ℤ)
    (x : sl (Fin (n + 2)) ℂ) (m : ℤ) (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    (G.weylDiag k σ).op j x (G.weylAct k hk hz a m u) =
      G.weylAct k hk hz a m ((G.weylDiag k σ).op j x u) := by
  refine weylIn_injective k ?_
  have h1 := op_mode_of_invariant (G.weylAmbTranslation k hk hz) (G.weylAmb_even k hk hz)
    (G.weylAmbDiag k hk hz) (G.weylAmbDiag_realized k hk hz) (G.algIn_mem_invariants k hk hz ha)
    j x m (weylIn P k σ u)
  have h2 := (G.weylAmbDiag_weylIn k hk hz j x (G.weylAct k hk hz a m u)).symm.trans
    (congrArg ((G.weylAmbDiag k hk hz).op j x) (G.weylIn_weylAct k hk hz a m u))
  have h3 := (G.weylIn_weylAct k hk hz a m ((G.weylDiag k σ).op j x u)).trans
    (congrArg (fun z' => mode ((G.weylAmb k hk hz).Y (algIn P k σ a)) m z')
      (G.weylAmbDiag_weylIn k hk hz j x u).symm)
  exact h2.trans (h1.trans h3.symm)

/-! ## §4  The action in the complex -/

omit [FiniteDimensional ℂ F] in
theorem insertMid_algIn (a : Vacuum (slD n) k ⊗[ℂ] P) :
    insertMid (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) P (ghM n).W.vacuum
      (algIn P k σ a) = ((LinearMap.inl ℂ (Vacuum (slD n) k)
        (WeylModule (slD n).invariant k σ)).rTensor (ghM n).V).rTensor P (emb P k a) := by
  induction a with
  | add a a' ha ha' => simp only [map_add, ha, ha']
  | tmul x y => rfl

/-- **The embedding in the complex intertwines the action** of `V^k ⊗ P` with the products of the
complex. -/
theorem weylEmb_weylAct (a : Vacuum (slD n) k ⊗[ℂ] P) (m : ℤ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] P) :
    weylEmb P k σ (G.weylAct k hk hz a m u) =
      mode ((G.weylCplx k hk hz).Y ((weylInduced n k hk hz).ι.rTensor P (emb P k a))) m
        (weylEmb P k σ u) := by
  have h1 := congrArg (insertMid (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) P
    (ghM n).W.vacuum) (G.weylIn_weylAct k hk hz a m u)
  have h2 := insertMid_mode (weylExt k hk hz) (ghM n).W G.alg (DSMor.parityCompatible_toSuper _)
    (ghM n).compatible (weyl_gradingHyp n k hk hz) (weylSVA_compatible k hk hz) G.compatible
    (G.weylHyp k hk hz) (G.weylAmbHyp k hk hz) (weylExt_even k hk hz) (algIn P k σ a)
    (weylIn P k σ u) m
  exact h1.trans (h2.trans (congrArg (fun a => mode ((G.weylCplx k hk hz).Y a) m
    (weylEmb P k σ u)) (insertMid_algIn k a)))

end SecondFactor

end

end VOA.DSSln
