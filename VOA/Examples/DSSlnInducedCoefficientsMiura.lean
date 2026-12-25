/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedCoefficients
import VOA.Examples.DSSlnInducedInjective
import VOA.Examples.DSSlnTensorNatural
import VOA.Examples.FockIntertwiner

/-!
# The Miura map of an induced module with a second factor

Let `M` be the complex of an induced module over the complex `M₀` of a vertex algebra with currents
of `𝔰𝔩_N`, whose bottom `E` has a basis of weight vectors with a highest weight vector of weight `λ`
(`Data.Induced.Weights`), and let `L` be an even vertex algebra with currents of `𝔰𝔩_N`.  The
*Miura map* of the closed vectors of ghost number zero of `M ⊗ L`, for the differential of the zero
character, is the Miura map of the module on the first factor of a representative in the span of the
hatted monomials (`Data.Induced.closedMiura`).  Its values are polynomials in `N` bosons with
coefficients in `L`.

* It intertwines the products with the closed states of ghost number zero of `M₀ ⊗ L`
  (`Data.Induced.Weights.closedMiura_mode`).  On the polynomials these act by the products in the
  tensor product of the extension of the bosons by a Fock module with `L`; the momentum of the Fock
  module is given by `λ`.
* It intertwines the modes of the diagonal hatted currents
  (`Data.Induced.Weights.closedMiura_Jhat`), does not see the sum of the bosons
  (`Data.Induced.closedMiura_centred`), and is natural in the second factor
  (`Data.Induced.closedMiura_map`).
* **At an irrational level a closed vector of ghost number zero whose Miura image vanishes is
  exact** (`Data.Induced.Weights.exact_of_closedMiura`).

The last statement follows from the injectivity of the Miura map without a second factor
(`Examples.DSSlnInducedInjective`): the differential with a second factor is that of the first
factor plus terms that raise the depth (`Data.Induced.Q_sub_mem`), so the coordinates of the part of
lowest depth are closed vectors of the first factor.

## Main declarations

* `Data.Induced.miuraTen`, `Data.Induced.Weights.miuraTen_mode`,
  `Data.Induced.Weights.eq_zero_of_miuraTen`.
* `Data.Induced.closedTen`, `IsRepTen`, `exists_repMap`, **`closedMiura`**.
* **`Data.Induced.Weights.closedMiura_mode`**, `closedMiura_Jhat`, `closedMiura_centred`,
  `closedMiura_map`, **`exact_of_closedMiura`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN
open TensorVA (mode_left_tmul)
open scoped TensorProduct
open Module (End)

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {B : Type*} [AddCommGroup B] [Module ℂ B] (I : D₀.Induced D E)
  (L : SuperVertexAlgebra B)
  (hW₀ : TensorVA.ParityCompatible W₀) (hW : TensorVA.ParityCompatible W)
  (hL : TensorVA.ParityCompatible L)
  (hg₀ : TensorVA.TensorGradingHyp W₀ L) (hg : TensorVA.TensorGradingHyp W L)
  (HL : TranslationCovariant L) (ℓ' : ℂ)
  (j : Fin N → Fin N → B) (j_even : ∀ r s, j r s ∈ L.parity 0)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)
  (hev : ∀ y : B, y ∈ L.parity 0) (hF : D₀.Free)

/-! ## §1  The modes of the algebra -/

theorem tmul_mem_space {x : M} (hx : x ∈ I.space) (y : B) :
    x ⊗ₜ[ℂ] y ∈ (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space := by
  obtain ⟨t, rfl⟩ := hx
  induction t with
  | add t t' h h' => rw [map_add, TensorProduct.add_tmul]; exact Submodule.add_mem _ h h'
  | tmul f v =>
    rw [TensorProduct.lift.tmul]
    exact (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).R_mem_space f (v ⊗ₜ y)

theorem tensorRight_space_le {P : Submodule ℂ (M ⊗[ℂ] B)}
    (h : ∀ x ∈ I.space, ∀ y : B, x ⊗ₜ[ℂ] y ∈ P) :
    (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space ≤ P := by
  rintro _ ⟨t, rfl⟩
  induction t with
  | add t t' h h' => rw [map_add]; exact P.add_mem h h'
  | tmul f v =>
    rw [TensorProduct.lift.tmul]
    induction v with
    | add v v' h h' => rw [map_add]; exact P.add_mem h h'
    | tmul v y => exact h _ (I.R_mem_space f v) y

include hF hev in
/-- **The modes of the states of the algebra** with the second factor preserve the complex. -/
theorem mode_mem_spaceTen (a : M₀ ⊗[ℂ] B) (n : ℤ) {z : M ⊗[ℂ] B}
    (hz : z ∈ (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space) :
    mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B a)) n z ∈
      (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space := by
  induction a with
  | add a a' h h' =>
    rw [map_add, map_add, mode_add, LinearMap.add_apply]
    exact Submodule.add_mem _ h h'
  | tmul u y =>
    refine I.tensorRight_space_le L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j
      (P := (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space.comap
        (mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B (u ⊗ₜ[ℂ] y))) n))
      (fun x hx t => ?_) hz
    rw [Submodule.mem_comap, LinearMap.rTensor_tmul, mode_tmul_of_even W L hW hL hg _ (hev y)]
    exact finsum_mem_submodule _ _ fun m => I.tmul_mem_space L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j
      (I.mode_mem_space hF u _ hx) _

include hF hev in
/-- **The modes of the span of the hatted monomials** of the algebra, with coefficients, preserve
that of the module. -/
theorem mode_mem_hatTen {a : M₀ ⊗[ℂ] B} (ha : a ∈ D₀.hatTen B) (n : ℤ) {w : M ⊗[ℂ] B}
    (hw : w ∈ I.hatTen B) :
    mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B a)) n w ∈ I.hatTen B := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, hu, y, rfl⟩ := ha
    refine I.hatTen_le (P := (I.hatTen B).comap
      (mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B (u ⊗ₜ[ℂ] y))) n))
      (fun x hx t => ?_) hw
    rw [Submodule.mem_comap, LinearMap.rTensor_tmul, mode_tmul_of_even W L hW hL hg _ (hev y)]
    exact finsum_mem_submodule _ _ fun m => I.tmul_mem_hatTen (I.mode_mem_hatX hF hu _ hx) _
  | zero =>
    rw [map_zero, map_zero, mode_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add a a' _ _ h h' =>
    rw [map_add, map_add, mode_add, LinearMap.add_apply]
    exact Submodule.add_mem _ h h'
  | smul c a _ h =>
    rw [map_smul, map_smul, mode_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ c h

/-! ## §2  The Miura map with coefficients -/

variable (B) in
/-- **The Miura map of the module** on the first factor. -/
def miuraTen (hF : D₀.Free) (ε : E →ₗ[ℂ] ℂ) : M ⊗[ℂ] B →ₗ[ℂ] FockN N ⊗[ℂ] B :=
  (I.miuraX hF ε).rTensor B

theorem miuraTen_tmul (ε : E →ₗ[ℂ] ℂ) (x : M) (y : B) :
    I.miuraTen B hF ε (x ⊗ₜ[ℂ] y) = I.miuraX hF ε x ⊗ₜ[ℂ] y := rfl

variable {I} {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {δ : J → ℕ} {c₀ : ℂ} {j₀ : J}
  {lam : Fin N → ℂ} (H : I.Weights b δ c₀ j₀ lam) (hα : ℓ + N - 1 + 1 ≠ 0) (p : Fin N → ℂ)
  (hp : ∀ t, ∑ a, theta t a * p a = lam t)
  (hX : TensorVA.ParityCompatible (Miura.fockExt (ℓ + N - 1) hα p))
  (hgX : TensorVA.TensorGradingHyp (Miura.fockExt (ℓ + N - 1) hα p) L)

include H hp hev in
/-- **The Miura map with coefficients intertwines the modes** of the span of the hatted monomials of
the algebra with the modes of the extension of the bosons by the Fock module of momentum `p`,
tensored with the second factor. -/
theorem Weights.miuraTen_mode {a : M₀ ⊗[ℂ] B} (ha : a ∈ D₀.hatTen B) (n : ℤ) {w : M ⊗[ℂ] B}
    (hw : w ∈ I.hatTen B) :
    (LinearMap.inr ℂ (FockN N) (FockN N)).rTensor B (I.miuraTen B hF (b.coord j₀)
      (mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B a)) n w)) =
      mode ((TensorVA.tensorSVA (Miura.fockExt (ℓ + N - 1) hα p) L hX hL hgX).Y
        ((LinearMap.inl ℂ (FockN N) (FockN N)).rTensor B (D₀.miuraTen B hF a))) n
          ((LinearMap.inr ℂ (FockN N) (FockN N)).rTensor B (I.miuraTen B hF (b.coord j₀) w)) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, hu, y, rfl⟩ := ha
    let f : M ⊗[ℂ] B →ₗ[ℂ] (FockN N × FockN N) ⊗[ℂ] B :=
      (LinearMap.inr ℂ (FockN N) (FockN N)).rTensor B ∘ₗ I.miuraTen B hF (b.coord j₀)
    have key : I.hatTen B ≤ LinearMap.eqLocus
        (f ∘ₗ mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B (u ⊗ₜ[ℂ] y))) n)
        (mode ((TensorVA.tensorSVA (Miura.fockExt (ℓ + N - 1) hα p) L hX hL hgX).Y
          ((LinearMap.inl ℂ (FockN N) (FockN N)).rTensor B (D₀.miuraTen B hF (u ⊗ₜ[ℂ] y)))) n ∘ₗ
            f) := by
      refine I.hatTen_le fun x hx t => ?_
      change f (mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι u ⊗ₜ[ℂ] y)) n (x ⊗ₜ[ℂ] t)) =
        mode ((TensorVA.tensorSVA (Miura.fockExt (ℓ + N - 1) hα p) L hX hL hgX).Y
          ((D₀.miura hF u, (0 : FockN N)) ⊗ₜ[ℂ] y)) n
            (((0 : FockN N), I.miuraX hF (b.coord j₀) x) ⊗ₜ[ℂ] t)
      have e1 := (f.toAddMonoidHom.map_finsum
        (finite_support_mode_tmul_add W L (I.ι u) x y t n))
      rw [mode_tmul_of_even W L hW hL hg _ (hev y),
        mode_tmul_of_even (Miura.fockExt (ℓ + N - 1) hα p) L hX hL hgX _ (hev y)]
      refine e1.trans (finsum_congr fun m => ?_)
      have h1 := H.miuraX_mode hF hα p hp hu (-m - 1) hx
      have h2 := (Miura.fockGraded (ℓ + N - 1) hα p).extension_mode_inl (D₀.miura hF u)
        ((0 : FockN N), I.miuraX hF (b.coord j₀) x) (-m - 1)
      rw [map_zero] at h2
      change ((0 : FockN N), I.miuraX hF (b.coord j₀) (mode (W.Y (I.ι u)) (-m - 1) x)) ⊗ₜ[ℂ]
        mode (L.Y y) (n + m) t = _
      rw [h1]
      exact congrArg (fun q => q ⊗ₜ[ℂ] mode (L.Y y) (n + m) t) h2.symm
    exact key hw
  | zero => simp only [map_zero, mode_zero, LinearMap.zero_apply]
  | add a a' _ _ h h' =>
    simp only [map_add, mode_add, LinearMap.add_apply]
    rw [h, h']
  | smul c a _ h =>
    simp only [map_smul, mode_smul, LinearMap.smul_apply]
    rw [h]

/-! ## §3  Injectivity at an irrational level -/

section Coordinates

variable {β X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (bL : Module.Basis β ℂ B)

open Classical in
/-- The coordinates of a tensor in a basis of the second factor. -/
def _root_.VOA.DSSln.coordR (i : β) : X ⊗[ℂ] B →ₗ[ℂ] X :=
  Finsupp.lapply i ∘ₗ (TensorProduct.equivFinsuppOfBasisRight bL).toLinearMap

theorem _root_.VOA.DSSln.coordR_tmul (i : β) (x : X) (y : B) :
    coordR bL i (x ⊗ₜ[ℂ] y) = bL.repr y i • x := by
  classical
  exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply bL x y i

theorem _root_.VOA.DSSln.eq_zero_of_coordR {z : X ⊗[ℂ] B} (h : ∀ i, coordR bL i z = 0) : z = 0 := by
  classical
  exact (TensorProduct.equivFinsuppOfBasisRight bL).map_eq_zero_iff.mp (Finsupp.ext h)

theorem _root_.VOA.DSSln.coordR_rTensor (i : β) (T : X →ₗ[ℂ] Y) (z : X ⊗[ℂ] B) :
    coordR bL i (T.rTensor B z) = T (coordR bL i z) := by
  induction z with
  | add z z' h h' => simp only [map_add, h, h']
  | tmul x y => rw [LinearMap.rTensor_tmul, coordR_tmul, coordR_tmul, map_smul]

end Coordinates

theorem coordR_mem_hatX {β : Type*} (bL : Module.Basis β ℂ B) (I : D₀.Induced D E) (i : β)
    {z : M ⊗[ℂ] B} (hz : z ∈ I.hatTen B) : coordR bL i z ∈ I.hatX :=
  I.hatTen_le (P := I.hatX.comap (coordR bL i)) (fun x hx y => by
    rw [Submodule.mem_comap, coordR_tmul]
    exact Submodule.smul_mem _ _ hx) hz

/-- The part of the differential with the currents of the second factor raises the depth of the
first factor. -/
theorem Q_sub_mem {d : ℕ} {z : M ⊗[ℂ] B}
    (hz : (D.Dρ - c₀ • 1).rTensor B z = (d : ℂ) • z) :
    (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 z - (D.Q 0).rTensor B z ∈
      ⨆ (e : ℕ) (_ : d < e), End.eigenspace ((D.Dρ - c₀ • 1).rTensor B) (e : ℂ) := by
  have h1 : ∀ z : M ⊗[ℂ] B, (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 z -
      (D.Q 0).rTensor B z =
        ∑ r, ∑ s, mode ((TensorVA.tensorSVA W L hW hL hg).Y (D.c r s ⊗ₜ[ℂ] j r s)) 0 z := by
    intro z
    change mode ((TensorVA.tensorSVA W L hW hL hg).Y
      ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).q 0)) 0 z - _ = _
    rw [Data.tensorRight_q, map_add, mode_add, LinearMap.add_apply]
    have h2 : mode ((TensorVA.tensorSVA W L hW hL hg).Y (D.q 0 ⊗ₜ[ℂ] L.vacuum)) 0 z =
        (D.Q 0).rTensor B z := by
      induction z with
      | add z z' h h' => rw [map_add, map_add, h, h']
      | tmul x y => rw [mode_left_tmul]; rfl
    rw [h2, add_sub_cancel_left, NPCalc.mode_Y_sum]
    exact Finset.sum_congr rfl fun r _ => NPCalc.mode_Y_sum _ _ _ _
  rw [h1]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  by_cases hrs : r < s
  · have hrs' : r.val < s.val := hrs
    refine Submodule.mem_iSup_of_mem (d + (s.val - r.val)) (Submodule.mem_iSup_of_mem (by omega)
      (End.mem_eigenspace_iff.mpr ?_))
    have h3 : ∀ z : M ⊗[ℂ] B, mode ((TensorVA.tensorSVA W L hW hL hg).Y
        (D.hρ ⊗ₜ[ℂ] L.vacuum)) 0 z = D.Dρ.rTensor B z := fun z => by
      induction z with
      | add z z' h h' => rw [map_add, map_add, h, h']
      | tmul x y => rw [mode_left_tmul]; rfl
    have h4 := zero_mode_comm (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).H
      (u := D.hρ ⊗ₜ[ℂ] L.vacuum) (v := D.c r s ⊗ₜ[ℂ] j r s) (p := 0) (q := 1)
      (TensorVA.tmul_mem_tenParity W L D.hρ_even (by rw [sub_zero]; exact L.vacuum_parity))
      (TensorVA.tmul_mem_tenParity W L (D.c_odd r s) (by rw [sub_self]; exact j_even r s)) 0 z
    rw [koszul_zero_left, one_smul, h3, h3, h3, LinearMap.rTensor_tmul, D.Dρ_c,
      ← TensorProduct.smul_tmul', map_smul, mode_smul, LinearMap.smul_apply] at h4
    have h5 : ∀ z : M ⊗[ℂ] B, (D.Dρ - c₀ • 1).rTensor B z = D.Dρ.rTensor B z - c₀ • z := fun z => by
      rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      congr 2
      exact LinearMap.congr_fun (LinearMap.rTensor_id B M) z
    rw [h5] at hz
    rw [h5, h4, eq_add_of_sub_eq hz, map_add, map_smul, map_smul]
    push_cast [Nat.cast_sub hrs'.le]
    module
  · rw [D.c_of_not_lt hrs, TensorProduct.zero_tmul, map_zero, mode_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

section Injective

variable [FiniteDimensional ℂ E] {S₀ : M₀} {e₀ : ℂ} {η : J → Fin N → ℤ} {c : ℂ}
  (hS : D₀.Stress S₀) (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f)
  (hη : ∀ j t, I.e t t (b j) = ((η j t : ℂ) - c) • b j)
  (hhigh : ∀ f : E, (∀ r s, r < s → I.e r s f = 0) → ∃ a : ℂ, f = a • b j₀) (hκ : ℓ + N ≠ 0)

include H hS henergy hη hhigh hκ in
/-- **At an irrational level the Miura map with coefficients is injective** on the closed vectors of
ghost number zero in the span of the hatted monomials with coefficients. -/
theorem Weights.eq_zero_of_miuraTen (hirr : ∀ q : ℚ, ℓ ≠ q) {w : M ⊗[ℂ] B} (hw : w ∈ I.hatTen B)
    (hQ : (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 w = 0)
    (hG : (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh w = 0)
    (hm : I.miuraTen B hF (b.coord j₀) w = 0) : w = 0 := by
  let bL := Module.Basis.ofVectorSpace ℂ B
  set A : End ℂ M := D.Dρ - c₀ • 1 with hA
  have hGh : ∀ z : M ⊗[ℂ] B, (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh z =
      D.Gh.rTensor B z := fun z => by
    induction z with
    | add z z' h h' => rw [map_add, map_add, h, h']
    | tmul x y => rw [Data.tensorRight_Gh_tmul, LinearMap.rTensor_tmul]
  -- the depth on the span
  have hdep := D₀.hatSpan_of_shift hF (T := D₀.Dρ) (fun x => D₀.shift_gen₃ x.1 _) D₀.Dρ_vacuum
  have hAX := I.hatX_of_shift b (T := A) (T₀ := D₀.Dρ) (n := δ) (fun j x hx => by
    rw [hA, LinearMap.sub_apply, I.Dρ_R (H.depth j) hx, LinearMap.add_apply, map_add,
      LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply,
        Module.End.one_apply, map_smul]
    module) hdep.1 hdep.2
  have hAG : ∀ x, D.Gh (A x) = A (D.Gh x) := fun x => by
    rw [hA, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.one_apply, map_sub, map_smul, Dρ_eq_sum, Dρ_eq_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := D.shift_Gh_Jhat t t 0 x
    rw [zero_smul, add_zero] at h
    rw [map_smul, h]
  let K : Submodule ℂ (M ⊗[ℂ] B) := I.hatTen B ⊓ LinearMap.ker (D.Gh.rTensor B)
  have hK : ∀ z ∈ K, A.rTensor B z ∈ K := by
    rintro z ⟨h1, h2⟩
    refine ⟨I.hatTen_le (P := (I.hatTen B).comap (A.rTensor B)) (fun x hx y =>
      I.tmul_mem_hatTen (hAX.1 x hx) y) h1, LinearMap.mem_ker.mpr ?_⟩
    have h3 : D.Gh.rTensor B (A.rTensor B z) = A.rTensor B (D.Gh.rTensor B z) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        ← LinearMap.rTensor_comp]
      congr 2
      exact LinearMap.ext hAG
    rw [h3, LinearMap.mem_ker.mp h2, map_zero]
  have hle : I.hatTen B ≤ ⨆ d : ℕ, End.eigenspace (A.rTensor B) (d : ℂ) :=
    I.hatTen_le fun x hx y => by
      refine Submodule.iSup_induction _ (motive := fun x => x ⊗ₜ[ℂ] y ∈ _) (hAX.2 hx)
        (fun d x hx => ?_) (by rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _)
        fun x x' hx hx' => by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hx'
      refine Submodule.mem_iSup_of_mem d (End.mem_eigenspace_iff.mpr ?_)
      rw [LinearMap.rTensor_tmul, End.mem_eigenspace_iff.mp hx, TensorProduct.smul_tmul']
  obtain ⟨n, g, hgK, hgE, hgB, hsum⟩ := exists_sum_range hK (v := w)
    ⟨hw, LinearMap.mem_ker.mpr ((hGh w).symm.trans hG)⟩ (hle hw)
  have hind := (End.eigenspaces_iSupIndep (A.rTensor B)).comp (Nat.cast_injective (R := ℂ))
  -- the components of positive depth go to zero under the Miura map
  have hm0 : ∀ d, d ≠ 0 → I.miuraTen B hF (b.coord j₀) (g d) = 0 := fun d hd => by
    refine eq_zero_of_coordR bL fun i => ?_
    rw [miuraTen, coordR_rTensor]
    refine H.miuraX_eq_zero_of_eigen hF (coordR_mem_hatX bL I i (hgK d).1)
      (Nat.cast_ne_zero.mpr hd) ?_
    rw [← hA, ← coordR_rTensor, hgE d, map_smul]
  have hQA : ∀ d, A.rTensor B ((D.Q 0).rTensor B (g d)) = (d : ℂ) • (D.Q 0).rTensor B (g d) := by
    intro d
    have h3 : A.rTensor B ((D.Q 0).rTensor B (g d)) = (D.Q 0).rTensor B (A.rTensor B (g d)) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        ← LinearMap.rTensor_comp]
      congr 2
      refine LinearMap.ext fun x => ?_
      have h := D.shift_Q_zero.sub_const c₀ x
      rwa [zero_smul, add_zero] at h
    rw [h3, hgE d, map_smul]
  have key : ∀ d, g d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      by_cases hdn : n ≤ d
      · exact hgB d hdn
      -- the component of depth `d` is closed for the differential of the first factor
      have h1 : (D.Q 0).rTensor B (g d) = 0 := by
        have h2 : (D.Q 0).rTensor B (g d) ∈ End.eigenspace (A.rTensor B) (d : ℂ) :=
          End.mem_eigenspace_iff.mpr (hQA d)
        have h4 : (D.Q 0).rTensor B (g d) ∈
            ⨆ (e : ℕ) (_ : e ≠ d), End.eigenspace (A.rTensor B) (e : ℂ) := by
          have h3 : ∀ e, d ≤ e → ∀ z : M ⊗[ℂ] B, z ∈
              (⨆ (e' : ℕ) (_ : e < e'), End.eigenspace (A.rTensor B) (e' : ℂ)) →
                z ∈ ⨆ (e' : ℕ) (_ : e' ≠ d), End.eigenspace (A.rTensor B) (e' : ℂ) :=
            fun e he z hz => (iSup₂_le fun e' he' => le_iSup₂_of_le (f := fun (e' : ℕ)
              (_ : e' ≠ d) => End.eigenspace (A.rTensor B) (e' : ℂ)) e' (by omega) le_rfl :
                (⨆ (e' : ℕ) (_ : e < e'), End.eigenspace (A.rTensor B) (e' : ℂ)) ≤ _) hz
          have h5 : ∑ e ∈ Finset.range n,
              (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 (g e) =
              0 := by rw [← map_sum, hsum, hQ]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (not_le.mp hdn))] at h5
          have h6 := h3 d le_rfl _ (Q_sub_mem L hW hL hg HL ℓ' j j_even j_j (hgE d))
          have h7 : ∑ e ∈ (Finset.range n).erase d,
              (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 (g e) ∈
                ⨆ (e' : ℕ) (_ : e' ≠ d), End.eigenspace (A.rTensor B) (e' : ℂ) := by
            refine Submodule.sum_mem _ fun e he => ?_
            have hed := Finset.ne_of_mem_erase he
            rcases lt_or_gt_of_ne hed with h | h
            · rw [ih e h, map_zero]
              exact Submodule.zero_mem _
            · have h8 := h3 e h.le _ (Q_sub_mem L hW hL hg HL ℓ' j j_even j_j (hgE e))
              have h9 : (D.Q 0).rTensor B (g e) ∈
                  ⨆ (e' : ℕ) (_ : e' ≠ d), End.eigenspace (A.rTensor B) (e' : ℂ) :=
                Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem hed
                  (End.mem_eigenspace_iff.mpr (hQA e)))
              have h10 := Submodule.add_mem _ h8 h9
              rwa [sub_add_cancel] at h10
          have h8 : (D.Q 0).rTensor B (g d) =
              -((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 (g d) -
                (D.Q 0).rTensor B (g d)) - ∑ e ∈ (Finset.range n).erase d,
                  (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 (g e) := by
            rw [eq_neg_of_add_eq_zero_left h5]
            abel
          rw [h8]
          exact Submodule.sub_mem _ (Submodule.neg_mem _ h6) h7
        exact Submodule.disjoint_def.mp (hind d) _ h2 h4
      refine eq_zero_of_coordR bL fun i => ?_
      have h2 : coordR bL i (g d) ∈ I.hatX := coordR_mem_hatX bL I i (hgK d).1
      have h3 : D.Gh (coordR bL i (g d)) = 0 := by
        rw [← coordR_rTensor, LinearMap.mem_ker.mp (hgK d).2, map_zero]
      have h4 : D.Q 0 (coordR bL i (g d)) = 0 := by rw [← coordR_rTensor, h1, map_zero]
      have h5 := depth_zero_of_closed H hF hS henergy hη hhigh hκ hirr h2 h3 h4
      by_cases h0 : d = 0
      · subst h0
        refine eq_zero_of_miuraX_depth_zero H hF hS hκ h2 h3 h5 ?_
        have h6 : I.miuraTen B hF (b.coord j₀) (g 0) = 0 := by
          rw [← hsum, map_sum, Finset.sum_eq_single 0 (fun d _ hd => hm0 d hd)
            (fun h => absurd (Finset.mem_range.mpr (by omega)) h)] at hm
          exact hm
        rw [← coordR_rTensor]
        exact (congrArg (coordR bL i) h6).trans (map_zero _)
      · rw [← hA, ← coordR_rTensor, hgE d, map_smul] at h5
        exact (smul_eq_zero.mp h5).resolve_left (Nat.cast_ne_zero.mpr h0)
  rw [← hsum]
  exact Finset.sum_eq_zero fun d _ => key d

end Injective

/-! ## §4  The Miura map on the closed vectors -/

section Closed

variable (I)

/-- **The closed vectors of ghost number zero** of the complex with a second factor, for the zero
character. -/
def closedTen : Submodule ℂ (M ⊗[ℂ] B) :=
  (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space ⊓
    (LinearMap.ker ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0) ⊓
      LinearMap.ker (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh)

/-- `w` is a representative of `z`: a vector of ghost number zero of the span of the hatted
monomials with coefficients that differs from `z` by an exact vector. -/
def IsRepTen (z w : M ⊗[ℂ] B) : Prop :=
  w ∈ I.hatTen B ∧ (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh w = 0 ∧
    ∃ y ∈ (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space,
      z - w = (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 y

variable [FiniteDimensional ℂ E]

include hF in
/-- **There is exactly one representative**, and it depends linearly on the closed vector. -/
theorem exists_repMap : ∃ r : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j →ₗ[ℂ] M ⊗[ℂ] B,
    ∀ z, I.IsRepTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j z.1 (r z) := by
  have h1 : ∀ z : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j,
      ∃ w, I.IsRepTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j z.1 w := fun z => by
    obtain ⟨w, h1, -, h2, h3⟩ := I.exists_repTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF z.2.1
      z.2.2.1 z.2.2.2
    exact ⟨w, h1, h2, h3⟩
  choose r hr using h1
  refine ⟨{ toFun := r, map_add' := fun z z' => ?_, map_smul' := fun c z => ?_ }, hr⟩
  · obtain ⟨a1, a2, y, hy, e⟩ := hr (z + z')
    obtain ⟨b1, b2, y₁, hy₁, e₁⟩ := hr z
    obtain ⟨c1, c2, y₂, hy₂, e₂⟩ := hr z'
    refine sub_eq_zero.mp (I.exactTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF
      (Submodule.sub_mem _ a1 (Submodule.add_mem _ b1 c1))
      (by rw [map_sub, map_add, a2, b2, c2, add_zero, sub_zero])
      (Submodule.sub_mem _ (Submodule.add_mem _ hy₁ hy₂) hy) ?_)
    rw [map_sub, map_add, ← e, ← e₁, ← e₂]
    change _ = _ - ((z.1 + z'.1) - r (z + z'))
    abel
  · obtain ⟨a1, a2, y, hy, e⟩ := hr (c • z)
    obtain ⟨b1, b2, y₁, hy₁, e₁⟩ := hr z
    refine sub_eq_zero.mp (I.exactTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF
      (Submodule.sub_mem _ a1 (Submodule.smul_mem _ c b1))
      (by rw [map_sub, map_smul, a2, b2, smul_zero, sub_zero])
      (Submodule.sub_mem _ (Submodule.smul_mem _ c hy₁) hy) ?_)
    rw [map_sub, map_smul, ← e, ← e₁, smul_sub]
    change _ = _ - (c • z.1 - r (c • z))
    abel

/-- **The Miura map on the closed vectors**: the Miura image of the representative. -/
def closedMiura (ε : E →ₗ[ℂ] ℂ) :
    I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j →ₗ[ℂ] FockN N ⊗[ℂ] B :=
  I.miuraTen B hF ε ∘ₗ (I.exists_repMap L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF).choose

theorem closedMiura_eq (ε : E →ₗ[ℂ] ℂ) (z : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j)
    {w : M ⊗[ℂ] B} (hw : I.IsRepTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j z.1 w) :
    I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF ε z = I.miuraTen B hF ε w := by
  obtain ⟨a1, a2, y, hy, e⟩ :=
    (I.exists_repMap L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF).choose_spec z
  obtain ⟨b1, b2, y₁, hy₁, e₁⟩ := hw
  refine congrArg (I.miuraTen B hF ε) (sub_eq_zero.mp (I.exactTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even
    j_j hF (Submodule.sub_mem _ a1 b1) (by rw [map_sub, a2, b2, sub_zero])
      (Submodule.sub_mem _ hy₁ hy) ?_))
  rw [map_sub, ← e, ← e₁]
  abel

include hF in
theorem exists_isRep (z : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j) :
    ∃ w, I.IsRepTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j z.1 w ∧
      (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 w = 0 := by
  obtain ⟨w, h1, h0, h2, h3⟩ := I.exists_repTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF z.2.1
    z.2.2.1 z.2.2.2
  exact ⟨w, ⟨h1, h2, h3⟩, h0⟩

omit [FiniteDimensional ℂ E] in
include hF hev in
/-- The products of the closed vectors of ghost number zero with closed states of ghost number zero
of the algebra are closed vectors of ghost number zero. -/
theorem mode_mem_closedTen {a : M₀ ⊗[ℂ] B}
    (ha : (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Q 0 a = 0)
    (hGa : (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Gh a = 0) (n : ℤ) {z : M ⊗[ℂ] B}
    (hz : z ∈ I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j) :
    mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B a)) n z ∈
      I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j := by
  have h1 : (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 (I.ι.rTensor B a) = 0 := by
    have h := (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).ι_Q 0 a
    rw [ha, map_zero] at h
    exact h.symm
  have h2 : (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh (I.ι.rTensor B a) = 0 := by
    have h : ∀ a : M₀ ⊗[ℂ] B, (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh (I.ι.rTensor B a) =
        I.ι.rTensor B ((D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Gh a) := fun a => by
      have e1 := (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).ι_mode
        (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).g 0 a
      rw [(I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).ι_g] at e1
      rw [Data.Gh_apply, Data.Gh_apply, map_neg]
      exact congrArg Neg.neg e1.symm
    rw [h, hGa, map_zero]
  refine ⟨I.mode_mem_spaceTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hev hF a n hz.1,
    LinearMap.mem_ker.mpr (Data.mode_closed _ 0 h1 hz.2.1 n), LinearMap.mem_ker.mpr ?_⟩
  rw [Data.Gh_mode, h2, map_zero, mode_zero, LinearMap.zero_apply, zero_add,
    LinearMap.mem_ker.mp hz.2.2, map_zero]

variable {I}

include H hp in
/-- **The Miura map on the closed vectors intertwines the products** with the closed states of ghost
number zero of the algebra. -/
theorem Weights.closedMiura_mode {a : M₀ ⊗[ℂ] B}
    (ha : (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Q 0 a = 0)
    (hGa : (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Gh a = 0) (n : ℤ)
    (z : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j) :
    (LinearMap.inr ℂ (FockN N) (FockN N)).rTensor B
        (I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF (b.coord j₀)
          ⟨_, I.mode_mem_closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hev hF ha hGa n z.2⟩) =
      mode ((TensorVA.tensorSVA (Miura.fockExt (ℓ + N - 1) hα p) L hX hL hgX).Y
        ((LinearMap.inl ℂ (FockN N) (FockN N)).rTensor B
          (Data.cohMiura W₀ L hW₀ hL hg₀ D₀ HL ℓ' j j_even j_j hF a))) n
          ((LinearMap.inr ℂ (FockN N) (FockN N)).rTensor B
            (I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF (b.coord j₀) z)) := by
  -- a representative of ghost number zero of the state
  have hspace : a ∈ (D₀.self.tensorRight L hW₀ hW₀ hL hg₀ hg₀ HL ℓ' j j_even j_j).space := by
    have h1 := (D₀.self.tensorRight L hW₀ hW₀ hL hg₀ hg₀ HL ℓ' j j_even j_j).R_mem_space 1 a
    have h2 : (D₀.self.tensorRight L hW₀ hW₀ hL hg₀ hg₀ HL ℓ' j j_even j_j).R 1 a = a := by
      change (LinearMap.lsmul ℂ M₀ 1).rTensor B a = a
      rw [show LinearMap.lsmul ℂ M₀ (1 : ℂ) = LinearMap.id from
        LinearMap.ext fun x => one_smul ℂ x, LinearMap.rTensor_id, LinearMap.id_apply]
    rwa [h2] at h1
  obtain ⟨a', ha', hQa', hGa', x, -, hx⟩ :=
    D₀.self.exists_repTen L hW₀ hW₀ hL hg₀ hg₀ HL ℓ' j j_even j_j hF hspace ha hGa
  have ha'' : a' ∈ D₀.hatTen B := by
    rw [hatTen, D₀.self_hatX] at ha'
    exact ha'
  obtain ⟨w, hw, hQw⟩ := I.exists_isRep L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF z
  have hcl : w ∈ I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j :=
    ⟨I.hatTen_le (fun x hx y => I.tmul_mem_space L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j
      (I.hatX_le_space hx) y) hw.1, hQw, hw.2.1⟩
  have hrep : I.IsRepTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j
      (mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B a)) n z.1)
      (mode ((TensorVA.tensorSVA W L hW hL hg).Y (I.ι.rTensor B a')) n w) :=
    ⟨I.mode_mem_hatTen L hW hL hg hev hF ha'' n hw.1,
      (I.mode_mem_closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hev hF hQa' hGa' n hcl).2.2,
      (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).mode_repZ
        (fun a n y hy => I.mode_mem_spaceTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hev hF a n hy)
        hQa' ⟨x, hx⟩ z.2.1 z.2.2.1 hw.2.2 n⟩
  rw [I.closedMiura_eq L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF _ _ hrep,
    I.closedMiura_eq L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF _ _ hw,
    Data.cohMiura_eq W₀ L hW₀ hL hg₀ D₀ HL ℓ' j j_even j_j hF ha ha'' ⟨x, hx⟩]
  exact H.miuraTen_mode L hW hL hg hev hF hα p hp hX hgX ha'' n hw.1

/-! ### The diagonal currents, the sum of the bosons, naturality -/

/-- The Miura images do not contain the sum of the bosons. -/
theorem closedMiura_centred (ε : E →ₗ[ℂ] ℂ)
    (z : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j) (l : ℕ) :
    (Miura.sumDerivN N l : FockN N →ₗ[ℂ] FockN N).rTensor B
      (I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF ε z) = 0 := by
  obtain ⟨w, hw, -⟩ := I.exists_isRep L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF z
  rw [I.closedMiura_eq L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF _ _ hw]
  refine I.hatTen_le (P := LinearMap.ker ((Miura.sumDerivN N l : FockN N →ₗ[ℂ] FockN N).rTensor B ∘ₗ
    I.miuraTen B hF ε)) (fun x hx y => ?_) hw.1
  rw [LinearMap.mem_ker, LinearMap.comp_apply, miuraTen_tmul, LinearMap.rTensor_tmul]
  have h : Miura.sumDerivN N l (I.miuraX hF ε x) = 0 := miura_centred hF (I.comp_mem_hatSpan ε hx) l
  exact (congrArg (· ⊗ₜ[ℂ] y) h).trans (TensorProduct.zero_tmul _ _)

/-- **The Miura map is natural in the second factor**, for the linear maps that commute with the
modes of its currents. -/
theorem closedMiura_map (ε : E →ₗ[ℂ] ℂ) (f : B →ₗ[ℂ] B)
    (hf : ∀ (r s : Fin N) (m : ℤ) (y : B), f (mode (L.Y (j r s)) m y) = mode (L.Y (j r s)) m (f y))
    (z z' : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j) (h : z'.1 = f.lTensor M z.1) :
    I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF ε z' =
      f.lTensor (FockN N) (I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF ε z) := by
  obtain ⟨w, hw, -⟩ := I.exists_isRep L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF z
  obtain ⟨w1, w2, y, hy, e⟩ := hw
  have hrep : I.IsRepTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j z'.1 (f.lTensor M w) := by
    refine ⟨I.hatTen_le (P := (I.hatTen B).comap (f.lTensor M)) (fun x hx y =>
      I.tmul_mem_hatTen hx (f y)) w1, ?_, f.lTensor M y,
      I.tensorRight_space_le L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j
        (P := (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space.comap (f.lTensor M))
        (fun x hx y => I.tmul_mem_space L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hx (f y)) hy, ?_⟩
    · have h1 : ∀ w : M ⊗[ℂ] B, (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh (f.lTensor M w) =
          f.lTensor M ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh w) := fun w => by
        induction w with
        | add w w' h h' => simp only [map_add, h, h']
        | tmul x y =>
          rw [LinearMap.lTensor_tmul, Data.tensorRight_Gh_tmul, Data.tensorRight_Gh_tmul,
            LinearMap.lTensor_tmul]
      rw [h1, w2, map_zero]
    · rw [Data.tensorRight_Q_map W L L hW hL hL hg hg f D HL HL ℓ' j j_even j_j j j_even j_j hf,
        ← e,
        map_sub, h]
  rw [I.closedMiura_eq L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF _ _ hrep,
    I.closedMiura_eq L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF _ _ ⟨w1, w2, y, hy, e⟩]
  have key : I.miuraTen B hF ε ∘ₗ f.lTensor M = f.lTensor (FockN N) ∘ₗ I.miuraTen B hF ε :=
    TensorProduct.ext' fun x y => rfl
  exact LinearMap.congr_fun key w

/-- The operator on the bosons tensored with the second factor that corresponds to a mode of a
diagonal hatted current; the zero mode of the bosons is the scalar `λ_t`. -/
def diagTenX (lam : Fin N → ℂ) (t : Fin N) (n : ℤ) : End ℂ (FockN N ⊗[ℂ] B) :=
  Data.diagTen L (ℓ := ℓ) j t n + (if n = 0 then lam t else 0) • 1

include H hp hev hα in
/-- **The Miura map on the closed vectors intertwines the modes of the diagonal hatted
currents.** -/
theorem Weights.closedMiura_Jhat (t : Fin N) (n : ℤ)
    (z z' : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j)
    (h : z'.1 = mode ((TensorVA.tensorSVA W L hW hL hg).Y
      ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Jhat t t)) n z.1) :
    I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF (b.coord j₀) z' =
      diagTenX (ℓ := ℓ) L j lam t n
        (I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF (b.coord j₀) z) := by
  obtain ⟨w, ⟨w1, w2, y, hy, e⟩, -⟩ := I.exists_isRep L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF z
  have hJ : (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Jhat t t =
      I.ι.rTensor B ((D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Jhat t t) :=
    ((I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).ι_Jhat t t).symm
  have hJ0 : (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Jhat t t ∈ D₀.hatTen B := by
    rw [Data.tensorRight_Jhat]
    exact Submodule.add_mem _ (D₀.tmul_mem_hatTen (D₀.Jhat_mem_hatSpan hF le_rfl) _)
      (D₀.tmul_mem_hatTen D₀.vacuum_mem_hatSpan _)
  have hrep : I.IsRepTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j z'.1
      (mode ((TensorVA.tensorSVA W L hW hL hg).Y
        ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Jhat t t)) n w) := by
    refine ⟨?_, ?_, mode ((TensorVA.tensorSVA W L hW hL hg).Y
        ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Jhat t t)) n y, ?_, ?_⟩
    · rw [hJ]
      exact I.mode_mem_hatTen L hW hL hg hev hF hJ0 n w1
    · have h1 := (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).shift_Gh_Jhat t t n w
      rw [h1, w2, map_zero, zero_smul, add_zero]
    · rw [hJ]
      exact I.mode_mem_spaceTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hev hF _ n hy
    · rw [Data.Q_zero_comm_diag, ← e, map_sub, h]
  rw [I.closedMiura_eq L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF _ _ hrep,
    I.closedMiura_eq L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF _ _ ⟨w1, w2, y, hy, e⟩]
  -- the modes of the current on the span
  have hX' : ∀ x ∈ I.hatX, I.miuraX hF (b.coord j₀) (mode (W.Y (D.Jhat t t)) n x) =
      oscθ (ℓ + N) (theta t) n (I.miuraX hF (b.coord j₀) x) +
        (if n = 0 then lam t else 0) • I.miuraX hF (b.coord j₀) x := fun x hx => by
    have h1 := H.miuraX_mode hF hα p hp (D₀.Jhat_mem_hatSpan hF (le_refl t)) n hx
    have h2 : D₀.miura hF (D₀.Jhat t t) = currentStateN N (theta t) :=
      miura_Jhat_diag_state D₀ hF t
    rw [I.ι_Jhat, h2, Miura.fock_currentStateN, Miura.fockCur_eq, hp t] at h1
    rw [h1, sub_add_cancel]
    congr 1
    split_ifs
    · rfl
    · rw [zero_smul]
  have key : I.hatTen B ≤ LinearMap.eqLocus (I.miuraTen B hF (b.coord j₀) ∘ₗ
      mode ((TensorVA.tensorSVA W L hW hL hg).Y
        ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Jhat t t)) n)
      (diagTenX (ℓ := ℓ) L j lam t n ∘ₗ I.miuraTen B hF (b.coord j₀)) := by
    refine I.hatTen_le fun x hx y => ?_
    change I.miuraTen B hF (b.coord j₀) (mode ((TensorVA.tensorSVA W L hW hL hg).Y
      ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Jhat t t)) n (x ⊗ₜ[ℂ] y)) =
        diagTenX (ℓ := ℓ) L j lam t n (I.miuraX hF (b.coord j₀) x ⊗ₜ[ℂ] y)
    rw [Data.tensorRight_Jhat_mode, map_add, miuraTen_tmul, miuraTen_tmul, hX' x hx, diagTenX,
      LinearMap.add_apply, Data.diagTen, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.smul_apply, End.one_apply, TensorProduct.add_tmul,
      TensorProduct.smul_tmul']
    abel
  exact key w1

section Kernel

variable {S₀ : M₀} {e₀ : ℂ} {η : J → Fin N → ℤ} {c : ℂ}
  (hS : D₀.Stress S₀) (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f)
  (hη : ∀ j t, I.e t t (b j) = ((η j t : ℂ) - c) • b j)
  (hhigh : ∀ f : E, (∀ r s, r < s → I.e r s f = 0) → ∃ a : ℂ, f = a • b j₀) (hκ : ℓ + N ≠ 0)

include H hS henergy hη hhigh hκ in
/-- **At an irrational level a closed vector whose Miura image vanishes is exact.** -/
theorem Weights.exact_of_closedMiura (hirr : ∀ q : ℚ, ℓ ≠ q)
    (z : I.closedTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j)
    (hz : I.closedMiura L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF (b.coord j₀) z = 0) :
    ∃ y ∈ (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space,
      z.1 = (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 y := by
  obtain ⟨w, hw, hQw⟩ := I.exists_isRep L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF z
  rw [I.closedMiura_eq L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF _ _ hw] at hz
  have h0 := H.eq_zero_of_miuraTen L hW hL hg HL ℓ' j j_even j_j hF hS henergy hη hhigh hκ hirr hw.1
    hQw hw.2.1 hz
  obtain ⟨y, hy, e⟩ := hw.2.2
  exact ⟨y, hy, by rw [← e, h0, sub_zero]⟩

end Kernel

end Closed

end Data.Induced

end

end VOA.DSSln
