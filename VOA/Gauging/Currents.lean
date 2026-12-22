/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Gauging.Ghosts
import VOA.Gauging.RelativeCohomology

/-!
# Weight-one currents and the gauge datum they define

`Currents W B` consists of even states `K x` of weight one, linear in `x ∈ 𝔤`, with

`K x₍₀₎ K y = K ⁅x, y⁆`, `K x₍₁₎ K y = B(x, y) 𝟙`.

If there are no negative weights, these are all the singular products. The level is a bilinear
form rather than a multiple of a fixed one, so the definition covers Lie algebras that are not
simple, and no Casimir or dual Coxeter number enters.

## Main definitions and results

* `Currents`: the structure, with `Currents.tensor` (levels add), `Currents.comap` (restriction
  along a homomorphism of Lie algebras) and `Action.currents` (from the affine actions used for
  cosets).
* `Currents.commutant`, `Currents.commutantSubalgebra`: the states with no singular products with
  the currents form a vertex subalgebra. For an affine action they are the invariants of
  `VacuumCurrents.invariants`. `ModeCommutant.commutant` is the analogous notion for any set of
  states of a vertex operator algebra.
* `Currents.gauge`: **the anomaly condition.** If the level is minus the Killing form, matter
  tensored with one ghost pair for each basis vector carries a gauge datum, hence a BRST charge
  of square zero and a relative cohomology.
* `Currents.level_eq`, `Currents.level_eq_of_complex`: the condition is necessary. If a BRST
  differential maps each antighost to the sum of the matter and ghost currents, and the vacuum is
  nonzero, then the level is minus the Killing form.
* `Currents.gauge_Q_ne_zero`: the BRST charge is nonzero unless all matter currents vanish.
* `Currents.gauge_weight_zero`: if weight zero in the matter algebra consists of multiples of a
  nonzero vacuum, the same holds in relative cohomology.
-/

namespace VOA.AffineGeneral.Gauging

open Sl2SemiInfinite ComplexFermion
open Module (End)
open scoped TensorProduct
open RelativeEnergy (GhostPower)

noncomputable section

variable {𝔤 𝔥 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔥] [LieAlgebra ℂ 𝔥]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Even states of weight one that realize a Lie algebra, with double pole given by a bilinear
form. -/
structure Currents (W : SuperVertexAlgebra M) (B : LinearMap.BilinForm ℂ 𝔤) where
  /-- The current of a Lie algebra element. -/
  K : 𝔤 →ₗ[ℂ] M
  even : ∀ x, K x ∈ W.parity 0
  weight : ∀ x, K x ∈ W.grading 1
  simple : ∀ x y, mode (W.Y (K x)) 0 (K y) = K ⁅x, y⁆
  double : ∀ x y, mode (W.Y (K x)) 1 (K y) = B x y • W.vacuum

namespace Currents

variable {W : SuperVertexAlgebra M} {B : LinearMap.BilinForm ℂ 𝔤}

/-- The same currents, with the level written differently. -/
def congr (X : Currents W B) {C : LinearMap.BilinForm ℂ 𝔤} (h : B = C) : Currents W C :=
  { X with double := fun x y => by rw [X.double, h] }

@[simp] theorem congr_K (X : Currents W B) {C : LinearMap.BilinForm ℂ 𝔤} (h : B = C) :
    (X.congr h).K = X.K := rfl

/-- The trivial action, of level zero. -/
def trivial (W : SuperVertexAlgebra M) : Currents W (0 : LinearMap.BilinForm ℂ 𝔤) where
  K := 0
  even _ := Submodule.zero_mem _
  weight _ := Submodule.zero_mem _
  simple _ _ := map_zero _
  double _ _ := by simp

/-- Restriction along a homomorphism of Lie algebras. -/
def comap (X : Currents W B) (f : 𝔥 →ₗ⁅ℂ⁆ 𝔤) :
    Currents W (B.compl₁₂ (f : 𝔥 →ₗ[ℂ] 𝔤) (f : 𝔥 →ₗ[ℂ] 𝔤)) where
  K := X.K ∘ₗ (f : 𝔥 →ₗ[ℂ] 𝔤)
  even _ := X.even _
  weight _ := X.weight _
  simple x y := by
    change mode (W.Y (X.K (f x))) 0 (X.K (f y)) = X.K (f ⁅x, y⁆)
    rw [X.simple, LieHom.map_lie]
  double _ _ := X.double _ _

/-- States with nonsingular products with all currents. -/
def commutant (X : Currents W B) : Submodule ℂ M where
  carrier := {v | ∀ x, ∀ n : ℤ, 0 ≤ n → mode (W.Y (X.K x)) n v = 0}
  zero_mem' _ _ _ := map_zero _
  add_mem' h k x n hn := by rw [map_add, h x n hn, k x n hn, add_zero]
  smul_mem' c v h x n hn := by rw [map_smul, h x n hn, smul_zero]

theorem mem_commutant {X : Currents W B} {v : M} :
    v ∈ X.commutant ↔ ∀ x, ∀ n : ℤ, 0 ≤ n → mode (W.Y (X.K x)) n v = 0 := Iff.rfl

@[simp] theorem commutant_congr (X : Currents W B) {C : LinearMap.BilinForm ℂ 𝔤} (h : B = C) :
    (X.congr h).commutant = X.commutant := rfl

theorem vacuum_mem_commutant (X : Currents W B) : W.vacuum ∈ X.commutant :=
  fun _ n hn => (W.creation _).2 n hn

/-- The commutant is a vertex subalgebra. -/
def commutantSubalgebra (T : TranslationCovariant W) (X : Currents W B) :
    SuperVertexSubalgebra W :=
  .ofModes X.commutant (fun i : {i : 𝔤 × ℤ // 0 ≤ i.2} => X.K i.1.1) (fun i => i.1.2) (·.2)
    (fun _ => ⟨fun h i => h _ _ i.2, fun h x n hn => h ⟨(x, n), hn⟩⟩) (fun _ => X.weight _)
    (fun _ => X.even _) fun q u hu hq n v hv x m hm => by
      have h := T.mode_commutator_bound (X.even x) hq 0 (fun j _ => hu x j (by omega)) m n
      rw [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty, sub_eq_zero] at h
      rw [← Module.End.mul_apply, h, Module.End.mul_apply, hv x m hm, map_zero]

end Currents

variable {U : Space M} {W : Space N}

namespace Currents

variable {B C : LinearMap.BilinForm ℂ 𝔤}

/-- The sum of two actions on a tensor product. Levels add. -/
def tensor (X : Currents U.va B) (Z : Currents W.va C) : Currents (U.tensor W).va (B + C) where
  K := ((TensorProduct.mk ℂ M N).flip W.va.vacuum) ∘ₗ X.K +
    (TensorProduct.mk ℂ M N U.va.vacuum) ∘ₗ Z.K
  even x := Submodule.add_mem _
    (TensorVA.tmul_mem_tenParity U.va W.va (X.even x) W.va.vacuum_parity)
    (TensorVA.tmul_mem_tenParity U.va W.va U.va.vacuum_parity (Z.even x))
  weight x := Submodule.add_mem _
    (by simpa only [add_zero] using!
      tmul_mem_tenGrading_add U.va W.va (X.weight x) W.va.vacuum_mem)
    (by simpa only [zero_add] using!
      tmul_mem_tenGrading_add U.va W.va U.va.vacuum_mem (Z.weight x))
  simple x y := by
    change mode ((U.tensor W).va.Y (X.K x ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.K x)) 0
      (X.K y ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.K y) =
        X.K ⁅x, y⁆ ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.K ⁅x, y⁆
    rw [map_add, tensor_mode_add _ (Z.even x), tensor_mode_add _ (Z.even x), X.simple, Z.simple,
      (W.va.creation _).2 0 le_rfl, (U.va.creation _).2 0 le_rfl, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, add_zero, zero_add]
  double x y := by
    change mode ((U.tensor W).va.Y (X.K x ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.K x)) 1
      (X.K y ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.K y) =
        (B x y + C x y) • (U.va.vacuum ⊗ₜ[ℂ] W.va.vacuum)
    rw [map_add, tensor_mode_add _ (Z.even x), tensor_mode_add _ (Z.even x), X.double, Z.double,
      (W.va.creation _).2 1 zero_le_one, (U.va.creation _).2 1 zero_le_one,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add, add_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- Currents that do not vanish on the first factor do not vanish on the tensor product. -/
theorem tensor_K_ne_zero (X : Currents U.va B) (Z : Currents W.va C) (hW : W.va.vacuum ≠ 0)
    {x : 𝔤} (hx : X.K x ≠ 0) : (X.tensor Z).K x ≠ 0 :=
  fun h => hx (eq_zero_of_tensor_add hW (X.weight x) h)

end Currents

/-- A realized affine action at level `k` is a system of currents of level `k κ`. -/
def Action.currents {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ} (X : Action U κ k) :
    Currents U.va (k • κ) where
  K := (LinearMap.applyₗ (R := ℂ) (M₂ := M) U.va.vacuum) ∘ₗ X.C.op (-1)
  even := X.even
  weight := X.wt
  simple x y := by
    change mode (U.va.Y (X.state x)) 0 (X.state y) = X.state ⁅x, y⁆
    rw [X.real, X.zero]
  double x y := by
    change mode (U.va.Y (X.state x)) 1 (X.state y) = (k * κ x y) • _
    rw [X.real, X.one]

/-- The commutant of the currents of an affine action is its space of invariants. -/
theorem Action.commutant_currents {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ} (X : Action U κ k) :
    X.currents.commutant = X.C.invariants := Submodule.ext fun v => by
  have h (x : 𝔤) (n : ℤ) : mode (U.va.Y (X.currents.K x)) n = X.C.op n x := X.real n x
  simp only [Currents.mem_commutant, h]
  exact ⟨fun h n hn x => h x n hn, fun h x n hn => h n hn x⟩

namespace Currents

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gauging.** Currents whose level is minus the Killing form, tensored with one ghost pair for
each vector of a basis, give a gauge datum. The hypothesis on the level is the vanishing of the
anomaly. It is the only condition on the matter, apart from those in the definition of `Space`. -/
def gauge (X : Currents U.va (-killingForm ℂ 𝔤)) (e : Module.Basis ι ℂ 𝔤) (W : Space N)
    (F : Family ι W.va) : Gauge e (ghosts U W F) where
  nonneg := (U.tensor W).pos.int
  K a := X.K (e a) ⊗ₜ[ℂ] W.va.vacuum
  even a := TensorVA.tmul_mem_tenParity U.va W.va (X.even _) W.va.vacuum_parity
  wt a := by simpa only [add_zero] using!
    tmul_mem_tenGrading_add U.va W.va (X.weight (e a)) W.va.vacuum_mem
  free i t a := bare U W F _ i t
  simple a j := by
    refine (tenY_left_unit U.va W.va _ _ _ (-0 - 1)).trans ?_
    rw [show U.va.Y (X.K (e a)) (-0 - 1) (X.K (e j)) = X.K ⁅e a, e j⁆ from X.simple _ _,
      basis_bracket e]
    simp only [map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  double a j := by
    refine (tenY_left_unit U.va W.va _ _ _ (-1 - 1)).trans ?_
    rw [show U.va.Y (X.K (e a)) (-1 - 1) (X.K (e j)) = _ from X.double _ _,
      ← TensorProduct.smul_tmul']
    rfl

variable (X : Currents U.va (-killingForm ℂ 𝔤)) (e : Module.Basis ι ℂ 𝔤) (F : Family ι W.va)

theorem gauge_K_tmul (a : ι) (m : ℤ) (x : M) (y : N) :
    mode ((U.tensor W).va.Y ((X.gauge e W F).K a)) m (x ⊗ₜ[ℂ] y) =
      mode (U.va.Y (X.K (e a))) m x ⊗ₜ[ℂ] y :=
  tenY_left_unit U.va W.va _ _ _ _

theorem adjointGhost_ghosts (a : ι) :
    adjointGhost e (ghosts U W F) a = U.va.vacuum ⊗ₜ[ℂ] adjointGhost e F a := by
  change ∑ i, ∑ j, adMatrix e a i j • mode ((U.tensor W).va.Y (U.va.vacuum ⊗ₜ[ℂ] F.ψ i)) (-1)
    (U.va.vacuum ⊗ₜ[ℂ] F.χ j) = U.va.vacuum ⊗ₜ[ℂ]
      ∑ i, ∑ j, adMatrix e a i j • mode (W.va.Y (F.ψ i)) (-1) (F.χ j)
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg _ (tenY_right_unit U.va W.va _ _ _)

/-- The BRST charge is not zero unless all matter currents vanish. -/
theorem gauge_Q_ne_zero (hW : W.va.vacuum ≠ 0) {x : 𝔤} (hx : X.K x ≠ 0) :
    (X.gauge e W F).Q ≠ 0 := by
  intro h
  refine hx (LinearMap.congr_fun (e.ext (f₂ := (0 : 𝔤 →ₗ[ℂ] M)) fun a => ?_) x)
  refine eq_zero_of_tensor_add hW (X.weight (e a)) (b := adjointGhost e F a) ?_
  rw [← adjointGhost_ghosts]
  exact ((X.gauge e W F).Q_b a).symm.trans (by rw [h, LinearMap.zero_apply])

/-- The general construction contains the one for affine actions. -/
theorem _root_.VOA.AffineGeneral.Gauging.Action.gauge_eq {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ}
    (D : LieData κ ι) (Z : Action U κ k) (hl : k = -(2 * D.h)) :
    Gauging.gauge D Z W F hl =
      (Z.currents.congr (by rw [D.killing, hl]; module)).gauge D.basis W F := rfl

/-- **Necessity of the anomaly condition.** Let a vertex superalgebra with nonzero vacuum contain
currents of any level that have no singular products with a family of ghosts. If a linear map acts
as an odd derivation on products with the antighosts, maps each antighost to the sum of the matter
and ghost currents, and kills these sums, then the level is minus the Killing form. -/
theorem level_eq {V : SuperVertexAlgebra M} {B : LinearMap.BilinForm ℂ 𝔤} (Z : Currents V B)
    (e : Module.Basis ι ℂ 𝔤) (F : Family ι V)
    (hfree : ∀ i t x (m : ℤ), 0 ≤ m → mode (V.Y (F.gen i t)) m (Z.K x) = 0) (Q : End ℂ M)
    (hQ : ∀ a, Q (F.ψ a) = Z.K (e a) + adjointGhost e F a) (hsq : ∀ a, Q (Q (F.ψ a)) = 0)
    (hder : ∀ a x (m : ℤ), Q (mode (V.Y (F.ψ a)) m x) =
      mode (V.Y (Q (F.ψ a))) m x - mode (V.Y (F.ψ a)) m (Q x))
    (hne : V.vacuum ≠ 0) : B = -killingForm ℂ 𝔤 := by
  refine LinearMap.BilinForm.ext_basis e fun a j => ?_
  have mixed (x y) (m : ℤ) (hm : 0 ≤ m) :
      mode (V.Y (Z.K (e x))) m (adjointGhost e F y) = 0 := by
    change mode (V.Y (Z.K (e x))) m (∑ i, ∑ r, structureConstant e y r i •
      mode (V.Y (F.ψ i)) (-1) (F.χ r)) = 0
    simp only [map_sum, map_smul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    rw [Gauge.commute F.translation (F.odd i 0) (Z.even _) (hfree i 0 _),
      Gauge.swap F.translation (F.odd r 1) (Z.even _) (hfree r 1 _) m hm, map_zero, smul_zero]
  have mixed' (x y) : mode (V.Y (adjointGhost e F x)) 1 (Z.K (e y)) = 0 :=
    Gauge.swap F.translation (Z.even _) (F.even _) (mixed y x) 1 zero_le_one
  have h := hder a (Z.K (e j) + adjointGhost e F j) 1
  rw [← hQ j, hsq j, map_zero, sub_zero, hQ j, hQ a, map_add,
    show mode (V.Y (F.ψ a)) 1 (Z.K (e j)) = 0 from hfree a 0 _ 1 zero_le_one, zero_add,
    show mode (V.Y (F.ψ a)) 1 (adjointGhost e F j) = 0 from
      (F.reverse_ψ _ a 1 zero_le_one).trans (ite_eq_right one_ne_zero), map_zero, map_add, map_add,
    mode_add, LinearMap.add_apply, LinearMap.add_apply, Z.double, ghost_double,
    mixed _ _ 1 zero_le_one, mixed', add_zero, zero_add, ← add_smul] at h
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h.symm).resolve_right hne)

/-- In particular, a BRST complex whose differential maps each antighost to the sum of the matter
and ghost currents exists only if the level is minus the Killing form. -/
theorem level_eq_of_complex {V : SuperVertexAlgebra M} {B : LinearMap.BilinForm ℂ 𝔤}
    (Z : Currents V B) (e : Module.Basis ι ℂ 𝔤) (F : Family ι V)
    (hfree : ∀ i t x (m : ℤ), 0 ≤ m → mode (V.Y (F.gen i t)) m (Z.K x) = 0)
    (C : BRST.BRSTComplex V) (hC : ∀ a, C.Q (F.ψ a) = Z.K (e a) + adjointGhost e F a)
    (hne : V.vacuum ≠ 0) : B = -killingForm ℂ 𝔤 :=
  Z.level_eq e F hfree C.Q hC (fun _ => C.Q_apply_Q _) (fun a x m => by
    rw [C.Q_deriv, BRST.sgn, ParityGrading.parityInvol_odd _ (F.odd a 0), map_neg, mode_neg,
      LinearMap.neg_apply, sub_eq_add_neg]) hne

/-- The commutant of the gauge currents, placed in the BRST complex. -/
def insertion (hne : W.va.vacuum ≠ 0) : Gauge.Insertion (X.gauge e W F) X.commutant where
  embed := DSMor.unitEmbed W.va ∘ₗ X.commutant.subtype
  inj := (DSMor.unitEmbed_injective W.va hne).comp X.commutant.subtype_injective
  bare x := bare U W F _
  singlet x a m hm := by
    refine (X.gauge_K_tmul e F a m (x : M) W.va.vacuum).trans ?_
    rw [x.2 (e a) m hm, TensorProduct.zero_tmul]

end Currents

/-! ### The standard ghosts -/

namespace Currents

variable {n : ℕ} (X : Currents U.va (-killingForm ℂ 𝔤)) (e : Module.Basis (Fin n) ℂ 𝔤)
  (P : GhostPower n)

/-- The gauge datum with the standard ghosts. -/
abbrev standardGauge : Gauge e (ghosts U (ghostSpace P) P.fields) :=
  X.gauge e (ghostSpace P) P.fields

/-- The BRST charge is not zero unless all matter currents vanish. -/
theorem standardGauge_Q_ne_zero {x : 𝔤} (hx : X.K x ≠ 0) : (X.standardGauge e P).Q ≠ 0 :=
  X.gauge_Q_ne_zero (W := ghostSpace P) e P.fields P.nz hx

/-- **Uniqueness of the vacuum in relative cohomology.** If weight zero in the matter algebra
consists of the multiples of a nonzero vacuum, the same holds in relative cohomology. -/
theorem gauge_weight_zero (h0 : U.va.grading 0 ≤ Submodule.span ℂ {U.va.vacuum})
    (hne : U.va.vacuum ≠ 0) :
    (X.standardGauge e P).cohomology.vacuum ≠ 0 ∧
      (X.standardGauge e P).cohomology.grading 0 =
        Submodule.span ℂ {(X.standardGauge e P).cohomology.vacuum} := by
  have h : ∀ x ∈ (X.standardGauge e P).relative, x ∈ (U.tensor (ghostSpace P)).va.grading 0 →
      x ∈ Submodule.span ℂ {(U.tensor (ghostSpace P)).va.vacuum} := fun x hx hw =>
    weight_zero_clean P h0 hne hw (((X.standardGauge e P).mem_relative x).mp hx).1
  exact ⟨Gauge.cohomology_vacuum_ne_zero _ h
    (Space.tensor_vacuum_ne_zero (W := ghostSpace P) hne P.nz), Gauge.cohomology_weight_zero _ h⟩

end Currents

end
end VOA.AffineGeneral.Gauging
