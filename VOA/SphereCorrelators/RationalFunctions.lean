/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Rational functions of `n` points

Genus-zero correlation functions of `n` insertions take their values in the field
`MvRat n = ℂ(z₀, …, z_{n-1})` of rational functions in the `n` positions.

## Main definitions

* `zVar n i`, `zDiff n i j`, `zPole n i j m`: the coordinate `zᵢ`, the difference `zᵢ - zⱼ`, and the
  pole `(zᵢ - zⱼ)⁻¹ ^ (m + 1)`.
* `renameRat f`: the map of `ℂ`-algebras induced by an injective relabeling `f : Fin m ↪ Fin n` of
  the points.  Two cases have names: `shift0` makes room for a new point in position `0`, and
  `permAct` is the action of the symmetric group.
* `pderivRat i`: the derivation `∂/∂zᵢ` of `MvRat n`, the term of first order in the Taylor
  expansion.
* `MvRat.constEquiv`: the rational functions of no variables are the complex numbers.

## Main statements

* `MvRat.algHom_ext`, `MvRat.eq_zero_of_leibniz`, `MvRat.map_derivation_eq`: homomorphisms and
  derivations on `MvRat n` are determined by their values on the coordinates.
-/

open scoped BigOperators

namespace VOA.SphereCorrelators

/-! ## The field of rational functions -/

/-- The field `ℂ(z₀, …, z_{n-1})` of rational functions in `n` variables. -/
abbrev MvRat (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℂ)

/-- The canonical embedding `ℂ[z₀, …, z_{n-1}] ↪ MvRat n`. -/
noncomputable abbrev polyToRat (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvRat n :=
  IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ) (MvRat n)

/-- The `i`-th coordinate `zᵢ ∈ MvRat n`. -/
noncomputable def zVar (n : ℕ) (i : Fin n) : MvRat n :=
  polyToRat n (MvPolynomial.X i)

/-- The coordinate difference `zᵢ - zⱼ ∈ MvRat n`. -/
noncomputable def zDiff (n : ℕ) (i j : Fin n) : MvRat n :=
  zVar n i - zVar n j

/-- The `(m + 1)`-th order pole `(zᵢ - zⱼ)⁻¹ ^ (m + 1) ∈ MvRat n`. -/
noncomputable def zPole (n : ℕ) (i j : Fin n) (m : ℕ) : MvRat n :=
  (zDiff n i j)⁻¹ ^ (m + 1)

theorem polyToRat_injective (n : ℕ) : Function.Injective (polyToRat n) :=
  IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRat n)

theorem zDiff_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : zDiff n i j ≠ 0 := by
  intro h
  have hsub : polyToRat n (MvPolynomial.X i - MvPolynomial.X j) = 0 := by
    simpa [zDiff, zVar, map_sub] using h
  have hpoly : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) - MvPolynomial.X j = 0 :=
    polyToRat_injective n (by simpa using hsub)
  have heval := congrArg (MvPolynomial.eval (fun k : Fin n => if k = i then (1 : ℂ) else 0)) hpoly
  simp [hij.symm] at heval

theorem zPole_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m : ℕ) : zPole n i j m ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (zDiff_ne_zero hij))

theorem zDiff_antisymm (n : ℕ) (i j : Fin n) : zDiff n j i = -zDiff n i j := by
  simp [zDiff]

theorem zPole_swap (n : ℕ) (i j : Fin n) (m : ℕ) :
    zPole n j i m = (-1 : ℂ) ^ (m + 1) • zPole n i j m := by
  unfold zPole
  rw [zDiff_antisymm, inv_neg, neg_eq_neg_one_mul, mul_pow, Algebra.smul_def]
  simp

/-! ## Rational functions are determined by the coordinates -/

/-- Two homomorphisms of `ℂ`-algebras out of `MvRat n` are equal if they agree on the
coordinates. -/
theorem MvRat.algHom_ext {n : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A] {f g : MvRat n →ₐ[ℂ] A}
    (h : ∀ i, f (zVar n i) = g (zVar n i)) : f = g :=
  IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial (Fin n) ℂ))
    (MvPolynomial.algHom_ext h)

/-- A subalgebra of `MvRat n` that contains the coordinates and the inverses of its elements
contains every rational function. -/
theorem MvRat.mem_of_inv_mem {n : ℕ} {A : Subalgebra ℂ (MvRat n)} (hvar : ∀ i, zVar n i ∈ A)
    (hinv : ∀ f ∈ A, f⁻¹ ∈ A) (f : MvRat n) : f ∈ A := by
  have hpoly (p : MvPolynomial (Fin n) ℂ) : polyToRat n p ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show polyToRat n (MvPolynomial.C a) = algebraMap ℂ (MvRat n) a by simp [polyToRat]]
      exact A.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact A.mul_mem hp (hvar i)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ) f
  rw [div_eq_mul_inv]
  exact A.mul_mem (hpoly a) (hinv _ (hpoly b))

/-- The rational functions of no variables are the complex numbers. -/
noncomputable def MvRat.constEquiv : MvRat 0 ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ (MvRat 0)) ⟨(algebraMap ℂ (MvRat 0)).injective, fun f =>
    Algebra.mem_bot.mp (MvRat.mem_of_inv_mem (A := ⊥) (fun i => i.elim0) (fun f hf => by
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hf
      exact Algebra.mem_bot.mpr ⟨c⁻¹, map_inv₀ _ c⟩) f)⟩).symm

/-- An additive map from `MvRat n` to a field that satisfies the Leibniz rule and vanishes on the
constants and on the coordinates is zero. -/
theorem MvRat.eq_zero_of_leibniz {n : ℕ} {K : Type*} [Field K] (φ : MvRat n →+* K)
    (E : MvRat n →+ K) (hE : ∀ x y, E (x * y) = φ x * E y + φ y * E x)
    (hC : ∀ c : ℂ, E (algebraMap ℂ (MvRat n) c) = 0) (hvar : ∀ i, E (zVar n i) = 0)
    (f : MvRat n) : E f = 0 := by
  let A : Subalgebra ℂ (MvRat n) :=
    { carrier := {f | E f = 0}
      algebraMap_mem' := hC
      add_mem' := fun {x y} (hx : E x = 0) (hy : E y = 0) => by
        change E (x + y) = 0
        rw [map_add, hx, hy, add_zero]
      mul_mem' := fun {x y} (hx : E x = 0) (hy : E y = 0) => by
        change E (x * y) = 0
        rw [hE, hx, hy, mul_zero, mul_zero, add_zero] }
  refine MvRat.mem_of_inv_mem (A := A) hvar (fun x (hx : E x = 0) => ?_) f
  change E x⁻¹ = 0
  rcases eq_or_ne x 0 with rfl | h0
  · rw [inv_zero, map_zero]
  have h := hE x x⁻¹
  rw [mul_inv_cancel₀ h0, hx, mul_zero, add_zero, ← map_one (algebraMap ℂ (MvRat n)), hC] at h
  exact (mul_eq_zero.mp h.symm).resolve_left ((map_ne_zero φ).mpr h0)

/-! ## Relabeling the points -/

/-- A homomorphism of `ℂ`-algebras is `ℂ`-linear.  This form of `map_smul` avoids a search for
scalar actions on `MvRat n`, which has several equal ones. -/
theorem algHom_rat_smul {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (c : ℂ) (x : A) : f (c • x) = c • f x := by
  rw [Algebra.smul_def, map_mul, f.commutes, ← Algebra.smul_def]

/-- The map `zᵢ ↦ z_{f i}` of `ℂ`-algebras from `MvRat m` to `MvRat n`, for an injective map `f` of
the labels of the points. -/
noncomputable def renameRat {m n : ℕ} (f : Fin m ↪ Fin n) : MvRat m →ₐ[ℂ] MvRat n :=
  IsFractionRing.liftAlgHom
    (g := (polyToRat n).comp (MvPolynomial.rename (R := ℂ) f))
    ((polyToRat_injective n).comp (MvPolynomial.rename_injective f f.injective))

@[simp]
theorem renameRat_poly {m n : ℕ} (f : Fin m ↪ Fin n) (p : MvPolynomial (Fin m) ℂ) :
    renameRat f (polyToRat m p) = polyToRat n (MvPolynomial.rename f p) := by
  unfold renameRat
  exact IsLocalization.lift_eq _ p

@[simp]
theorem renameRat_zVar {m n : ℕ} (f : Fin m ↪ Fin n) (i : Fin m) :
    renameRat f (zVar m i) = zVar n (f i) := by
  rw [zVar, zVar, renameRat_poly, MvPolynomial.rename_X]

@[simp]
theorem renameRat_zDiff {m n : ℕ} (f : Fin m ↪ Fin n) (i j : Fin m) :
    renameRat f (zDiff m i j) = zDiff n (f i) (f j) := by
  simp [zDiff]

@[simp]
theorem renameRat_zPole {m n : ℕ} (f : Fin m ↪ Fin n) (i j : Fin m) (k : ℕ) :
    renameRat f (zPole m i j k) = zPole n (f i) (f j) k := by
  simp [zPole, map_pow, map_inv₀]

theorem renameRat_id (n : ℕ) :
    renameRat (Function.Embedding.refl (Fin n)) = AlgHom.id ℂ (MvRat n) :=
  MvRat.algHom_ext fun i => by simp

theorem renameRat_comp {l m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin l ↪ Fin m) :
    (renameRat g).comp (renameRat f) = renameRat (f.trans g) :=
  MvRat.algHom_ext fun i => by simp

/-- The shift `zᵢ ↦ zᵢ₊₁` from `MvRat n` to `MvRat (n + 1)`; the image does not depend on `z₀`. -/
noncomputable def shift0 (n : ℕ) : MvRat n →ₐ[ℂ] MvRat (n + 1) :=
  renameRat ⟨Fin.succ, Fin.succ_injective n⟩

@[simp]
theorem shift0_zVar (n : ℕ) (i : Fin n) : shift0 n (zVar n i) = zVar (n + 1) i.succ := by
  simp [shift0]

@[simp]
theorem shift0_zDiff (n : ℕ) (i j : Fin n) :
    shift0 n (zDiff n i j) = zDiff (n + 1) i.succ j.succ := by
  simp [shift0]

@[simp]
theorem shift0_zPole (n : ℕ) (i j : Fin n) (k : ℕ) :
    shift0 n (zPole n i j k) = zPole (n + 1) i.succ j.succ k := by
  simp [shift0]

/-- Action of a coordinate permutation `σ ∈ S_n` on `MvRat n`: `zᵢ ↦ z_{σ i}`. -/
noncomputable def permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) : MvRat n →ₐ[ℂ] MvRat n :=
  renameRat σ.toEmbedding

@[simp]
theorem permAct_zVar {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAct σ (zVar n i) = zVar n (σ i) := by
  simp [permAct]

@[simp]
theorem permAct_zDiff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permAct σ (zDiff n i j) = zDiff n (σ i) (σ j) := by
  simp [permAct]

@[simp]
theorem permAct_zPole {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) (k : ℕ) :
    permAct σ (zPole n i j k) = zPole n (σ i) (σ j) k := by
  simp [permAct]

theorem permAct_one (n : ℕ) : permAct (1 : Equiv.Perm (Fin n)) = AlgHom.id ℂ (MvRat n) := by
  have h1 : (1 : Equiv.Perm (Fin n)).toEmbedding = Function.Embedding.refl (Fin n) := by
    ext i; rfl
  rw [permAct, h1, renameRat_id]

theorem permAct_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permAct (σ * τ) = (permAct σ).comp (permAct τ) := by
  rw [permAct, permAct, permAct, renameRat_comp]
  rfl

theorem permAct_mul_apply {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : MvRat n) :
    permAct (σ * τ) x = permAct σ (permAct τ x) :=
  DFunLike.congr_fun (permAct_mul σ τ) x

@[simp]
theorem permAct_swap_swap {n : ℕ} (i j : Fin n) (x : MvRat n) :
    permAct (Equiv.swap i j) (permAct (Equiv.swap i j) x) = x := by
  rw [← permAct_mul_apply, Equiv.swap_mul_self, permAct_one, AlgHom.id_apply]

/-! ## Partial derivatives -/

variable {n : ℕ}

/-- The first-order Taylor expansion `f ↦ f + ε ∂f/∂zᵢ` of polynomials. -/
private noncomputable def taylorPoly (i : Fin n) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] DualNumber (MvRat n) :=
  MvPolynomial.aeval fun j =>
    TrivSqZeroExt.inl (zVar n j) + TrivSqZeroExt.inr (if j = i then 1 else 0)

private theorem fst_taylorPoly (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    (taylorPoly i p).fst = polyToRat n p := by
  have h : (TrivSqZeroExt.fstHom ℂ (MvRat n) (MvRat n)).comp (taylorPoly i) = polyToRat n :=
    MvPolynomial.algHom_ext fun j => by
      simp only [AlgHom.comp_apply, taylorPoly, MvPolynomial.aeval_X, TrivSqZeroExt.fstHom_apply,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rfl
  exact DFunLike.congr_fun h p

/-- The first-order Taylor expansion `f ↦ f + ε ∂f/∂zᵢ` of rational functions.  A nonzero
polynomial has an invertible expansion, because its term of order zero is invertible. -/
private noncomputable def taylorHom (i : Fin n) : MvRat n →ₐ[ℂ] DualNumber (MvRat n) :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin n) ℂ)) (f := taylorPoly i)
    fun s => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr <| by
      rw [fst_taylorPoly]
      exact IsLocalization.map_units (MvRat n) s

private theorem taylorHom_zVar (i j : Fin n) : taylorHom i (zVar n j) =
    TrivSqZeroExt.inl (zVar n j) + TrivSqZeroExt.inr (if j = i then 1 else 0) :=
  (IsLocalization.lift_eq _ (MvPolynomial.X j)).trans (MvPolynomial.aeval_X _ j)

private theorem fst_taylorHom (i : Fin n) (f : MvRat n) : (taylorHom i f).fst = f := by
  have h : (TrivSqZeroExt.fstHom ℂ (MvRat n) (MvRat n)).comp (taylorHom i) =
      AlgHom.id ℂ (MvRat n) := MvRat.algHom_ext fun j => by
    rw [AlgHom.comp_apply, taylorHom_zVar, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, AlgHom.id_apply]
  exact DFunLike.congr_fun h f

/-- The derivative `∂/∂zᵢ` of rational functions. -/
noncomputable def pderivRat (i : Fin n) : Derivation ℂ (MvRat n) (MvRat n) :=
  Derivation.mk'
    ((TrivSqZeroExt.sndHom (MvRat n) (MvRat n)).restrictScalars ℂ ∘ₗ (taylorHom i).toLinearMap)
    fun f g => by
      change (taylorHom i (f * g)).snd = f • (taylorHom i g).snd + g • (taylorHom i f).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, fst_taylorHom, fst_taylorHom, op_smul_eq_smul]

@[simp]
theorem pderivRat_zVar (i j : Fin n) : pderivRat i (zVar n j) = if j = i then 1 else 0 := by
  change (taylorHom i (zVar n j)).snd = _
  rw [taylorHom_zVar, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    zero_add]

@[simp]
theorem pderivRat_zDiff (k i j : Fin n) :
    pderivRat k (zDiff n i j) = (if i = k then 1 else 0) - if j = k then 1 else 0 := by
  rw [zDiff, map_sub, pderivRat_zVar, pderivRat_zVar]

/-- The derivatives of a pole. -/
theorem pderivRat_zPole (k i j : Fin n) (m : ℕ) :
    pderivRat k (zPole n i j m) =
      -((m + 1 : ℕ) : ℂ) • (zPole n i j (m + 1) * pderivRat k (zDiff n i j)) := by
  rw [zPole, Derivation.leibniz_pow, Derivation.leibniz_inv, Nat.add_sub_cancel, zPole,
    neg_smul ((m + 1 : ℕ) : ℂ), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

theorem pderivRat_zPole_left {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    pderivRat i (zPole n i j m) = -((m + 1 : ℕ) : ℂ) • zPole n i j (m + 1) := by
  rw [pderivRat_zPole, pderivRat_zDiff, ite_eq_left rfl, ite_eq_right hij.symm, sub_zero, mul_one]

/-- A map to a field with a derivation `δ` that is compatible with the derivations on the
coordinates is compatible with them on all rational functions. -/
theorem MvRat.map_derivation_eq {K : Type*} [Field K] (φ : MvRat n →+* K)
    (D : Derivation ℂ (MvRat n) (MvRat n)) (δ : K →+ K)
    (hδ : ∀ x y, δ (x * y) = x * δ y + y * δ x)
    (hC : ∀ c : ℂ, δ (φ (algebraMap ℂ (MvRat n) c)) = 0)
    (h : ∀ i, φ (D (zVar n i)) = δ (φ (zVar n i))) (f : MvRat n) : φ (D f) = δ (φ f) :=
  sub_eq_zero.mp <| MvRat.eq_zero_of_leibniz φ
    (φ.toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom - δ.comp φ.toAddMonoidHom)
    (fun x y => by
      change φ (D (x * y)) - δ (φ (x * y)) = φ x * (φ (D y) - δ (φ y)) + φ y * (φ (D x) - δ (φ x))
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, hδ]
      ring)
    (fun c => by
      change φ (D (algebraMap ℂ _ c)) - δ (φ (algebraMap ℂ _ c)) = 0
      rw [D.map_algebraMap, map_zero, hC, sub_zero])
    (fun i => sub_eq_zero.mpr (h i)) f

/-- A function that does not depend on the coordinate `z_k` has the derivative zero. -/
theorem pderivRat_renameRat_not_mem {m n : ℕ} (f : Fin m ↪ Fin n) (k : Fin n)
    (hk : ∀ i : Fin m, f i ≠ k) (x : MvRat m) :
    pderivRat k (renameRat f x) = 0 :=
  MvRat.eq_zero_of_leibniz (renameRat f).toRingHom
    ((pderivRat k).toLinearMap ∘ₗ (renameRat f).toLinearMap).toAddMonoidHom
    (fun x y => by simp) (fun c => by simp) (fun i => by simp [hk i]) x

/-- The derivatives are compatible with a relabeling of the coordinates. -/
theorem pderivRat_renameRat_apply {m n : ℕ} (f : Fin m ↪ Fin n) (i : Fin m) (x : MvRat m) :
    pderivRat (f i) (renameRat f x) = renameRat f (pderivRat i x) := by
  refine (MvRat.map_derivation_eq (renameRat f).toRingHom (pderivRat i)
    (pderivRat (f i)).toLinearMap.toAddMonoidHom (fun x y => (pderivRat (f i)).leibniz x y)
    (fun c => ?_) (fun j => ?_) x).symm
  · change pderivRat (f i) (renameRat f (algebraMap ℂ _ c)) = 0
    rw [AlgHom.commutes, Derivation.map_algebraMap]
  · change renameRat f (pderivRat i (zVar m j)) = pderivRat (f i) (renameRat f (zVar m j))
    rw [renameRat_zVar, pderivRat_zVar, pderivRat_zVar, apply_ite (renameRat f), map_one, map_zero]
    exact if_congr f.injective.eq_iff.symm rfl rfl

theorem pderivRat_shift0_zero {n : ℕ} (x : MvRat n) :
    pderivRat (0 : Fin (n + 1)) (shift0 n x) = 0 :=
  pderivRat_renameRat_not_mem ⟨Fin.succ, Fin.succ_injective n⟩ (0 : Fin (n + 1))
    (fun i => Fin.succ_ne_zero i) x

theorem pderivRat_shift0_succ {n : ℕ} (i : Fin n) (x : MvRat n) :
    pderivRat i.succ (shift0 n x) = shift0 n (pderivRat i x) :=
  pderivRat_renameRat_apply ⟨Fin.succ, Fin.succ_injective n⟩ i x

theorem pderivRat_permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : MvRat n) :
    pderivRat (σ i) (permAct σ x) = permAct σ (pderivRat i x) :=
  pderivRat_renameRat_apply σ.toEmbedding i x

end VOA.SphereCorrelators
