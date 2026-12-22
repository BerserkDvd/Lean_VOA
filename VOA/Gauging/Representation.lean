/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Matter representations and their trace forms

The matter content of a gauged system is a representation `ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E` preserving a
bilinear form. This file has the usual ways to build one, with the trace form of each, since the
anomaly depends on the representation only through its trace form.

## Main definitions and results

* `traceForm`: `(x, y) ↦ tr (ρ x ρ y)`. For the adjoint representation it is the Killing form.
* `trace_mul_eq_zero_of_perfect`: for perfect `𝔤` the traces `tr (ρ x B)` vanish for every `B` that
  commutes with the representation.
* `Preserves`: infinitesimal invariance of a bilinear form.
* `sumRep`, `dualRep`, `copiesRep`: direct sums, duals, and several copies of a representation.
* `cotangentRep`, `cotangentForm`: the representation on `R ⊕ R*` and its symplectic form. This is
  the matter content of beta-gamma systems valued in a representation `R`.
* `traceForm_cotangentRep`: the trace form of `R ⊕ R*` is twice that of `R`.
* `orthogonalSum`, `LinearMap.BilinForm.Nondegenerate.tmul`, `isAlt_tmul`: forms on sums and
  tensor products.
* `flavorRep`: symmetries of the multiplicity space, which commute with the gauge algebra.
-/

namespace VOA.AffineGeneral.Gauging

open Module (End Dual finrank)
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {E F S : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup S] [Module ℂ S]

/-! ### Trace forms -/

/-- The trace form of a representation. -/
def traceForm (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) : LinearMap.BilinForm ℂ 𝔤 :=
  ((LinearMap.mul ℂ (End ℂ E)).compl₁₂ (ρ : 𝔤 →ₗ[ℂ] End ℂ E) (ρ : 𝔤 →ₗ[ℂ] End ℂ E)).compr₂
    (LinearMap.trace ℂ E)

theorem traceForm_apply (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (x y : 𝔤) :
    traceForm ρ x y = LinearMap.trace ℂ E (ρ x * ρ y) := rfl

/-- For a Lie module this is Mathlib's trace form. -/
theorem traceForm_toEnd [LieRingModule 𝔤 E] [LieModule ℂ 𝔤 E] :
    traceForm (LieModule.toEnd ℂ 𝔤 E) = LieModule.traceForm ℂ 𝔤 E := rfl

theorem traceForm_ad : traceForm (LieAlgebra.ad ℂ 𝔤) = killingForm ℂ 𝔤 := rfl

/-- If `𝔤` is perfect, an endomorphism that commutes with a representation has vanishing mixed
traces with it. -/
theorem trace_mul_eq_zero_of_perfect (h : LieModule.lowerCentralSeries ℂ 𝔤 𝔤 1 = ⊤)
    (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) {B : End ℂ E} (hB : ∀ x, Commute (ρ x) B) (x : 𝔤) :
    LinearMap.trace ℂ E (ρ x * B) = 0 := by
  have hx : x ∈ Submodule.span ℂ {z | ∃ y ∈ (⊤ : LieIdeal ℂ 𝔤), ∃ w ∈ (⊤ : LieSubmodule ℂ 𝔤 𝔤),
      ⁅y, w⁆ = z} := by
    rw [← LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact (h ▸ LieSubmodule.mem_top x : x ∈ LieModule.lowerCentralSeries ℂ 𝔤 𝔤 1)
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, -, w, -, rfl⟩ := hz
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_mul, map_sub, mul_assoc,
      (hB w).eq, ← mul_assoc, LinearMap.trace_mul_comm ℂ (ρ y * B), ← mul_assoc, sub_self]
  | zero => rw [map_zero, zero_mul, map_zero]
  | add y z _ _ hy hz => rw [map_add, add_mul, map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, smul_mul_assoc, map_smul, hy, smul_zero]

/-! ### Constructions -/

/-- Infinitesimal invariance of a bilinear form. -/
def Preserves (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (ω : LinearMap.BilinForm ℂ E) : Prop :=
  ∀ x u v, ω (ρ x u) v = -ω u (ρ x v)

/-- The representation acts by skew-adjoint endomorphisms. -/
theorem preserves_iff_isSkewAdjoint {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {ω : LinearMap.BilinForm ℂ E} :
    Preserves ρ ω ↔ ∀ x, ω.IsSkewAdjoint (ρ x) := by
  simp only [Preserves, LinearMap.IsSkewAdjoint, LinearMap.IsAdjointPair, Pi.neg_apply, map_neg]

/-- The direct sum of two representations. -/
def sumRep (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (σ : 𝔤 →ₗ⁅ℂ⁆ End ℂ F) : 𝔤 →ₗ⁅ℂ⁆ End ℂ (E × F) where
  toFun x := (ρ x).prodMap (σ x)
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' c x := by rw [map_smul, map_smul]; rfl
  map_lie' {x y} := by rw [LieHom.map_lie, LieHom.map_lie]; rfl

@[simp] theorem sumRep_apply (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (σ : 𝔤 →ₗ⁅ℂ⁆ End ℂ F) (x : 𝔤) :
    sumRep ρ σ x = (ρ x).prodMap (σ x) := rfl

/-- The dual representation. -/
def dualRep (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) : 𝔤 →ₗ⁅ℂ⁆ End ℂ (Dual ℂ E) where
  toFun x := -Dual.transpose (ρ x)
  map_add' x y := by rw [map_add, map_add, neg_add]
  map_smul' c x := by rw [map_smul, map_smul, smul_neg, RingHom.id_apply]
  map_lie' {x y} := by
    refine LinearMap.ext fun φ => LinearMap.ext fun u => ?_
    change -φ (ρ ⁅x, y⁆ u) = - -φ (ρ y (ρ x u)) - - -φ (ρ x (ρ y u))
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply, map_sub,
      Module.End.mul_apply, Module.End.mul_apply]
    ring

@[simp] theorem dualRep_apply (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (x : 𝔤) (φ : Dual ℂ E) (u : E) :
    dualRep ρ x φ u = -φ (ρ x u) := rfl

/-- Copies of a representation, labelled by a multiplicity space on which `𝔤` acts trivially. -/
def copiesRep (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (S : Type*) [AddCommGroup S] [Module ℂ S] :
    𝔤 →ₗ⁅ℂ⁆ End ℂ (E ⊗[ℂ] S) :=
  (Module.End.rTensorAlgHom ℂ E S).toLieHom.comp ρ

@[simp] theorem copiesRep_tmul (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (x : 𝔤) (u : E) (s : S) :
    copiesRep ρ S x (u ⊗ₜ[ℂ] s) = ρ x u ⊗ₜ[ℂ] s := rfl

section Trace

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ S]
  (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (σ : 𝔤 →ₗ⁅ℂ⁆ End ℂ F)

theorem traceForm_sumRep : traceForm (sumRep ρ σ) = traceForm ρ + traceForm σ := by
  refine LinearMap.ext₂ fun x y => ?_
  exact LinearMap.trace_prodMap' (ρ x * ρ y) (σ x * σ y)

theorem traceForm_dualRep : traceForm (dualRep ρ) = traceForm ρ := by
  refine LinearMap.ext₂ fun x y => ?_
  have h : dualRep ρ x * dualRep ρ y = Dual.transpose (R := ℂ) (ρ y * ρ x) :=
    LinearMap.ext fun φ => LinearMap.ext fun u => neg_neg (φ (ρ y (ρ x u)))
  rw [traceForm_apply, h, LinearMap.trace_transpose', LinearMap.trace_mul_comm]
  rfl

theorem traceForm_copiesRep :
    traceForm (copiesRep ρ S) = (finrank ℂ S : ℂ) • traceForm ρ := by
  refine LinearMap.ext₂ fun x y => ?_
  have h : copiesRep ρ S x * copiesRep ρ S y = TensorProduct.map (ρ x * ρ y) (1 : End ℂ S) :=
    (LinearMap.rTensor_mul S (ρ x) (ρ y)).symm
  rw [traceForm_apply, h, LinearMap.trace_tensorProduct', LinearMap.trace_one, mul_comm]
  rfl

end Trace

/-! ### Forms on sums and tensor products -/

/-- The orthogonal sum of two bilinear forms. -/
def orthogonalSum (ω : LinearMap.BilinForm ℂ E) (η : LinearMap.BilinForm ℂ F) :
    LinearMap.BilinForm ℂ (E × F) :=
  ω.compl₁₂ (LinearMap.fst ℂ E F) (LinearMap.fst ℂ E F) +
    η.compl₁₂ (LinearMap.snd ℂ E F) (LinearMap.snd ℂ E F)

section Forms

variable {ω : LinearMap.BilinForm ℂ E} {η : LinearMap.BilinForm ℂ F}

@[simp] theorem orthogonalSum_apply (u v : E × F) :
    orthogonalSum ω η u v = ω u.1 v.1 + η u.2 v.2 := rfl

theorem isAlt_orthogonalSum (hω : ω.IsAlt) (hη : η.IsAlt) : (orthogonalSum ω η).IsAlt := fun u => by
  rw [orthogonalSum_apply, hω, hη, add_zero]

theorem nondegenerate_orthogonalSum (hω : ω.Nondegenerate) (hη : η.Nondegenerate) :
    (orthogonalSum ω η).Nondegenerate := by
  refine ⟨fun u h => Prod.ext (hω.1 _ fun v => ?_) (hη.1 _ fun v => ?_),
    fun u h => Prod.ext (hω.2 _ fun v => ?_) (hη.2 _ fun v => ?_)⟩
  · simpa using h (v, 0)
  · simpa using h (0, v)
  · simpa using h (v, 0)
  · simpa using h (0, v)

theorem Preserves.sum {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {σ : 𝔤 →ₗ⁅ℂ⁆ End ℂ F} (hρ : Preserves ρ ω)
    (hσ : Preserves σ η) : Preserves (sumRep ρ σ) (orthogonalSum ω η) := fun x u v => by
  change ω (ρ x u.1) v.1 + η (σ x u.2) v.2 = -(ω u.1 (ρ x v.1) + η u.2 (σ x v.2))
  rw [hρ, hσ, neg_add]

/-- The tensor product of nondegenerate forms is nondegenerate. -/
theorem _root_.LinearMap.BilinForm.Nondegenerate.tmul [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ F] (hω : ω.Nondegenerate) (hη : η.Nondegenerate) :
    (LinearMap.BilinForm.tmul ω η).Nondegenerate := by
  classical
  let b := Module.finBasis ℂ E
  let c := Module.finBasis ℂ F
  let d := (ω.dualBasis hω b).tensorProduct (η.dualBasis hη c)
  have hb (i k) : ω (ω.dualBasis hω b i) (b k) = if k = i then 1 else 0 :=
    LinearMap.BilinForm.apply_dualBasis_left ..
  have hc (j l) : η (η.dualBasis hη c j) (c l) = if l = j then 1 else 0 :=
    LinearMap.BilinForm.apply_dualBasis_left ..
  have left (k l) (z : E ⊗[ℂ] F) :
      LinearMap.BilinForm.tmul ω η z (b k ⊗ₜ[ℂ] c l) = d.repr z (k, l) := by
    refine LinearMap.congr_fun (f := (LinearMap.BilinForm.tmul ω η).flip (b k ⊗ₜ[ℂ] c l))
      (g := d.coord (k, l)) (d.ext fun ⟨i, j⟩ => ?_) z
    rw [LinearMap.flip_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Module.Basis.tensorProduct_apply, LinearMap.BilinForm.tensorDistrib_tmul, hb, hc,
      Finsupp.single_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, ← ite_and]
    exact if_congr (by rw [Prod.mk.injEq]; tauto) rfl rfl
  have right (i j) (z : E ⊗[ℂ] F) : LinearMap.BilinForm.tmul ω η
      (ω.dualBasis hω b i ⊗ₜ[ℂ] η.dualBasis hη c j) z = (b.tensorProduct c).repr z (i, j) := by
    refine LinearMap.congr_fun (g := (b.tensorProduct c).coord (i, j))
      ((b.tensorProduct c).ext fun ⟨k, l⟩ => ?_) z
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.tensorProduct_apply,
      LinearMap.BilinForm.tensorDistrib_tmul, hb, hc, Finsupp.single_apply, smul_eq_mul, ite_mul,
      one_mul, zero_mul, ← ite_and]
    exact if_congr (by rw [Prod.mk.injEq]; tauto) rfl rfl
  refine ⟨fun z h => d.ext_elem_iff.mpr fun ⟨k, l⟩ => ?_,
    fun z h => (b.tensorProduct c).ext_elem_iff.mpr fun ⟨i, j⟩ => ?_⟩
  · rw [← left, h, map_zero, Finsupp.zero_apply]
  · rw [← right, h, map_zero, Finsupp.zero_apply]

/-- An alternating form tensored with a symmetric form is alternating. -/
theorem isAlt_tmul (hω : ω.IsAlt) (hη : η.IsSymm) : (LinearMap.BilinForm.tmul ω η).IsAlt := by
  have h (z w : E ⊗[ℂ] F) : LinearMap.BilinForm.tmul ω η z w =
      -LinearMap.BilinForm.tmul ω η w z := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, map_add, LinearMap.add_apply, hz, hz', neg_add]
    | tmul u s =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => rw [map_add, map_add, LinearMap.add_apply, hw, hw', neg_add]
      | tmul v t =>
        rw [LinearMap.BilinForm.tensorDistrib_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
          ← hω.neg_eq, hη.eq s t, smul_neg]
  exact fun z => self_eq_neg.mp (h z z)

/-- A symmetric form tensored with an alternating form is alternating. -/
theorem isAlt_tmul_of_isSymm (hω : ω.IsSymm) (hη : η.IsAlt) :
    (LinearMap.BilinForm.tmul ω η).IsAlt := by
  have h (z w : E ⊗[ℂ] F) : LinearMap.BilinForm.tmul ω η z w =
      LinearMap.BilinForm.tmul η ω (TensorProduct.comm ℂ E F z) (TensorProduct.comm ℂ E F w) := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
    | tmul u s =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => simp only [map_add, hw, hw']
      | tmul v t =>
        rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul,
          LinearMap.BilinForm.tensorDistrib_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
          smul_eq_mul, smul_eq_mul, mul_comm]
  exact fun z => (h z z).trans (isAlt_tmul hη hω _)

end Forms

section Copies

variable {𝔣 : Type*} [LieRing 𝔣] [LieAlgebra ℂ 𝔣] {ω : LinearMap.BilinForm ℂ E}
  {η : LinearMap.BilinForm ℂ S}

/-- The action of an algebra of flavour symmetries on the multiplicity space. -/
def flavorRep (E : Type*) [AddCommGroup E] [Module ℂ E] (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S) :
    𝔣 →ₗ⁅ℂ⁆ End ℂ (E ⊗[ℂ] S) :=
  (Module.End.lTensorAlgHom ℂ S E).toLieHom.comp σ

@[simp] theorem flavorRep_tmul (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S) (x : 𝔣) (u : E) (s : S) :
    flavorRep E σ x (u ⊗ₜ[ℂ] s) = u ⊗ₜ[ℂ] σ x s := rfl

theorem Preserves.copies {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} (hρ : Preserves ρ ω)
    (η : LinearMap.BilinForm ℂ S) :
    Preserves (copiesRep ρ S) (LinearMap.BilinForm.tmul ω η) := fun x z w => by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz', neg_add]
  | tmul u s =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hw, hw', neg_add]
    | tmul v t =>
      rw [copiesRep_tmul, copiesRep_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
        LinearMap.BilinForm.tensorDistrib_tmul, hρ, smul_neg]

theorem Preserves.flavor {σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S} (hσ : Preserves σ η)
    (ω : LinearMap.BilinForm ℂ E) :
    Preserves (flavorRep E σ) (LinearMap.BilinForm.tmul ω η) := fun x z w => by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz', neg_add]
  | tmul u s =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hw, hw', neg_add]
    | tmul v t =>
      rw [flavorRep_tmul, flavorRep_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
        LinearMap.BilinForm.tensorDistrib_tmul, hσ, neg_smul]

/-- Gauge and flavour transformations commute. -/
theorem copiesRep_mul_flavorRep (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S) (x : 𝔤) (y : 𝔣) :
    copiesRep ρ S x * flavorRep E σ y = TensorProduct.map (ρ x) (σ y) :=
  TensorProduct.ext' fun _ _ => rfl

theorem flavorRep_mul_copiesRep (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S) (x : 𝔤) (y : 𝔣) :
    flavorRep E σ y * copiesRep ρ S x = TensorProduct.map (ρ x) (σ y) :=
  TensorProduct.ext' fun _ _ => rfl

theorem commute_copiesRep_flavorRep (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S) (x : 𝔤)
    (y : 𝔣) : Commute (copiesRep ρ S x) (flavorRep E σ y) :=
  (copiesRep_mul_flavorRep ρ σ x y).trans (flavorRep_mul_copiesRep ρ σ x y).symm

theorem trace_copiesRep_mul_flavorRep [FiniteDimensional ℂ E] [FiniteDimensional ℂ S]
    (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S) (x : 𝔤) (y : 𝔣) :
    LinearMap.trace ℂ _ (copiesRep ρ S x * flavorRep E σ y) =
      LinearMap.trace ℂ E (ρ x) * LinearMap.trace ℂ S (σ y) := by
  rw [copiesRep_mul_flavorRep, LinearMap.trace_tensorProduct']

theorem traceForm_flavorRep [FiniteDimensional ℂ E] [FiniteDimensional ℂ S]
    (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S) : traceForm (flavorRep E σ) = (finrank ℂ E : ℂ) • traceForm σ := by
  refine LinearMap.ext₂ fun x y => ?_
  have h : flavorRep E σ x * flavorRep E σ y = TensorProduct.map (1 : End ℂ E) (σ x * σ y) :=
    (LinearMap.lTensor_mul E (σ x) (σ y)).symm
  rw [traceForm_apply, h, LinearMap.trace_tensorProduct', LinearMap.trace_one]
  rfl

end Copies

/-! ### The cotangent representation -/

/-- The representation on `R ⊕ R*`. -/
def cotangentRep (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) : 𝔤 →ₗ⁅ℂ⁆ End ℂ (E × Dual ℂ E) :=
  sumRep ρ (dualRep ρ)

/-- The symplectic form of `R ⊕ R*`, normalized so that `ω (φ, r) = φ r`. -/
def cotangentForm (E : Type*) [AddCommGroup E] [Module ℂ E] :
    LinearMap.BilinForm ℂ (E × Dual ℂ E) :=
  LinearMap.mk₂ ℂ (fun u v => u.2 v.1 - v.2 u.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_sub])

@[simp] theorem cotangentForm_apply (u v : E × Dual ℂ E) :
    cotangentForm E u v = u.2 v.1 - v.2 u.1 := rfl

theorem isAlt_cotangentForm : (cotangentForm E).IsAlt := fun _ => sub_self _

theorem nondegenerate_cotangentForm : (cotangentForm E).Nondegenerate := by
  have hr := (isAlt_cotangentForm (E := E)).isRefl
  refine hr.nondegenerate_iff_separatingLeft.mpr fun u h =>
    Prod.ext ?_ (LinearMap.ext fun r => ?_)
  · refine (Module.forall_dual_apply_eq_zero_iff ℂ u.1).mp fun φ => ?_
    simpa using h (0, φ)
  · simpa using h (r, 0)

theorem preserves_cotangentForm (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) :
    Preserves (cotangentRep ρ) (cotangentForm E) := fun x u v => by
  change -u.2 (ρ x v.1) - v.2 (ρ x u.1) = -(u.2 (ρ x v.1) - -v.2 (ρ x u.1))
  ring

theorem traceForm_cotangentRep [FiniteDimensional ℂ E] (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) :
    traceForm (cotangentRep ρ) = (2 : ℂ) • traceForm ρ := by
  rw [cotangentRep, traceForm_sumRep, traceForm_dualRep, two_smul]

section Symmetries

variable {𝔣 : Type*} [LieRing 𝔣] [LieAlgebra ℂ 𝔣] {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E}
  {σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ E} {x : 𝔤} {y : 𝔣}

theorem commute_cotangentRep (h : Commute (ρ x) (σ y)) :
    Commute (cotangentRep ρ x) (cotangentRep σ y) := by
  refine LinearMap.ext fun u => Prod.ext (LinearMap.congr_fun h.eq u.1) (LinearMap.ext fun r => ?_)
  change - -u.2 (σ y (ρ x r)) = - -u.2 (ρ x (σ y r))
  exact congrArg (fun z => - -u.2 z) (LinearMap.congr_fun h.eq r).symm

theorem trace_cotangentRep_mul [FiniteDimensional ℂ E] :
    LinearMap.trace ℂ _ (cotangentRep ρ x * cotangentRep σ y) =
      2 * LinearMap.trace ℂ E (ρ x * σ y) := by
  have h : cotangentRep ρ x * cotangentRep σ y =
      (ρ x * σ y).prodMap (Dual.transpose (R := ℂ) (σ y * ρ x)) :=
    LinearMap.ext fun u => Prod.ext rfl (LinearMap.ext fun r => neg_neg (u.2 (σ y (ρ x r))))
  rw [h, LinearMap.trace_prodMap', LinearMap.trace_transpose', LinearMap.trace_mul_comm, two_mul]

end Symmetries

end
end VOA.AffineGeneral.Gauging
