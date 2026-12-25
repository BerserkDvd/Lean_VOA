/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.Representation
import VOA.Examples.AffineVacuumCurrents
import VOA.Modules.IsotypicSum
import VOA.Modules.ModuleOfFields

/-!
# Smooth modules of an affine Lie algebra are modules of the affine vertex algebra

A *smooth module* of level `k` (`SmoothModule κ k X`) is a vector space `X` with operators `x₍ₙ₎`,
linear in `x ∈ 𝔤`, with the relations of the affine Lie algebra at the level `k`, such that on every
vector `x₍ₙ₎ = 0` for large `n`.

**Theorem** (`smoothModuleEquiv`).  At a noncritical level a smooth module of level `k` is the same
as a weak module of the universal affine vertex algebra `V^k(𝔤)`: the smooth module is given by the
modes of the currents, and every smooth module comes from exactly one weak module on the same space.

## The proof

The fields `x(z) = ∑ x₍ₙ₎ z⁻ⁿ⁻¹` are mutually local (`SmoothModule.local_field`).  They act on the
space of all fields that are local with them, by the products of fields, and this action satisfies
the relations of the affine Lie algebra at the level `k` (`SmoothModule.fieldOp_comm`), by the
commutator formula of `Core.FieldCommutator`. The nonnegative products kill the identity field, so
the universal property of the vacuum module (`AffineLie.vacuumEval`) assigns a field to every state
of `V^k(𝔤)`.  By `Modules.ModuleOfFields` this is a weak module.

## Main declarations

* `SmoothModule`, `SmoothModule.field`, `SmoothModule.prod_field`, `SmoothModule.fieldOp_comm`.
* `SmoothModule.homs` — the homomorphisms of smooth modules.
* `SmoothModule.ofRep` — a smooth module from a representation of the affine Lie algebra.
* `vacuumSmooth`, **`vacuumHomEquiv`** — the vacuum module; its homomorphisms are the vacuum
  vectors.
* `affineVOA_generatedBy`, **`SmoothModule.toWeakModule`**, `SmoothModule.ofWeakModule`,
  **`smoothModuleEquiv`**, `homOfCurrents`, `homs_toWeakModule`, `vacuumSmooth_toWeakModule`.

## References
* I. Frenkel and Y. Zhu, *Vertex operator algebras associated to representations of affine and
  Virasoro algebras*, Duke Math. J. 66 (1992) 123–168.
-/

namespace VOA.AffineGeneral

open Module (End)
open Finset (range)
open VOA.AffineLie VacuumCurrents

noncomputable section

universe u v w

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- **A smooth module of level `k`** of the affine Lie algebra of `𝔤` with the invariant form `κ`:
the modes `x₍ₙ₎` of the currents of the elements `x` of `𝔤`, with the relations of the affine Lie
algebra at the level `k`, such that on every vector the modes of large index vanish. -/
@[ext] structure SmoothModule (κ : LinearMap.BilinForm ℂ 𝔤) (k : ℂ) (X : Type*) [AddCommGroup X]
    [Module ℂ X] where
  /-- The modes of the currents. -/
  op : ℤ → 𝔤 →ₗ[ℂ] End ℂ X
  /-- The relations of the affine Lie algebra. -/
  comm : ∀ (m n : ℤ) (x y : 𝔤) (u : X), op m x (op n y u) = op n y (op m x u) +
    op (m + n) ⁅x, y⁆ u + (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • u
  /-- On every vector the modes of large index vanish. -/
  smooth : ∀ (x : 𝔤) (u : X), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → op n x u = 0

namespace SmoothModule

variable {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X]
  (A : SmoothModule κ k X)

/-! ## §1  The fields of the currents -/

/-- The field of an element of `𝔤`. -/
def field : 𝔤 →ₗ[ℂ] Fld X where
  toFun x := ⟨fun q => A.op (-q - 1) x, fun u => by
    obtain ⟨N, hN⟩ := A.smooth x u
    exact ⟨-N, fun q hq => hN _ (by omega)⟩⟩
  map_add' x y := Subtype.ext (funext fun q => map_add _ x y)
  map_smul' c x := Subtype.ext (funext fun q => map_smul _ c x)

theorem mode_field (x : 𝔤) (n : ℤ) : mode (A.field x).1 n = A.op n x := by
  change A.op (-(-n - 1) - 1) x = _
  rw [show -(-n - 1) - 1 = n by ring]

/-- The commutator of two currents, as a sum of derivatives of the delta function. -/
theorem bracketDist_field (x y : 𝔤) : bracketDist (A.field x).1 (A.field y).1 =
    deltaDeriv 0 (A.field ⁅x, y⁆).1 +
      deltaDeriv 1 ((k * κ x y) • (idField : FormalDist (End ℂ X))) := by
  refine FormalDist₂.ext fun m n => LinearMap.ext fun u => ?_
  rw [bracketDist_apply]
  change A.op (-m - 1) x (A.op (-n - 1) y u) - A.op (-n - 1) y (A.op (-m - 1) x u) =
    (deltaDeriv 0 (A.field ⁅x, y⁆).1 m n +
      deltaDeriv 1 ((k * κ x y) • (idField : FormalDist (End ℂ X))) m n) u
  have e1 : (deltaDeriv 0 (A.field ⁅x, y⁆).1 m n) u = A.op (-m - 1 + (-n - 1)) ⁅x, y⁆ u := by
    rw [deltaDeriv_apply, Finset.range_zero, Finset.prod_empty, one_smul, Nat.cast_zero]
    change A.op (-(m + n + 1 + 0) - 1) ⁅x, y⁆ u = _
    rw [show -(m + n + 1 + 0) - 1 = -m - 1 + (-n - 1) by ring]
  have e2 : (deltaDeriv 1 ((k * κ x y) • (idField : FormalDist (End ℂ X))) m n) u =
      (if -m - 1 + (-n - 1) = 0 then ((-m - 1 : ℤ) : ℂ) * k * κ x y else 0) • u := by
    rw [deltaDeriv_apply, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
      sub_zero, Nat.cast_one,
      ← Int.cast_smul_eq_zsmul ℂ]
    change ((-m - 1 : ℤ) : ℂ) • ((k * κ x y) • ((idField : FormalDist (End ℂ X))
      (m + n + 1 + 1)) u) = _
    rw [idField_apply]
    by_cases h : -m - 1 + (-n - 1) = 0
    · rw [ite_eq_left h, ite_eq_left (by omega : m + n + 1 + 1 = 0), LinearMap.id_apply, smul_smul,
        mul_assoc]
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ m + n + 1 + 1 = 0),
      LinearMap.zero_apply, smul_zero,
        smul_zero, zero_smul]
  rw [LinearMap.add_apply, e1, e2, A.comm]
  abel

/-- **The fields of the currents are mutually local.** -/
theorem local_field (x y : 𝔤) : Local (A.field x).1 (A.field y).1 :=
  ⟨2, by rw [A.bracketDist_field, map_add, mulBySubPow_deltaDeriv_eq_zero (by norm_num : 0 + 1 ≤ 2),
    mulBySubPow_deltaDeriv_eq_zero (by norm_num : 1 + 1 ≤ 2), add_zero]⟩

/-! ## §2  The products of the fields of the currents -/

theorem prod_field (s : ℕ) (x y : 𝔤) : Fld.prod s (A.field x) (A.field y) =
    if s = 0 then A.field ⁅x, y⁆ else if s = 1 then (k * κ x y) • Fld.one else 0 := by
  refine Subtype.ext ?_
  rw [Fld.prod_of_nonneg (Int.natCast_nonneg s), Int.toNat_natCast, A.bracketDist_field,
    Fld.cCoeff_add,
    cCoeff_deltaDeriv, cCoeff_deltaDeriv]
  by_cases h0 : s = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, Nat.factorial_zero, Nat.cast_one,
      one_smul, add_zero]
  · by_cases h1 : s = 1
    · subst h1
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl,
        Nat.factorial_one, Nat.cast_one, one_smul, zero_add]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h0,
      ite_eq_right h1, add_zero]
      rfl

/-- The fields that are local with the currents. -/
def localFields : Submodule ℂ (Fld X) where
  carrier := {a | ∀ x, Local (A.field x).1 a.1}
  zero_mem' _ := (Reconstruction.Local.zero_left _).symm
  add_mem' ha hb x := (Reconstruction.Local.add_left (ha x).symm (hb x).symm).symm
  smul_mem' c _ ha x := Reconstruction.Local.smulR c (ha x)

/-- The currents act on the fields that are local with them, by the products of fields. -/
def fieldOp (n : ℤ) : 𝔤 →ₗ[ℂ] End ℂ A.localFields where
  toFun x :=
    { toFun := fun a => ⟨Fld.prod n (A.field x) a.1, fun y =>
        (Fld.prod_local_right_of_pairwise (a.2 x) (A.local_field x y) (a.2 y).symm n).symm⟩
      map_add' := fun a b => Subtype.ext (Fld.prod_add_right n _ _ _)
      map_smul' := fun c a => Subtype.ext (Fld.prod_smul_right n c _ _) }
  map_add' x y := LinearMap.ext fun a => Subtype.ext (by
    change Fld.prod n (A.field (x + y)) a.1 = Fld.prod n (A.field x) a.1 + Fld.prod n
      (A.field y) a.1
    rw [map_add, Fld.prod_add_left])
  map_smul' c x := LinearMap.ext fun a => Subtype.ext (by
    change Fld.prod n (A.field (c • x)) a.1 = c • Fld.prod n (A.field x) a.1
    rw [map_smul, Fld.prod_smul_left])

theorem coe_fieldOp (n : ℤ) (x : 𝔤) (a : A.localFields) :
    (A.fieldOp n x a : Fld X) = Fld.prod n (A.field x) a.1 := rfl

/-- **The products of the currents with the fields satisfy the relations of the affine Lie
algebra.** -/
theorem fieldOp_comm (m n : ℤ) (x y : 𝔤) (a : A.localFields) :
    A.fieldOp m x (A.fieldOp n y a) = A.fieldOp n y (A.fieldOp m x a) + A.fieldOp (m + n) ⁅x, y⁆ a +
      (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • a := by
  refine Subtype.ext ?_
  have h := Fld.prod_commutator (A.local_field x y) (S := 2) (fun s hs => by
    rw [A.prod_field, ite_eq_right (by omega), ite_eq_right (by omega)]) a.1 m n
  change Fld.prod m (A.field x) (Fld.prod n (A.field y) a.1) =
    Fld.prod n (A.field y) (Fld.prod m (A.field x) a.1) + Fld.prod (m + n) (A.field ⁅x, y⁆) a.1 +
      (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • a.1
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, A.prod_field, A.prod_field, ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_left rfl, gBinom_zero, one_smul, Nat.cast_zero,
      sub_zero, Nat.cast_one,
    Fld.gBinom_one_right, Fld.prod_smul_left, Fld.prod_one_left_all, ← add_assoc]
  congr 1
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, ite_eq_left (by omega), smul_smul, mul_assoc]
  · rw [ite_eq_right hmn, ite_eq_right (by omega), smul_zero, smul_zero, zero_smul]

/-- The identity field, as a field that is local with the currents. -/
def oneField : A.localFields := ⟨Fld.one, fun _ => Local_idField_right _⟩

theorem fieldOp_one {n : ℤ} (hn : 0 ≤ n) (x : 𝔤) : A.fieldOp n x A.oneField = 0 := by
  refine Subtype.ext ?_
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, n = s := ⟨n.toNat, by omega⟩
  exact Fld.prod_one_right_nat s _

/-- **The homomorphisms** between two smooth modules: the linear maps that intertwine the
currents. -/
def homs {X' : Type*} [AddCommGroup X'] [Module ℂ X'] (B : SmoothModule κ k X') :
    Submodule ℂ (X →ₗ[ℂ] X') where
  carrier := {f | ∀ (n : ℤ) (x : 𝔤) (u : X), f (A.op n x u) = B.op n x (f u)}
  zero_mem' n x u := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  add_mem' {f g} hf hg n x u := by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hf n x u, hg n x u]
  smul_mem' c f hf n x u := by rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf n x u]

theorem mem_homs {X' : Type*} [AddCommGroup X'] [Module ℂ X'] {B : SmoothModule κ k X'}
    {f : X →ₗ[ℂ] X'} :
    f ∈ A.homs B ↔ ∀ (n : ℤ) (x : 𝔤) (u : X), f (A.op n x u) = B.op n x (f u) := Iff.rfl

end SmoothModule

/-- The smooth module of the currents of a vertex algebra. -/
def VacuumCurrents.smooth {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ} {X : Type*} [AddCommGroup X]
    [Module ℂ X] {v : X} (A : VacuumCurrents κ k v)
    (h : ∀ (x : 𝔤) (u : X), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → A.op n x u = 0) : SmoothModule κ k X where
  op := A.op
  comm m n x y u := A.comm m n x y u
  smooth := h

/-! ## §3  Smooth modules from representations -/

section OfRep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {κ : LinearMap.BilinForm ℂ 𝔤} (hκ : κ.IsInvariant) {k : ℂ}

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (σ : AffineLie 𝔤 κ hκ →ₗ⁅ℂ⁆ End ℂ X)

theorem rep_comm (z z' : AffineLie 𝔤 κ hκ) (u : X) :
    σ z (σ z' u) = σ z' (σ z u) + σ ⁅z, z'⁆ u := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  abel

variable (hC : σ (AffineLie.C κ hκ) = k • (1 : End ℂ X))

include hC in
theorem rep_loop_comm (m n : ℤ) (x y : 𝔤) (u : X) :
    σ (ofLoop κ hκ x m) (σ (ofLoop κ hκ y n) u) = σ (ofLoop κ hκ y n) (σ (ofLoop κ hκ x m) u) +
      σ (ofLoop κ hκ ⁅x, y⁆ (m + n)) u + (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • u := by
  rw [rep_comm, affine_bracket, map_add, LinearMap.add_apply, ← add_assoc]
  congr 1
  split_ifs
  · rw [map_smul, hC, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, smul_smul]
    congr 1
    ring
  · rw [map_zero, LinearMap.zero_apply, zero_smul]

/-- The vectors on which the modes of large index of every current vanish. -/
def smoothVectors : Submodule ℂ X where
  carrier := {u | ∀ x : 𝔤, ∃ N : ℤ, ∀ n : ℤ, N ≤ n → σ (ofLoop κ hκ x n) u = 0}
  zero_mem' _ := ⟨0, fun _ _ => map_zero _⟩
  add_mem' {u v} hu hv x := by
    obtain ⟨N, hN⟩ := hu x
    obtain ⟨N', hN'⟩ := hv x
    exact ⟨max N N', fun n hn => by
      rw [map_add, hN n ((le_max_left _ _).trans hn), hN' n
        ((le_max_right _ _).trans hn), add_zero]⟩
  smul_mem' c u hu x := by
    obtain ⟨N, hN⟩ := hu x
    exact ⟨N, fun n hn => by rw [map_smul, hN n hn, smul_zero]⟩

include hC in
/-- The smooth vectors are stable under the affine Lie algebra. -/
theorem smoothVectors_stable (z : AffineLie 𝔤 κ hκ) {u : X} (hu : u ∈ smoothVectors hκ σ) :
    σ z u ∈ smoothVectors hκ σ := by
  induction mem_span_gens κ hκ z using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨⟨y, m⟩, rfl⟩ | rfl | rfl
    · intro x
      obtain ⟨N, hN⟩ := hu x
      obtain ⟨N', hN'⟩ := hu ⁅x, y⁆
      refine ⟨max N (max (N' - m) (1 - m)), fun n hn => ?_⟩
      have h1 : N ≤ n := (le_max_left _ _).trans hn
      have h2 : N' - m ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have h3 : 1 - m ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      rw [rep_loop_comm hκ σ hC, hN n h1, map_zero, hN' _ (by omega), ite_eq_right (by omega),
        zero_smul, add_zero, add_zero]
    · rw [hC, LinearMap.smul_apply, Module.End.one_apply]
      exact Submodule.smul_mem _ _ hu
    · intro x
      obtain ⟨N, hN⟩ := hu x
      refine ⟨N, fun n hn => ?_⟩
      rw [rep_comm, hN n hn, map_zero, zero_add, ← lie_skew, ell0_lie_ofLoop, map_neg, map_smul,
        LinearMap.neg_apply, LinearMap.smul_apply, hN n hn, smul_zero, neg_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add z z' _ _ h h' => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h h'
  | smul c z _ h => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ h

/-- A representation of the affine Lie algebra in which the central element acts by `k` and all
vectors are smooth is a smooth module of level `k`. -/
def SmoothModule.ofRep (hs : ∀ u, u ∈ smoothVectors hκ σ) : SmoothModule κ k X where
  op n := (σ : AffineLie 𝔤 κ hκ →ₗ[ℂ] End ℂ X) ∘ₗ ofLoopₗ κ hκ n
  comm m n x y u := rep_loop_comm hκ σ hC m n x y u
  smooth x u := hs u x

end OfRep

/-! ## §4  The vacuum module -/

section Vacuum

variable {κ : LinearMap.BilinForm ℂ 𝔤} (hκ : κ.IsInvariant) (k : ℂ)

/-- **The vacuum module** of level `k` as a smooth module. -/
def vacuumSmooth : SmoothModule κ k (vacuumSpace κ hκ k) :=
  SmoothModule.ofRep hκ (vacuumRho κ hκ k) (vacuum_acts_central κ hκ k) fun u => by
    have h : negSpan κ hκ k ≤ smoothVectors hκ (vacuumRho κ hκ k) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨L, rfl⟩
      induction L with
      | nil => exact fun x => ⟨0, fun n hn => vacuum_pos_annihilate κ hκ k x n hn⟩
      | cons c L ih =>
        rw [negWord_cons]
        exact smoothVectors_stable hκ _ (vacuum_acts_central κ hκ k) _ ih
    rw [negSpan_eq_top] at h
    exact h Submodule.mem_top

theorem vacuumSmooth_op (n : ℤ) (x : 𝔤) (u : vacuumSpace κ hκ k) :
    (vacuumSmooth hκ k).op n x u = vacuumRho κ hκ k (ofLoop κ hκ x n) u := rfl

variable {k} {X : Type*} [AddCommGroup X] [Module ℂ X] (B : SmoothModule κ k X)

/-- **The vacuum vectors** of a smooth module: the vectors killed by the nonnegative modes. -/
def SmoothModule.vacuumVectors : Submodule ℂ X where
  carrier := {v | ∀ (n : ℤ) (x : 𝔤), 0 ≤ n → B.op n x v = 0}
  zero_mem' _ _ _ := map_zero _
  add_mem' hu hv n x hn := by rw [map_add, hu n x hn, hv n x hn, add_zero]
  smul_mem' c _ hu n x hn := by rw [map_smul, hu n x hn, smul_zero]

/-- Two homomorphisms from the vacuum module that agree on the vacuum vector are equal. -/
theorem vacuum_hom_ext {f g : vacuumSpace κ hκ k →ₗ[ℂ] X} (hf : f ∈ (vacuumSmooth hκ k).homs B)
    (hg : g ∈ (vacuumSmooth hκ k).homs B)
    (h : f (vacuumVector κ hκ k) = g (vacuumVector κ hκ k)) : f = g := by
  refine LinearMap.ext_on_range (negSpan_eq_top κ hκ k) fun L => ?_
  induction L with
  | nil => exact h
  | cons c L ih =>
    rw [negWord_cons]
    exact (hf _ _ _).trans ((congrArg (B.op _ _) ih).trans (hg _ _ _).symm)

/-- The value of a homomorphism from the vacuum module on the vacuum vector. -/
def vacuumHomValue : (vacuumSmooth hκ k).homs B →ₗ[ℂ] B.vacuumVectors where
  toFun f := ⟨f.1 (vacuumVector κ hκ k), fun n x hn => by
    rw [← f.2, vacuumSmooth_op, vacuum_pos_annihilate κ hκ k x n hn, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The homomorphisms from the vacuum module are the vacuum vectors**, by the value on the vacuum
vector. -/
def vacuumHomEquiv : (vacuumSmooth hκ k).homs B ≃ₗ[ℂ] B.vacuumVectors :=
  LinearEquiv.ofBijective (vacuumHomValue hκ B)
    ⟨fun f g h => Subtype.ext (vacuum_hom_ext hκ B f.2 g.2 (congrArg Subtype.val h)),
    fun v => by
      have hv : ∀ (n : ℤ) (x : 𝔤), 0 ≤ n → B.op n x v.1 = 0 := v.2
      exact ⟨⟨vacuumEval hκ B.op B.comm hv, vacuumEval_rho hκ B.op B.comm hv⟩,
        Subtype.ext (vacuumEval_vacuum hκ B.op B.comm hv)⟩⟩

theorem vacuumHomEquiv_apply (f : (vacuumSmooth hκ k).homs B) :
    (vacuumHomEquiv hκ B f : X) = f.1 (vacuumVector κ hκ k) := rfl

end Vacuum

/-! ## §5  The module of the vertex algebra -/

section Module

variable [FiniteDimensional ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι]
  [DecidableEq ι]
  (D : LieData κ ι) {k : ℂ} (hk : k + D.h ≠ 0) {X : Type*} [AddCommGroup X] [Module ℂ X]
  (A : SmoothModule κ k X)

/-- The fields on a smooth module of the states of the affine vertex algebra. -/
def SmoothModule.fieldMap : Vacuum D k →ₗ[ℂ] Fld X :=
  A.localFields.subtype ∘ₗ vacuumEval D.invariant A.fieldOp A.fieldOp_comm (v := A.oneField)
    fun _ x hn => A.fieldOp_one hn x

omit [FiniteDimensional ℂ 𝔤] in
theorem SmoothModule.fieldMap_vacuum : A.fieldMap D (vacuumA D k) = Fld.one :=
  congrArg Subtype.val (vacuumEval_vacuum D.invariant A.fieldOp A.fieldOp_comm _)

omit [FiniteDimensional ℂ 𝔤] in
theorem SmoothModule.fieldMap_op (n : ℤ) (x : 𝔤) (u : Vacuum D k) :
    A.fieldMap D ((universal D k).op n x u) = Fld.prod n (A.field x) (A.fieldMap D u) :=
  congrArg Subtype.val (vacuumEval_rho D.invariant A.fieldOp A.fieldOp_comm _ n x u)

theorem currentState_smul (x : 𝔤) (n : ℤ) (u : Vacuum D k) :
    (affineVOA D k hk).smul (currentState D k x) n u = (universal D k).op n x u :=
  LinearMap.congr_fun (LinearMap.congr_fun (universal_modes D k hk n) x) u

omit [FiniteDimensional ℂ 𝔤] in
theorem SmoothModule.fieldMap_current (x : 𝔤) :
    A.fieldMap D (currentState D k x) = A.field x := by
  have h := A.fieldMap_op D (-1) x (vacuumA D k)
  rw [A.fieldMap_vacuum, Fld.prod_one_right_neg_one] at h
  exact h

/-- The affine vertex algebra is generated by the currents. -/
theorem affineVOA_generatedBy :
    (affineVOA D k hk).GeneratedBy (Set.range (currentState D k)) := by
  intro S h1 hS
  rw [eq_top_iff, ← negSpan_eq_top κ D.invariant k]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, rfl⟩
  induction L with
  | nil => exact h1
  | cons c L ih =>
    have h := hS _ ⟨c.1, rfl⟩ (-(c.2 : ℤ) - 1) _ ih
    rw [currentState_smul] at h
    exact h

theorem SmoothModule.fieldData :
    FieldData (affineVOA D k hk) (Set.range (currentState D k)) (A.fieldMap D) where
  generated := affineVOA_generatedBy D hk
  vacuum := A.fieldMap_vacuum D
  smul := by
    rintro _ ⟨x, rfl⟩ n u
    rw [currentState_smul, A.fieldMap_op, A.fieldMap_current]
  locality := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [A.fieldMap_current, A.fieldMap_current]
    exact A.local_field x y

/-- **A smooth module of level `k` is a weak module of the affine vertex algebra `V^k(𝔤)`**, at
every noncritical level. -/
def SmoothModule.toWeakModule : WeakModule (affineVOA D k hk) X :=
  WeakModule.ofFields (A.fieldMap D) (A.fieldData D hk)

/-- The fields of the currents are the given ones. -/
theorem SmoothModule.toWeakModule_current (x : 𝔤) (n : ℤ) :
    mode ((A.toWeakModule D hk).YM (currentState D k x)) n = A.op n x := by
  change mode (A.fieldMap D (currentState D k x)).1 n = _
  rw [A.fieldMap_current, A.mode_field]

/-! ## §6  The converse -/

/-- The products of two currents in the affine vertex algebra. -/
theorem currentState_product (x y : 𝔤) (i : ℕ) :
    mode ((affineVOA D k hk).Y (currentState D k x)) i (currentState D k y) =
      if i = 0 then currentState D k ⁅x, y⁆ else if i = 1 then (k * κ x y) • vacuumA D
        k else 0 := by
  have h : mode ((affineVOA D k hk).Y (currentState D k x)) i (currentState D k y) =
      (universal D k).op i x ((universal D k).op (-1) y (vacuumA D k)) :=
    currentState_smul D hk x i _
  rw [h, (universal D k).comm, (universal D k).vacuum i (Int.natCast_nonneg i), map_zero, zero_add]
  by_cases h0 : i = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_right (by decide : ¬ ((0 : ℕ) : ℤ) + -1 = 0), zero_smul, add_zero]
    rfl
  · by_cases h1 : i = 1
    · subst h1
      rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_left (by decide : ((1 : ℕ) : ℤ) + -1 = 0),
        Nat.cast_one, Int.cast_one, one_mul, (universal D k).vacuum _ (by norm_num), zero_add]
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega), zero_smul, add_zero,
        (universal D k).vacuum _ (by omega)]

/-- **A weak module of the affine vertex algebra is a smooth module of level `k`**, by the modes of
the currents. -/
def SmoothModule.ofWeakModule (B : WeakModule (affineVOA D k hk) X) : SmoothModule κ k X where
  op n :=
    { toFun := fun x => mode (B.YM (currentState D k x)) n
      map_add' := fun x y => by rw [map_add, map_add, mode_add]
      map_smul' := fun c x => by rw [map_smul, map_smul, mode_smul, RingHom.id_apply] }
  comm m n x y u := by
    have h := B.mode_comm (currentState D k x) (currentState D k y) (I := 2) (fun i hi => by
      rw [currentState_product, ite_eq_right (by omega), ite_eq_right (by omega)]) m n u
    change mode (B.YM (currentState D k x)) m (mode (B.YM (currentState D k y)) n u) =
      mode (B.YM (currentState D k y)) n (mode (B.YM (currentState D k x)) m u) +
        mode (B.YM (currentState D k ⁅x, y⁆)) (m + n) u + _
    have hv : B.YM (vacuumA D k) = 1 := B.vacuum_YM
    have h1 : cbz m 1 = m := by simp [cbz, gBinom]
    rw [sub_eq_iff_eq_add'.mp h, Finset.sum_range_succ, Finset.sum_range_one, currentState_product,
      currentState_product, ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_left rfl,
        Nat.cast_zero,
      cbz_zero, one_smul, sub_zero, Nat.cast_one, map_smul, mode_smul, LinearMap.smul_apply, hv, h1,
      mode_one, ← add_assoc]
    congr 1
    by_cases hmn : m + n = 0
    · rw [ite_eq_left hmn, ite_eq_left (by omega), Module.End.one_apply, smul_smul, mul_assoc]
    · rw [ite_eq_right hmn, ite_eq_right (by omega), LinearMap.zero_apply, smul_zero, smul_zero,
        zero_smul]
  smooth x u := B.truncation _ u

theorem SmoothModule.ofWeakModule_op (B : WeakModule (affineVOA D k hk) X) (n : ℤ) (x : 𝔤) (u : X) :
    (SmoothModule.ofWeakModule D hk B).op n x u = mode (B.YM (currentState D k x)) n u := rfl

theorem SmoothModule.ofWeakModule_toWeakModule :
    SmoothModule.ofWeakModule D hk (A.toWeakModule D hk) = A :=
  SmoothModule.ext (funext fun n => LinearMap.ext fun x => A.toWeakModule_current D hk x n)

/-- A linear map between two weak modules of the affine vertex algebra that intertwines the currents
is a homomorphism. -/
def homOfCurrents {X' : Type*} [AddCommGroup X'] [Module ℂ X'] {B : WeakModule (affineVOA D k hk) X}
    {B' : WeakModule (affineVOA D k hk) X'} (f : X →ₗ[ℂ] X')
    (hf : ∀ (x : 𝔤) (n : ℤ) (u : X), f (mode (B.YM (currentState D k x)) n u) =
      mode (B'.YM (currentState D k x)) n (f u)) : B.Hom B' where
  toLinearMap := f
  map_act u n x := (affineVOA_generatedBy D hk).mem_intertwined (by
    rintro _ ⟨y, rfl⟩
    exact fun n u => hf y n u) u n x

/-- **The homomorphisms of two smooth modules** are those of the modules of the affine vertex
algebra. -/
theorem SmoothModule.homs_toWeakModule {X' : Type*} [AddCommGroup X'] [Module ℂ X']
    (S₁ : SmoothModule κ k X) (S₂ : SmoothModule κ k X') :
    WeakModule.homs (S₁.toWeakModule D hk) (S₂.toWeakModule D hk) = S₁.homs S₂ := by
  refine le_antisymm (fun f hf m x u => ?_) fun f hf => ?_
  · have h1 := hf (currentState D k x) m u
    rwa [S₁.toWeakModule_current, S₂.toWeakModule_current] at h1
  · exact (homOfCurrents D hk f fun x m u => by
      rw [S₁.toWeakModule_current, S₂.toWeakModule_current]
      exact hf m x u).map_act

theorem SmoothModule.toWeakModule_ofWeakModule (B : WeakModule (affineVOA D k hk) X) :
    (SmoothModule.ofWeakModule D hk B).toWeakModule D hk = B := by
  have h := (homOfCurrents D hk (B := (SmoothModule.ofWeakModule D hk B).toWeakModule
    D hk) (B' := B)
    LinearMap.id fun x n u => by
      rw [LinearMap.id_apply, LinearMap.id_apply, SmoothModule.toWeakModule_current]
      rfl).map_act
  exact WeakModule.eq_of_mode h

/-- **Smooth modules of level `k` of the affine Lie algebra are the same as weak modules of the
affine vertex algebra `V^k(𝔤)`**, at every noncritical level. -/
def smoothModuleEquiv : SmoothModule κ k X ≃ WeakModule (affineVOA D k hk) X where
  toFun A := A.toWeakModule D hk
  invFun B := SmoothModule.ofWeakModule D hk B
  left_inv A := A.ofWeakModule_toWeakModule D hk
  right_inv B := SmoothModule.toWeakModule_ofWeakModule D hk B

/-- **The vacuum module is the adjoint module** of the affine vertex algebra. -/
theorem vacuumSmooth_toWeakModule : (vacuumSmooth D.invariant k).toWeakModule D hk =
    adjointWeakModule (affineVOA D k hk) := by
  have h : vacuumSmooth D.invariant k =
      SmoothModule.ofWeakModule D hk (adjointWeakModule (affineVOA D k hk)) :=
    SmoothModule.ext (funext fun n => LinearMap.ext fun x => LinearMap.ext fun u =>
      (currentState_smul D hk x n u).symm)
  rw [h, SmoothModule.toWeakModule_ofWeakModule]

end Module

end

end VOA.AffineGeneral
