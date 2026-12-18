/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.BRSTCohomology

/-!
# BRST cohomology with products, without a weight grading

`Core.BRSTCohomology` builds the cohomology of a `BRST.BRSTComplex` as a vertex superalgebra.
That structure asks the differential to preserve the conformal weight grading (`Q_wt`), which
is what lets the grading descend.  The differential of the Drinfeld–Sokolov reduction does not
preserve the weight grading of its complex (`Examples.DSMorphismSl2`, §5), and no grading with
finite-dimensional pieces makes it homogeneous: that would force the current `e` to have
weight `0`.

This file keeps the part of the construction that needs no grading.  A
`BRST.Differential V` is an odd operator `Q` of square zero on a vertex superalgebra `V` that is
a derivation of all products.  For such a `Q`:

* `ker Q` is closed under all products, and `im Q` is an ideal in it;
* the cohomology `D.Coh = ker Q / im Q` carries a vacuum `D.vacuum` and products `D.smul`,
  bilinear, with the vacuum and creation properties;
* a linear map that intertwines two differentials induces a map on cohomology
  (`Differential.cohMap`), which preserves the vacuum and the products when the map does;
* if `ker Q = U ⊕ im Q`, the complement `U` is linearly isomorphic to the cohomology
  (`Differential.equivOfComplement`), compatibly with the products;
* a linear map that kills the exact states induces a linear map on the cohomology
  (`Differential.liftCoh`).

The cohomology is not given the structure of a `SuperVertexAlgebra`: it has no weight grading
here.  Locality and the remaining axioms are not transported; when a complement `U` is a
vertex algebra in its own right, `equivOfComplement` identifies the cohomology with it.

## Main declarations

* `BRST.Differential`, `BRST.BRSTComplex.toDifferential`.
* `Differential.kerQ`, `imQ`, `Coh`, `prj`, `vacuum`, `smul`, `smul_prj`.
* `Differential.cohMap`, `cohMap_vacuum`, `cohMap_smul`.
* `Differential.equivOfComplement`, `ofComplement_smul`, `ofComplement_vacuum`.
* `Differential.liftCoh`, `liftCoh_prj`.
-/

namespace VOA

namespace BRST

open Module (End)

universe u v

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- **A BRST differential** on a vertex superalgebra: an odd operator of square zero that is a
derivation of every product, with the Koszul sign carried by `(-1)^F`.  Unlike
`BRST.BRSTComplex`, no compatibility with the weight grading and no ghost grading is asked. -/
structure Differential (V : SuperVertexAlgebra 𝒱) where
  /-- The differential. -/
  Q : End ℂ 𝒱
  /-- `Q` is odd. -/
  Q_odd : ∀ p : ZMod 2, ∀ v ∈ V.parity p, Q v ∈ V.parity (p + 1)
  /-- `Q² = 0`. -/
  Q_sq : Q * Q = 0
  /-- `Q` is a derivation of every product:
  `Q(u₍ₙ₎v) = (Qu)₍ₙ₎v + ((-1)^F u)₍ₙ₎(Qv)`. -/
  Q_deriv : ∀ (u v : 𝒱) (n : ℤ),
    Q (mode (V.Y u) n v) = mode (V.Y (Q u)) n v + mode (V.Y (sgn V u)) n (Q v)

/-- Every BRST complex has an underlying BRST differential. -/
def BRSTComplex.toDifferential {V : SuperVertexAlgebra 𝒱} (C : BRSTComplex V) :
    Differential V where
  Q := C.Q
  Q_odd := C.Q_odd
  Q_sq := C.Q_sq
  Q_deriv := C.Q_deriv

namespace Differential

variable {V : SuperVertexAlgebra 𝒱} (D : Differential V)

/-! ## §1  Kernel and image -/

theorem Q_apply_Q (x : 𝒱) : D.Q (D.Q x) = 0 := by
  have h := congrArg (fun T : End ℂ 𝒱 => T x) D.Q_sq
  simpa only [Module.End.mul_apply, LinearMap.zero_apply] using h

/-- `Q` anticommutes with `(-1)^F`, because `Q` is odd. -/
theorem Q_sgn (u : 𝒱) : D.Q (sgn V u) = -sgn V (D.Q u) := by
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := (parGrading V).exists_parity_decomp u
  have hQ₀ : D.Q u₀ ∈ V.parity 1 := by
    have h := D.Q_odd 0 u₀ h₀
    rwa [zero_add] at h
  have hQ₁ : D.Q u₁ ∈ V.parity 0 := by
    have h := D.Q_odd 1 u₁ h₁
    rwa [show (1 : ZMod 2) + 1 = 0 from by decide] at h
  have hs : sgn V (u₀ + u₁) = u₀ - u₁ := by
    rw [map_add, sgn_even h₀, sgn_odd h₁]
    abel
  have ht : sgn V (D.Q u₀ + D.Q u₁) = -D.Q u₀ + D.Q u₁ := by
    rw [map_add, sgn_odd hQ₀, sgn_even hQ₁]
  rw [hs, map_sub, map_add, ht]
  abel

theorem sgn_mem_ker {u : 𝒱} (hu : D.Q u = 0) : D.Q (sgn V u) = 0 := by
  rw [D.Q_sgn u, hu, map_zero, neg_zero]

/-- The `Q`-closed states. -/
def kerQ : Submodule ℂ 𝒱 := LinearMap.ker D.Q

/-- The `Q`-exact states. -/
def imQ : Submodule ℂ 𝒱 := LinearMap.range D.Q

theorem mem_kerQ {x : 𝒱} : x ∈ D.kerQ ↔ D.Q x = 0 := LinearMap.mem_ker

theorem mem_imQ {x : 𝒱} : x ∈ D.imQ ↔ ∃ a : 𝒱, D.Q a = x := LinearMap.mem_range

/-- Every exact state is closed. -/
theorem imQ_le_kerQ : D.imQ ≤ D.kerQ := by
  intro x hx
  obtain ⟨a, rfl⟩ := D.mem_imQ.mp hx
  exact D.mem_kerQ.mpr (D.Q_apply_Q a)

/-- **`ker Q` is closed under all products.** -/
theorem Q_mode_eq_zero {a : 𝒱} (ha : D.Q a = 0) (n : ℤ) {x : 𝒱} (hx : D.Q x = 0) :
    D.Q (mode (V.Y a) n x) = 0 := by
  rw [D.Q_deriv a x n, ha, hx, map_zero, map_zero, mode_zero, LinearMap.zero_apply, add_zero]

/-- **`im Q` absorbs in the left slot** against closed states. -/
theorem mode_mem_imQ_left {a : 𝒱} (ha : a ∈ D.imQ) (n : ℤ) {x : 𝒱} (hx : D.Q x = 0) :
    mode (V.Y a) n x ∈ D.imQ := by
  obtain ⟨b, rfl⟩ := D.mem_imQ.mp ha
  have h := D.Q_deriv b x n
  rw [hx, map_zero, add_zero] at h
  exact D.mem_imQ.mpr ⟨mode (V.Y b) n x, h⟩

/-- **`im Q` absorbs in the right slot** against closed states. -/
theorem mode_mem_imQ_right {a : 𝒱} (ha : D.Q a = 0) (n : ℤ) {x : 𝒱} (hx : x ∈ D.imQ) :
    mode (V.Y a) n x ∈ D.imQ := by
  obtain ⟨b, rfl⟩ := D.mem_imQ.mp hx
  have h := D.Q_deriv (sgn V a) b n
  rw [D.sgn_mem_ker ha, map_zero, sgn_sgn] at h
  change D.Q (mode (V.Y (sgn V a)) n b)
    = (mode (0 : FormalDist (End ℂ 𝒱)) n) b + mode (V.Y a) n (D.Q b) at h
  rw [mode_zero, LinearMap.zero_apply, zero_add] at h
  exact D.mem_imQ.mpr ⟨mode (V.Y (sgn V a)) n b, h⟩

/-- **The vacuum is `Q`-closed.** -/
theorem Q_vacuum : D.Q V.vacuum = 0 := by
  have h := D.Q_deriv V.vacuum V.vacuum (-1)
  have e1 : mode (V.Y V.vacuum) (-1) V.vacuum = V.vacuum := V.smul_neg_one_vacuum V.vacuum
  have e2 : mode (V.Y (D.Q V.vacuum)) (-1) V.vacuum = D.Q V.vacuum :=
    V.smul_neg_one_vacuum (D.Q V.vacuum)
  have e3 : sgn V V.vacuum = V.vacuum := sgn_even V.vacuum_parity
  have e4 : mode (V.Y V.vacuum) (-1) (D.Q V.vacuum) = D.Q V.vacuum := by
    rw [V.vacuum_Y, mode_one, ite_eq_left rfl]
    rfl
  rw [e1, e2, e3, e4] at h
  have h4 := congrArg (fun t : 𝒱 => t - D.Q V.vacuum) h
  simp only [sub_self, add_sub_cancel_right] at h4
  exact h4.symm

/-! ## §2  The cohomology, its vacuum and its products -/

/-- `im Q`, viewed inside `ker Q`. -/
def imQ' : Submodule ℂ D.kerQ := D.imQ.comap D.kerQ.subtype

theorem mem_imQ' {x : D.kerQ} : x ∈ D.imQ' ↔ (x : 𝒱) ∈ D.imQ := Iff.rfl

/-- **The cohomology** `ker Q / im Q`. -/
abbrev Coh : Type u := D.kerQ ⧸ D.imQ'

/-- The class of a closed state. -/
def prj : D.kerQ →ₗ[ℂ] D.Coh := D.imQ'.mkQ

theorem prj_surjective : Function.Surjective D.prj := Submodule.mkQ_surjective _

/-- A class vanishes exactly when the representative is exact. -/
theorem prj_eq_zero {x : D.kerQ} : D.prj x = 0 ↔ (x : 𝒱) ∈ D.imQ := by
  rw [prj, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

/-- The product `a₍ₙ₎x` of two closed states, as a closed state. -/
def kerMode (a : D.kerQ) (n : ℤ) (x : D.kerQ) : D.kerQ :=
  ⟨mode (V.Y (a : 𝒱)) n (x : 𝒱),
    D.mem_kerQ.mpr (D.Q_mode_eq_zero (D.mem_kerQ.mp a.2) n (D.mem_kerQ.mp x.2))⟩

@[simp] theorem kerMode_coe (a : D.kerQ) (n : ℤ) (x : D.kerQ) :
    ((D.kerMode a n x : D.kerQ) : 𝒱) = mode (V.Y (a : 𝒱)) n (x : 𝒱) := rfl

/-- The class of `a₍ₙ₎x`, bilinear in the two closed states. -/
noncomputable def kerBil (n : ℤ) : D.kerQ →ₗ[ℂ] D.kerQ →ₗ[ℂ] D.Coh :=
  LinearMap.mk₂ ℂ (fun a x => D.prj (D.kerMode a n x))
    (fun a b x => by
      rw [← map_add]
      refine congrArg D.prj (Subtype.ext ?_)
      simp only [kerMode_coe, Submodule.coe_add, map_add, mode_add, LinearMap.add_apply])
    (fun c a x => by
      rw [← map_smul]
      refine congrArg D.prj (Subtype.ext ?_)
      simp only [kerMode_coe, Submodule.coe_smul, map_smul, mode_smul, LinearMap.smul_apply])
    (fun a x y => by
      rw [← map_add]
      refine congrArg D.prj (Subtype.ext ?_)
      simp only [kerMode_coe, Submodule.coe_add, map_add])
    (fun c a x => by
      rw [← map_smul]
      refine congrArg D.prj (Subtype.ext ?_)
      simp only [kerMode_coe, Submodule.coe_smul, map_smul])

@[simp] theorem kerBil_apply (n : ℤ) (a x : D.kerQ) :
    D.kerBil n a x = D.prj (D.kerMode a n x) := rfl

theorem kerBil_left (n : ℤ) : D.imQ' ≤ LinearMap.ker (D.kerBil n) := by
  intro a ha
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun x => ?_
  rw [kerBil_apply, LinearMap.zero_apply, D.prj_eq_zero, kerMode_coe]
  exact D.mode_mem_imQ_left ha n (D.mem_kerQ.mp x.2)

/-- The products on the cohomology, as a bilinear map. -/
noncomputable def cohBil (n : ℤ) : D.Coh →ₗ[ℂ] D.Coh →ₗ[ℂ] D.Coh :=
  (D.imQ'.liftQ (D.imQ'.liftQ (D.kerBil n) (D.kerBil_left n)).flip (by
    intro x hx
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun abar => ?_
    obtain ⟨a, rfl⟩ := D.prj_surjective abar
    rw [LinearMap.flip_apply, LinearMap.zero_apply]
    change D.kerBil n a x = 0
    rw [kerBil_apply, D.prj_eq_zero, kerMode_coe]
    exact D.mode_mem_imQ_right (D.mem_kerQ.mp a.2) n hx)).flip

/-- **The products of the cohomology**: `[a]₍ₙ₎[x] = [a₍ₙ₎x]`. -/
noncomputable def smul (abar : D.Coh) (n : ℤ) (xbar : D.Coh) : D.Coh := D.cohBil n abar xbar

/-- The products of the cohomology on representatives. -/
theorem smul_prj (a : D.kerQ) (n : ℤ) (x : D.kerQ) :
    D.smul (D.prj a) n (D.prj x) = D.prj (D.kerMode a n x) := rfl

theorem smul_add_left (abar bbar : D.Coh) (n : ℤ) (xbar : D.Coh) :
    D.smul (abar + bbar) n xbar = D.smul abar n xbar + D.smul bbar n xbar := by
  rw [smul, map_add, LinearMap.add_apply]
  rfl

theorem smul_add_right (abar : D.Coh) (n : ℤ) (xbar ybar : D.Coh) :
    D.smul abar n (xbar + ybar) = D.smul abar n xbar + D.smul abar n ybar :=
  map_add (D.cohBil n abar) xbar ybar

theorem smul_smul_left (c : ℂ) (abar : D.Coh) (n : ℤ) (xbar : D.Coh) :
    D.smul (c • abar) n xbar = c • D.smul abar n xbar := by
  rw [smul, map_smul, LinearMap.smul_apply]
  rfl

theorem smul_smul_right (c : ℂ) (abar : D.Coh) (n : ℤ) (xbar : D.Coh) :
    D.smul abar n (c • xbar) = c • D.smul abar n xbar :=
  map_smul (D.cohBil n abar) c xbar

/-- The vacuum, as a closed state. -/
def vacK : D.kerQ := ⟨V.vacuum, D.mem_kerQ.mpr D.Q_vacuum⟩

/-- **The vacuum of the cohomology.** -/
def vacuum : D.Coh := D.prj D.vacK

/-- The vertex operator of the vacuum is the identity, on the cohomology. -/
theorem smul_vacuum_left (n : ℤ) (xbar : D.Coh) :
    D.smul D.vacuum n xbar = if n = -1 then xbar else 0 := by
  obtain ⟨x, rfl⟩ := D.prj_surjective xbar
  rw [vacuum, smul_prj]
  by_cases hn : n = -1
  · rw [ite_eq_left hn]
    refine congrArg D.prj (Subtype.ext ?_)
    rw [kerMode_coe]
    change mode (V.Y V.vacuum) n (x : 𝒱) = x
    rw [V.vacuum_Y, mode_one, ite_eq_left hn]
    rfl
  · rw [ite_eq_right hn, D.prj_eq_zero, kerMode_coe]
    change mode (V.Y V.vacuum) n (x : 𝒱) ∈ D.imQ
    rw [V.vacuum_Y, mode_one, ite_eq_right hn]
    exact D.imQ.zero_mem

/-- Creation on the cohomology: `[a]₍₋₁₎[𝟙] = [a]`. -/
theorem smul_neg_one_vacuum (abar : D.Coh) : D.smul abar (-1) D.vacuum = abar := by
  obtain ⟨a, rfl⟩ := D.prj_surjective abar
  rw [vacuum, smul_prj]
  refine congrArg D.prj (Subtype.ext ?_)
  rw [kerMode_coe]
  exact V.smul_neg_one_vacuum (a : 𝒱)

/-- Creation on the cohomology: `[a]₍ₙ₎[𝟙] = 0` for `n ≥ 0`. -/
theorem smul_vacuum_eq_zero (abar : D.Coh) {n : ℤ} (hn : 0 ≤ n) :
    D.smul abar n D.vacuum = 0 := by
  obtain ⟨a, rfl⟩ := D.prj_surjective abar
  rw [vacuum, smul_prj, D.prj_eq_zero, kerMode_coe]
  change mode (V.Y (a : 𝒱)) n V.vacuum ∈ D.imQ
  rw [show mode (V.Y (a : 𝒱)) n V.vacuum = 0 from V.smul_vacuum_eq_zero (a : 𝒱) hn]
  exact D.imQ.zero_mem

/-! ## §3  Maps of complexes -/

section Map

variable {𝒱' : Type v} [AddCommGroup 𝒱'] [Module ℂ 𝒱'] {V' : SuperVertexAlgebra 𝒱'}
  (D' : Differential V') (f : 𝒱 →ₗ[ℂ] 𝒱') (hQ : ∀ x, f (D.Q x) = D'.Q (f x))

/-- A map of complexes, restricted to the closed states. -/
def kerMap : D.kerQ →ₗ[ℂ] D'.kerQ :=
  f.restrict fun x hx => D'.mem_kerQ.mpr (by rw [← hQ, D.mem_kerQ.mp hx, map_zero])

@[simp] theorem kerMap_coe (a : D.kerQ) :
    ((D.kerMap D' f hQ a : D'.kerQ) : 𝒱') = f (a : 𝒱) := rfl

/-- **The map induced on cohomology** by a map of complexes. -/
def cohMap : D.Coh →ₗ[ℂ] D'.Coh :=
  Submodule.mapQ D.imQ' D'.imQ' (D.kerMap D' f hQ) (by
    intro a ha
    obtain ⟨b, hb⟩ := D.mem_imQ.mp (D.mem_imQ'.mp ha)
    rw [Submodule.mem_comap, D'.mem_imQ', kerMap_coe, ← hb, hQ]
    exact D'.mem_imQ.mpr ⟨f b, rfl⟩)

@[simp] theorem cohMap_prj (a : D.kerQ) :
    D.cohMap D' f hQ (D.prj a) = D'.prj (D.kerMap D' f hQ a) := rfl

/-- The induced map preserves the vacuum, if the map of complexes does. -/
theorem cohMap_vacuum (hvac : f V.vacuum = V'.vacuum) :
    D.cohMap D' f hQ D.vacuum = D'.vacuum := by
  rw [vacuum, cohMap_prj]
  exact congrArg D'.prj (Subtype.ext hvac)

/-- **The induced map preserves the products**, if the map of complexes does. -/
theorem cohMap_smul (hY : ∀ u s x, f (V.Y u s x) = V'.Y (f u) s (f x)) (abar : D.Coh) (n : ℤ)
    (xbar : D.Coh) :
    D.cohMap D' f hQ (D.smul abar n xbar)
      = D'.smul (D.cohMap D' f hQ abar) n (D.cohMap D' f hQ xbar) := by
  obtain ⟨a, rfl⟩ := D.prj_surjective abar
  obtain ⟨x, rfl⟩ := D.prj_surjective xbar
  rw [smul_prj, cohMap_prj, cohMap_prj, cohMap_prj, smul_prj]
  refine congrArg D'.prj (Subtype.ext ?_)
  rw [kerMap_coe, kerMode_coe, kerMode_coe, kerMap_coe, kerMap_coe, mode_apply, mode_apply, hY]

end Map

/-! ## §4  A complement of the exact states -/

section Complement

variable (U : Submodule ℂ 𝒱) (hU : U ≤ D.kerQ)

/-- The class of an element of a subspace of closed states. -/
def ofComplement : U →ₗ[ℂ] D.Coh := D.prj ∘ₗ Submodule.inclusion hU

@[simp] theorem ofComplement_apply (u : U) :
    D.ofComplement U hU u = D.prj ⟨(u : 𝒱), hU u.2⟩ := rfl

theorem ofComplement_injective (hdisj : Disjoint U D.imQ) :
    Function.Injective (D.ofComplement U hU) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [ofComplement_apply, D.prj_eq_zero] at hu
  exact Subtype.ext ((Submodule.disjoint_def.mp hdisj) (u : 𝒱) u.2 hu)

theorem ofComplement_surjective (hsup : D.kerQ ≤ U ⊔ D.imQ) :
    Function.Surjective (D.ofComplement U hU) := by
  intro xbar
  obtain ⟨x, rfl⟩ := D.prj_surjective xbar
  obtain ⟨u, hu, e, he, hx⟩ := Submodule.mem_sup.mp (hsup x.2)
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [ofComplement_apply, ← sub_eq_zero, ← map_sub, D.prj_eq_zero]
  change u - (x : 𝒱) ∈ D.imQ
  rw [← hx, sub_add_cancel_left]
  exact D.imQ.neg_mem he

/-- **A complement of the exact states in the closed states is the cohomology**: if
`ker Q = U ⊕ im Q`, then `U` is linearly isomorphic to `ker Q / im Q`. -/
noncomputable def equivOfComplement (hdisj : Disjoint U D.imQ) (hsup : D.kerQ ≤ U ⊔ D.imQ) :
    U ≃ₗ[ℂ] D.Coh :=
  LinearEquiv.ofBijective (D.ofComplement U hU)
    ⟨D.ofComplement_injective U hU hdisj, D.ofComplement_surjective U hU hsup⟩

@[simp] theorem equivOfComplement_apply (hdisj : Disjoint U D.imQ)
    (hsup : D.kerQ ≤ U ⊔ D.imQ) (u : U) :
    D.equivOfComplement U hU hdisj hsup u = D.prj ⟨(u : 𝒱), hU u.2⟩ := rfl

/-- The isomorphism with a complement is compatible with the products: the class of a product
of two elements of `U` is the product of their classes. -/
theorem ofComplement_smul (u v : U) (n : ℤ) (huv : mode (V.Y (u : 𝒱)) n (v : 𝒱) ∈ U) :
    D.ofComplement U hU ⟨mode (V.Y (u : 𝒱)) n (v : 𝒱), huv⟩
      = D.smul (D.ofComplement U hU u) n (D.ofComplement U hU v) := rfl

/-- The isomorphism with a complement sends the vacuum to the vacuum. -/
theorem ofComplement_vacuum (hvac : V.vacuum ∈ U) :
    D.ofComplement U hU ⟨V.vacuum, hvac⟩ = D.vacuum := rfl

end Complement

/-! ## §5  Linear maps that kill the exact states -/

section Lift

variable {P : Type*} [AddCommGroup P] [Module ℂ P] (f : 𝒱 →ₗ[ℂ] P)
  (hf : ∀ a : 𝒱, f (D.Q a) = 0)

/-- A linear map that kills the exact states, on the cohomology. -/
noncomputable def liftCoh : D.Coh →ₗ[ℂ] P :=
  D.imQ'.liftQ (f ∘ₗ D.kerQ.subtype) (fun x hx => by
    obtain ⟨a, ha⟩ := D.mem_imQ.mp (D.mem_imQ'.mp hx)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← ha]
    exact hf a)

@[simp] theorem liftCoh_prj (x : D.kerQ) : D.liftCoh f hf (D.prj x) = f (x : 𝒱) := rfl

end Lift

end Differential

end BRST

end VOA
