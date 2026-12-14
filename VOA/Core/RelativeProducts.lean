/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Core.BRSTCohomology

/-!
# Vertex products on a relative BRST quotient

The quotient is formed entirely within the relative subspace.
Boundary witnesses stay in that subspace in both slots.

The quotient uses cycles in the relative subspace and boundaries with relative
primitives. The two slots are checked separately, including the parity sign.
For the full Lie algebra relative convention see Beem and Garner, equation (3.2)
and Definition 3.4, and Notes/RelativeProducts.md.
-/

namespace VOA.RelativeProducts
open Module (End)
open BRST
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {V : SuperVertexAlgebra M}

/-- Every kernel of a parity-homogeneous field mode is parity stable. -/
theorem sign_kernel {p : ZMod 2} {a x : M} (ha : a ∈ V.parity p)
    (n : ℤ) (hx : mode (V.Y a) n x = 0) : mode (V.Y a) n (sgn V x) = 0 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (parGrading V).exists_parity_decomp x
  have h : mode (V.Y a) n u = 0 := by
    apply Submodule.disjoint_def.mp (V.parity_isInternal.submodule_iSupIndep.pairwiseDisjoint
      (show p + 0 ≠ p + 1 by simp)) _ (V.parity_mode a ha u hu n)
    rw [map_add] at hx
    rw [eq_neg_of_add_eq_zero_left hx]
    exact Submodule.neg_mem _ (V.parity_mode a ha v hv n)
  rw [map_add, h, zero_add] at hx
  rw [map_add, sgn_even hu, sgn_odd hv, map_add, h, map_neg, hx, neg_zero, add_zero]

structure Stable (B : BRSTComplex V) (R : Submodule ℂ M) : Prop where
  differential : ∀ x ∈ R, B.Q x ∈ R
  parity : ∀ x ∈ R, sgn V x ∈ R
  product : ∀ x ∈ R, ∀ y ∈ R, ∀ n : ℤ, mode (V.Y x) n y ∈ R

namespace Stable
variable {B : BRSTComplex V} {R : Submodule ℂ M} (h : Stable B R)

def d : End ℂ R := B.Q.restrict h.differential
abbrev Z := LinearMap.ker h.d
abbrev I := (LinearMap.range h.d).comap h.Z.subtype
abbrev H := h.Z ⧸ h.I

def productZ (n : ℤ) (x : h.Z) : End ℂ h.Z :=
  ((mode (V.Y x.val.val) n).restrict (p := R) (q := R)
    (fun _ hy => h.product _ x.val.property _ hy n)).restrict
      (fun y hy => Subtype.ext (B.Q_mode_eq_zero (congrArg Subtype.val x.2) n
        (congrArg Subtype.val (show h.d y = 0 from hy))))

theorem right_stable (n : ℤ) (x : h.Z) : h.I ≤ h.I.comap (h.productZ n x) := by
  intro y hy
  obtain ⟨z,hz⟩ := hy
  have hz' : B.Q z.val = y.val.val := congrArg Subtype.val hz
  refine ⟨⟨mode (V.Y (sgn V x.val.val)) n z.val,
    h.product _ (h.parity _ x.val.2) _ z.2 n⟩, Subtype.ext ?_⟩
  change B.Q (mode (V.Y (sgn V x.val.val)) n z.val) =
    mode (V.Y x.val.val) n y.val.val
  rw [B.Q_deriv, B.sgn_mem_ker (show B.Q x.val.val = 0 from congrArg Subtype.val x.2), map_zero,
    show mode (0 : FormalDist (End ℂ M)) n z.val = 0 from rfl, zero_add, sgn_sgn, hz']

def productH (n : ℤ) : h.Z →ₗ[ℂ] End ℂ h.H where
  toFun x := Submodule.mapQ h.I h.I (h.productZ n x) (h.right_stable n x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := h.I.mkQ_surjective z
    change h.I.mkQ (h.productZ n (x+y) w) = h.I.mkQ (h.productZ n x w) +
      h.I.mkQ (h.productZ n y w)
    rw [← map_add]
    apply congrArg h.I.mkQ
    apply Subtype.ext
    apply Subtype.ext
    change mode (V.Y (x.val.val + y.val.val)) n w.val.val =
      mode (V.Y x.val.val) n w.val.val + mode (V.Y y.val.val) n w.val.val
    rw [map_add]; rfl
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := h.I.mkQ_surjective z
    change h.I.mkQ (h.productZ n (c • x) w) = c • h.I.mkQ (h.productZ n x w)
    rw [← map_smul]
    apply congrArg h.I.mkQ
    apply Subtype.ext
    apply Subtype.ext
    change mode (V.Y (c • x.val.val)) n w.val.val =
      c • mode (V.Y x.val.val) n w.val.val
    rw [map_smul]; rfl

/-- All vertex products, with the ordinary vertex mode indexing. -/
def prod (n : ℤ) : h.H →ₗ[ℂ] End ℂ h.H :=
  h.I.liftQ (h.productH n) (by
    intro x hx
    obtain ⟨a,ha⟩ := hx
    have ha' : B.Q a.val = x.val.val := congrArg Subtype.val ha
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := h.I.mkQ_surjective y
    change h.I.mkQ (h.productZ n x z) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨mode (V.Y a.val) n z.val.val, h.product _ a.2 _ z.val.2 n⟩, Subtype.ext ?_⟩
    change B.Q (mode (V.Y a.val) n z.val.val) = mode (V.Y x.val.val) n z.val.val
    rw [B.Q_deriv, ha', show B.Q z.val.val = 0 from congrArg Subtype.val z.2,
      map_zero, add_zero])

theorem prod_mk (n : ℤ) (x y : h.Z) :
    h.prod n (h.I.mkQ x) (h.I.mkQ y) = h.I.mkQ (h.productZ n x y) := rfl

end Stable
end
end VOA.RelativeProducts
