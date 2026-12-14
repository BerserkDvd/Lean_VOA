/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.RelativeCochain.SpectralRetract

/-!
# The full quotient and individual ghost degrees

This file also handles products on cohomology and transport across
an isomorphism of complexes, using actual representatives.
-/

namespace VOA.RelativeCochain.Spectral
open Module (End)
noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (C : ZGradedComplex K)
abbrev boundaries := (LinearMap.range C.d).comap (LinearMap.ker C.d).subtype
abbrev Total := LinearMap.ker C.d ⧸ boundaries C

/-- Forget the degree of a homogeneous class. -/
def forget (j : ℤ) : C.Cohomology j →ₗ[K] Total C :=
  Submodule.mapQ _ _ ((C.cocycles j).subtype.codRestrict (LinearMap.ker C.d)
    (fun z => z.property.2)) (by
      rintro z ⟨y, _, hy⟩
      exact ⟨y, hy⟩)

variable {C} {i : V →ₗ[K] C.carrier}

def toTotal (i : V →ₗ[K] C.carrier) (hc : ∀ v, C.d (i v) = 0) : V →ₗ[K] Total C :=
  (boundaries C).mkQ.comp (i.codRestrict _ (fun x => hc x))

theorem forget_class (hg : ∀ v, i v ∈ C.degSub 0) (hc : ∀ v, C.d (i v) = 0) (v : V) :
    forget C 0 ((inclusion C i hg hc).HMap 0 (classOf v)) = toTotal i hc v := rfl

namespace Retraction
variable (r : Retraction C i)

/-- The inverse to vacuum insertion on the full quotient. -/
def inverseTotal : Total C →ₗ[K] V :=
  (boundaries C).liftQ (r.p.comp (LinearMap.ker C.d).subtype) (by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    change C.d y = x.val at hy
    change r.p x.val = 0
    rw [← hy, r.chain])

def totalEquiv (hc : ∀ v, C.d (i v) = 0) : V ≃ₗ[K] Total C where
  toLinearMap := toTotal i hc
  invFun := r.inverseTotal
  left_inv := r.left
  right_inv := by
    intro z
    obtain ⟨x, rfl⟩ := (boundaries C).mkQ_surjective z
    symm
    change (boundaries C).mkQ x = (boundaries C).mkQ (⟨i (r.p x.val), hc _⟩)
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨r.h x.val, ?_⟩
    change C.d (r.h x.val) = x.val - i (r.p x.val)
    rw [r.htpy, LinearMap.mem_ker.mp x.2, map_zero, add_zero]

/- The graded map out of the actual zero-degree complex is bijective. -/
include r in
theorem zero_bijective (hg : ∀ v, i v ∈ C.degSub 0) (hc : ∀ v, C.d (i v) = 0) :
    Function.Bijective (fun v => (inclusion C i hg hc).HMap 0 (classOf v)) := by
  have hb : Function.Bijective (classOf (K := K) (V := V)) := by
    constructor
    · intro x y h
      change (single K V).mkCoh 0 _ = (single K V).mkCoh 0 _ at h
      rw [← sub_eq_zero, ← map_sub, (single K V).mkCoh_eq_zero_iff] at h
      obtain ⟨_, _, hxy⟩ := h
      exact sub_eq_zero.mp (show x - y = 0 from hxy.symm)
    · intro z
      obtain ⟨x, rfl⟩ := (single K V).mkCoh_surjective 0 z
      exact ⟨x.val, rfl⟩
  exact ((r.comparison hg hc).1 0).comp hb

include r in
theorem forget_bijective (hg : ∀ v, i v ∈ C.degSub 0) (hc : ∀ v, C.d (i v) = 0) :
    Function.Bijective (forget C 0) := by
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := (r.zero_bijective hg hc).2 x
    obtain ⟨b,rfl⟩ := (r.zero_bijective hg hc).2 y
    rw [(r.totalEquiv hc).injective (show r.totalEquiv hc a = r.totalEquiv hc b from e)]
  · intro z
    obtain ⟨a,rfl⟩ := (r.totalEquiv hc).surjective z
    exact ⟨(inclusion C i hg hc).HMap 0 (classOf a), rfl⟩

/-- Evaluation of a product on arbitrary cycles. The sign involution
only needs to preserve cycles and square to the identity. -/
theorem product (hc : ∀ v, C.d (i v) = 0)
    (μ : C.carrier →ₗ[K] C.carrier →ₗ[K] C.carrier) (σ : End K C.carrier)
    (hs : ∀ x, σ (σ x) = x) (hz : ∀ x, C.d x = 0 → C.d (σ x) = 0)
    (hd : ∀ x y, C.d (μ x y) = μ (C.d x) y + μ (σ x) (C.d y))
    (ν : V → V → V) (hν : ∀ a b, μ (i a) (i b) = i (ν a b))
    (x y : C.carrier) (hx : C.d x = 0) (hy : C.d y = 0) :
    r.p (μ x y) = ν (r.p x) (r.p y) := by
  have lx := hd (r.h x) y
  rw [hy, map_zero, add_zero, ← add_zero (C.d (r.h x)), ← map_zero r.h,
    ← hx, ← r.htpy, map_sub, LinearMap.sub_apply] at lx
  have ly := hd (σ (i (r.p x))) (r.h y)
  rw [hz _ (hc _), hs, map_zero, LinearMap.zero_apply, zero_add,
    ← add_zero (C.d (r.h y)), ← map_zero r.h, ← hy, ← r.htpy, map_sub, hν] at ly
  have e := congrArg r.p lx
  have e' := congrArg r.p ly
  rw [r.chain, map_sub, eq_comm, sub_eq_zero] at e
  rw [r.chain, map_sub, r.left, eq_comm, sub_eq_zero] at e'
  exact e.trans e'

end Retraction

/-- The comparison induced by an exchange of complexes, on the two
spaces of representatives. It is given by p₂ τ i₁. -/
def exchange {D : ZGradedComplex K} {j : W →ₗ[K] D.carrier}
    (r : Retraction C i) (s : Retraction D j)
    (hi : ∀ v, C.d (i v) = 0) (hj : ∀ w, D.d (j w) = 0)
    (τ : C.carrier ≃ₗ[K] D.carrier) (ht : ∀ x, τ (C.d x) = D.d (τ x)) :
    V ≃ₗ[K] W := by
  have ht' (y) : τ.symm (D.d y) = C.d (τ.symm y) := by
    apply τ.injective
    rw [τ.apply_symm_apply, ht, τ.apply_symm_apply]
  refine { toLinearMap := s.p.comp (τ.toLinearMap.comp i)
           invFun := fun y => r.p (τ.symm (j y))
           left_inv := ?_, right_inv := ?_ }
  · intro v
    have h := s.htpy (τ (i v))
    rw [← ht, hi, map_zero, map_zero, add_zero] at h
    have e := congrArg (fun z => r.p (τ.symm z)) h
    simp only [map_sub, τ.symm_apply_apply, r.left, ht', r.chain, sub_eq_zero] at e
    exact e.symm
  · intro w
    have h := r.htpy (τ.symm (j w))
    rw [← ht', hj, map_zero, map_zero, add_zero] at h
    have e := congrArg (fun z => s.p (τ z)) h
    simp only [map_sub, τ.apply_symm_apply, s.left, ht, s.chain, sub_eq_zero] at e
    exact e.symm

end
end VOA.RelativeCochain.Spectral
