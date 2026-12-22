/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.BRSTCohomology
import VOA.Core.SuperVOASubalgebra

/-!
# Vertex subalgebras without a conformal vector

`SuperVOASubalgebra` starts from a super near-VOA and contains its conformal vector. Many
subalgebras contain no such vector, or live in an algebra where none has been chosen. This file
treats those: a subspace that contains the vacuum, is closed under all products and inherits both
gradings is again a `SuperVertexAlgebra`.

## Main definitions

* `SuperVertexSubalgebra`: the structure. Both gradings are required to restrict to internal
  gradings, so no choice of homogeneous projections enters the definition.
* `SuperVertexSubalgebra.toSuperVertexAlgebra`: the vertex superalgebra on the carrier.
* `SuperVertexSubalgebra.ofModes`: the joint kernel of nonnegative modes of homogeneous states,
  provided it is closed under products. Commutants and relative subspaces have this form.
* `SuperVertexSubalgebra.toVOASubalgebra`: the conformal version, once the conformal vector is
  known to lie in the subspace. The vertex superalgebra of `SuperVOASubalgebra.toSuperNearVOA`
  is then the one constructed here.
-/

namespace VOA

open Module (End)

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- A subspace of a vertex superalgebra that contains the vacuum, is closed under all products
and is graded by weight and by parity. -/
structure SuperVertexSubalgebra (W : SuperVertexAlgebra 𝒱) where
  /-- The underlying subspace. -/
  carrier : Submodule ℂ 𝒱
  /-- The vacuum belongs to the subalgebra. -/
  vacuum_mem : W.vacuum ∈ carrier
  /-- Closure under every product `u₍ₙ₎v`. -/
  mode_mem : ∀ u ∈ carrier, ∀ n : ℤ, ∀ v ∈ carrier, mode (W.Y u) n v ∈ carrier
  /-- The weight grading restricts to an internal grading. -/
  weight_internal : DirectSum.IsInternal fun h => (W.grading h).comap carrier.subtype
  /-- The parity grading restricts to an internal grading. -/
  parity_internal : DirectSum.IsInternal fun p => (W.parity p).comap carrier.subtype

/-- If a grading of the ambient space restricts to an internal grading of a subspace, the
homogeneous projections preserve that subspace. This is the converse of `isInternal_comap`. -/
theorem homogProj_mem_of_isInternal_comap {ι : Type*} [DecidableEq ι] {M : Type*}
    [AddCommGroup M] [Module ℂ M] (A : ι → Submodule ℂ M) [DirectSum.Decomposition A]
    {C : Submodule ℂ M} (hC : DirectSum.IsInternal fun i => (A i).comap C.subtype)
    (i : ι) {x : M} (hx : x ∈ C) : homogProj A i x ∈ C := by
  classical
  let := hC.chooseDecomposition
  obtain ⟨s, hs, -⟩ := exists_sum_homogProj (fun i => (A i).comap C.subtype) (⟨x, hx⟩ : C)
  have hsum : x = ∑ j ∈ s,
      ((homogProj (fun i => (A i).comap C.subtype) j (⟨x, hx⟩ : C) : C) : M) := by
    rw [← Submodule.coe_sum, hs]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj : ((homogProj (fun i => (A i).comap C.subtype) j (⟨x, hx⟩ : C) : C) : M) ∈ A j :=
    homogProj_mem (fun i => (A i).comap C.subtype) j _
  by_cases hij : j = i
  · subst hij
    rw [homogProj_of_mem A hj]
    exact Subtype.property _
  · rw [homogProj_of_mem_ne A hij hj]
    exact Submodule.zero_mem _

namespace SuperVertexSubalgebra

variable {W : SuperVertexAlgebra 𝒱} (S : SuperVertexSubalgebra W)

/-- Every coefficient of `Y(u,z)` preserves the subalgebra when `u` lies in it. -/
theorem coeff_mem {u : 𝒱} (hu : u ∈ S.carrier) (k : ℤ) {x : 𝒱} (hx : x ∈ S.carrier) :
    W.Y u k x ∈ S.carrier := by
  have h := S.mode_mem u hu (-k - 1) x hx
  rwa [mode_apply, show -(-k - 1) - 1 = k by ring] at h

/-- The restricted state-field correspondence. -/
noncomputable def field : S.carrier →ₗ[ℂ] (End ℂ S.carrier)⟦z^±⟧ where
  toFun u := fun k => (W.Y u k).restrict (fun _ hx => S.coeff_mem u.2 k hx)
  map_add' u v := by
    funext k
    ext x
    simp only [Submodule.coe_add, map_add, LinearMap.restrict_apply]
    rfl
  map_smul' c u := by
    funext k
    ext x
    simp only [Submodule.coe_smul, map_smul, LinearMap.restrict_apply, RingHom.id_apply]
    rfl

@[simp] theorem field_coe (u : S.carrier) (k : ℤ) (x : S.carrier) :
    ((S.field u k x : S.carrier) : 𝒱) = W.Y u k x := rfl

@[simp] theorem mode_field_coe (u : S.carrier) (n : ℤ) (x : S.carrier) :
    ((mode (S.field u) n x : S.carrier) : 𝒱) = mode (W.Y u) n x := rfl

/-- The twisted commutator on the subalgebra is the restriction of the ambient one. -/
private theorem mulBySubPow_bracket_coe (ε : ℂ) (u v : S.carrier) (N : ℕ) (m n : ℤ)
    (x : S.carrier) :
    ((mulBySubPow N (bracketDistε ε (S.field u) (S.field v)) m n x : S.carrier) : 𝒱) =
      mulBySubPow N (bracketDistε ε (W.Y u) (W.Y v)) m n x := by
  induction N generalizing m n with
  | zero =>
    simp only [mulBySubPow, LinearMap.id_apply, bracketDistε_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_smul]
    rfl
  | succ N ih =>
    simp only [mulBySubPow, LinearMap.comp_apply, mulBySub_apply, LinearMap.sub_apply,
      Submodule.coe_sub, ih]

/-- **A vertex subalgebra is a vertex superalgebra**, with the restricted fields and gradings. -/
noncomputable def toSuperVertexAlgebra : SuperVertexAlgebra S.carrier where
  grading h := (W.grading h).comap S.carrier.subtype
  isInternal := S.weight_internal
  finrank h := by
    have := W.finrank h
    refine Module.Finite.of_injective (LinearMap.codRestrict (W.grading h)
      (S.carrier.subtype.comp ((W.grading h).comap S.carrier.subtype).subtype)
      fun x => x.2) ?_
    intro x y hxy
    have h := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h)
  parity p := (W.parity p).comap S.carrier.subtype
  parity_isInternal := S.parity_internal
  Y := S.field
  vacuum := ⟨W.vacuum, S.vacuum_mem⟩
  vacuum_mem := W.vacuum_mem
  vacuum_parity := W.vacuum_parity
  grading_mode u hu v hv n := W.grading_mode (u : 𝒱) hu (v : 𝒱) hv n
  parity_mode u hu v hv n := W.parity_mode (u : 𝒱) hu (v : 𝒱) hv n
  vacuum_Y := by
    funext k
    ext x
    rw [field_coe, W.vacuum_Y, FormalDist.one_apply, FormalDist.one_apply]
    by_cases hk : k = 0 <;> simp [hk]
  creation u := ⟨Subtype.ext (W.creation (u : 𝒱)).1,
    fun n hn => Subtype.ext ((W.creation (u : 𝒱)).2 n hn)⟩
  locality := by
    intro p q u hu v hv
    obtain ⟨N, hN⟩ := W.locality (u : 𝒱) hu (v : 𝒱) hv
    refine ⟨N, ?_⟩
    funext m n
    ext x
    rw [S.mulBySubPow_bracket_coe (koszul p q) u v N m n x, hN]
    rfl
  regularity u v := by
    obtain ⟨N, hN⟩ := W.regularity (u : 𝒱) (v : 𝒱)
    exact ⟨N, fun n hn => Subtype.ext (hN n hn)⟩

@[simp] theorem mode_coe (u : S.carrier) (n : ℤ) (x : S.carrier) :
    ((mode (S.toSuperVertexAlgebra.Y u) n x : S.carrier) : 𝒱) = mode (W.Y u) n x := rfl

@[simp] theorem vacuum_coe : ((S.toSuperVertexAlgebra.vacuum : S.carrier) : 𝒱) = W.vacuum := rfl

theorem mem_grading {h : ℂ} {x : S.carrier} :
    x ∈ S.toSuperVertexAlgebra.grading h ↔ (x : 𝒱) ∈ W.grading h := Iff.rfl

theorem mem_parity {p : ZMod 2} {x : S.carrier} :
    x ∈ S.toSuperVertexAlgebra.parity p ↔ (x : 𝒱) ∈ W.parity p := Iff.rfl

/-- The sign operator of the subalgebra is the restriction of the ambient one. -/
theorem sgn_coe (x : S.carrier) :
    ((BRST.sgn S.toSuperVertexAlgebra x : S.carrier) : 𝒱) = BRST.sgn W (x : 𝒱) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (BRST.parGrading S.toSuperVertexAlgebra).exists_parity_decomp x
  have hu' : (u : 𝒱) ∈ W.parity 0 := hu
  have hv' : (v : 𝒱) ∈ W.parity 1 := hv
  rw [map_add, BRST.sgn_even (V := S.toSuperVertexAlgebra) (u := u) hu,
    BRST.sgn_odd (V := S.toSuperVertexAlgebra) (u := v) hv, Submodule.coe_add, Submodule.coe_add,
    map_add, BRST.sgn_even hu', BRST.sgn_odd hv', Submodule.coe_neg]

/-! ## Joint kernels -/

/-- The joint kernel of modes `a₍ₙ₎`, `n ≥ 0`, of homogeneous states, provided it is closed under
products. The subspace `C` is given together with its description as a joint kernel, and closure
has to be checked only for fields of definite parity. -/
def ofModes (C : Submodule ℂ 𝒱) {ι : Type*} (a : ι → 𝒱) (n : ι → ℤ) (hn : ∀ i, 0 ≤ n i)
    (mem : ∀ x, x ∈ C ↔ ∀ i, mode (W.Y (a i)) (n i) x = 0) {h : ι → ℂ} {p : ι → ZMod 2}
    (weight : ∀ i, a i ∈ W.grading (h i)) (parity : ∀ i, a i ∈ W.parity (p i))
    (product : ∀ q, ∀ u ∈ C, u ∈ W.parity q → ∀ k : ℤ, ∀ v ∈ C, mode (W.Y u) k v ∈ C) :
    SuperVertexSubalgebra W :=
  letI := W.isInternal.chooseDecomposition
  letI := W.parity_isInternal.chooseDecomposition
  have hw (k : ℂ) (x : 𝒱) (hx : x ∈ C) : homogProj W.grading k x ∈ C := (mem _).mpr fun i => by
    refine BRST.homogProj_mem_ker W.grading (e := Equiv.addRight (h i - n i - 1))
      (fun k x hx => ?_) k ((mem x).mp hx i)
    have := W.grading_mode _ (weight i) x hx (n i)
    rwa [show h i + k - n i - 1 = k + (h i - n i - 1) by ring] at this
  have hp (q : ZMod 2) (x : 𝒱) (hx : x ∈ C) : homogProj W.parity q x ∈ C := (mem _).mpr fun i =>
    BRST.homogProj_mem_ker W.parity (e := Equiv.addLeft (p i))
      (fun q x hx => W.parity_mode _ (parity i) x hx _) q ((mem x).mp hx i)
  { carrier := C
    vacuum_mem := (mem _).mpr fun i => (W.creation _).2 _ (hn i)
    mode_mem := fun u hu k v hv => by
      obtain ⟨s, hs, -⟩ := exists_sum_homogProj W.parity u
      rw [← hs]
      refine Finset.sum_induction _ (fun u => mode (W.Y u) k v ∈ C) (fun a b ha hb => ?_) ?_
        fun q _ => product q _ (hp q u hu) (homogProj_mem W.parity q u) k v hv
      · rw [map_add, mode_add, LinearMap.add_apply]
        exact C.add_mem ha hb
      · rw [map_zero, mode_zero, LinearMap.zero_apply]
        exact C.zero_mem
    weight_internal := isInternal_comap W.grading _ hw
    parity_internal := isInternal_comap W.parity _ hp }

end SuperVertexSubalgebra

/-! ## Subalgebras containing the conformal vector -/

namespace SuperVertexSubalgebra

variable {W : SuperNearVOA 𝒱} (S : SuperVertexSubalgebra W.toSuperVertexAlgebra)

/-- A subalgebra that contains the conformal vector, in the form used for near-VOAs. -/
def toVOASubalgebra (hω : W.conformalVector ∈ S.carrier) : SuperVOASubalgebra W where
  carrier := S.carrier
  vacuum_mem := S.vacuum_mem
  conformal_mem := hω
  smul_mem := S.mode_mem
  wt_graded h _ hv := homogProj_mem_of_isInternal_comap W.grading S.weight_internal h hv
  par_graded p _ hv := homogProj_mem_of_isInternal_comap W.parity S.parity_internal p hv

/-- The near-VOA on such a subalgebra has the same underlying vertex superalgebra. -/
theorem toVOASubalgebra_toSuperVertexAlgebra (hω : W.conformalVector ∈ S.carrier) :
    (S.toVOASubalgebra hω).toSuperNearVOA.toSuperVertexAlgebra = S.toSuperVertexAlgebra := rfl

end SuperVertexSubalgebra

end VOA
