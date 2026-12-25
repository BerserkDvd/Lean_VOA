/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Modules.ModuleMaps
import VOA.Modules.RationalityLattice

/-!
# Weak modules along linear equivalences

The structure of a weak module is carried along a linear equivalence (`WeakModule.transport`), and
an equivalent module of an irreducible module is irreducible (`WeakModule.Equiv.irreducible`).

## Main declarations

* `WeakModule.transport`, `transport_mode`, `transport_mode_eq`, `transportEquiv`,
  `exists_of_equiv`.
* `WeakModule.comap_mode`, `WeakModule.Equiv.comap`, `WeakModule.comap_irreducible` — the pullback
  of an irreducible module along a surjective homomorphism is irreducible.
* `WeakModule.Equiv.symm`, `WeakModule.Equiv.trans`, `WeakModule.Equiv.irreducible`.
-/

namespace VOA.WeakModule

open Module (End)

universe u v w

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}
  {M : Type v} [AddCommGroup M] [Module ℂ M] {N : Type w} [AddCommGroup N] [Module ℂ N]

/-- **The weak module structure carried along a linear equivalence.** -/
def transport (A : WeakModule W M) (e : N ≃ₗ[ℂ] M) : WeakModule W N where
  YM :=
    { toFun := fun u n => e.symm.toLinearMap ∘ₗ A.YM u n ∘ₗ e.toLinearMap
      map_add' := fun u v => by
        funext n
        refine LinearMap.ext fun x => ?_
        exact (congrArg e.symm (LinearMap.congr_fun (congrFun (A.YM.map_add u v) n) (e x))).trans
          (map_add e.symm _ _)
      map_smul' := fun c u => by
        funext n
        refine LinearMap.ext fun x => ?_
        exact (congrArg e.symm (LinearMap.congr_fun (congrFun (A.YM.map_smul c u) n) (e x))).trans
          (map_smul e.symm _ _) }
  vacuum_YM := by
    funext n
    ext x
    change e.symm (A.YM W.vacuum n (e x)) = _
    rw [A.vacuum_YM, FormalDist.one_apply, FormalDist.one_apply]
    split_ifs
    · exact e.symm_apply_apply x
    · exact map_zero e.symm
  truncation u x := by
    obtain ⟨K, hK⟩ := A.truncation u (e x)
    refine ⟨K, fun n hn => ?_⟩
    change e.symm (mode (A.YM u) n (e x)) = 0
    rw [hK n hn, map_zero]
  jacobi u v x ℓ m n := by
    refine e.injective ((e.toAddEquiv.map_finsum _).trans (Eq.trans ?_
      (e.toAddEquiv.map_finsum _).symm))
    refine (finsum_congr fun i => ?_).trans ((A.jacobi u v (e x) ℓ m n).trans
      (finsum_congr fun i => ?_))
    · change e ((negOnePow i * cbz ℓ i) • (e.symm (mode (A.YM u) (ℓ + m - i)
        (e (e.symm (mode (A.YM v) (n + i) (e x))))) - negOnePow ℓ • e.symm
          (mode (A.YM v) (ℓ + n - i) (e (e.symm (mode (A.YM u) (m + i) (e x))))))) = _
      rw [map_smul, map_sub, map_smul]
      simp only [e.apply_symm_apply]
    · change _ = e (cbz m i • e.symm (mode (A.YM (W.smul u (ℓ + i) v)) (m + n - i) (e x)))
      rw [map_smul, e.apply_symm_apply]

/-- The modes of the transported structure. -/
theorem transport_mode (A : WeakModule W M) (e : N ≃ₗ[ℂ] M) (u : 𝒱) (n : ℤ) (x : N) :
    mode ((A.transport e).YM u) n x = e.symm (mode (A.YM u) n (e x)) := rfl

/-- The modes of the transported structure, from an intertwining property. -/
theorem transport_mode_eq (A : WeakModule W M) (e : N ≃ₗ[ℂ] M) {u : 𝒱} {n : ℤ} {x y : N}
    (h : e y = mode (A.YM u) n (e x)) : mode ((A.transport e).YM u) n x = y := by
  rw [transport_mode, ← h, e.symm_apply_apply]

/-- The linear equivalence as an equivalence of weak modules. -/
def transportEquiv (A : WeakModule W M) (e : N ≃ₗ[ℂ] M) : (A.transport e).Equiv A where
  toLinearEquiv := e
  map_mode u n x := by rw [transport_mode, e.apply_symm_apply]

/-- The inverse of an equivalence of weak modules. -/
def Equiv.symm {A : WeakModule W M} {B : WeakModule W N} (e : A.Equiv B) : B.Equiv A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mode u n x := by
    rw [LinearEquiv.symm_apply_eq, e.map_mode, LinearEquiv.apply_symm_apply]

/-- The composition of two equivalences. -/
def Equiv.trans {A : WeakModule W M} {B : WeakModule W N} {L : Type*} [AddCommGroup L] [Module ℂ L]
    {C : WeakModule W L} (e : A.Equiv B) (f : B.Equiv C) : A.Equiv C where
  toLinearEquiv := e.toLinearEquiv.trans f.toLinearEquiv
  map_mode u n x := by
    rw [LinearEquiv.trans_apply, e.map_mode, f.map_mode, LinearEquiv.trans_apply]

/-- **An equivalent module of an irreducible module is irreducible.** -/
theorem Equiv.irreducible {A : WeakModule W M} {B : WeakModule W N} (e : A.Equiv B)
    (hB : B.IsIrreducible) : A.IsIrreducible := by
  obtain ⟨hn, hs⟩ := hB
  refine ⟨e.toLinearEquiv.toEquiv.nontrivial, fun P => ?_⟩
  have h := hs
    { carrier := P.carrier.map e.toLinearEquiv.toLinearMap
      act_mem := by
        rintro u n _ ⟨x, hx, rfl⟩
        exact ⟨_, P.act_mem u n hx, e.map_mode u n x⟩ }
  rcases h with h | h
  · exact Or.inl (Submodule.map_eq_bot_iff.mp h)
  · refine Or.inr (eq_top_iff.mpr fun x _ => ?_)
    have h1 : e.toLinearEquiv x ∈ P.carrier.map e.toLinearEquiv.toLinearMap := by
      change P.carrier.map e.toLinearEquiv.toLinearMap = ⊤ at h
      rw [h]
      exact Submodule.mem_top
    obtain ⟨y, hy, hxy⟩ := h1
    exact e.toLinearEquiv.injective hxy ▸ hy

/-- An irreducible module `A`, carried along a linear equivalence that intertwines its modes with
given operators, is an irreducible module with these operators as modes, equivalent to every module
that is equivalent to `A`. -/
theorem exists_of_equiv {L : Type*} [AddCommGroup L] [Module ℂ L] {A : WeakModule W M}
    (hA : A.IsIrreducible) {C : WeakModule W L} (hC : Nonempty (A.Equiv C)) (e : M ≃ₗ[ℂ] N)
    {T : 𝒱 → ℤ → M → M} {T' : 𝒱 → ℤ → N → N}
    (hT : ∀ a m x, mode (A.YM a) m x = T a m x) (he : ∀ a m x, e (T a m x) = T' a m (e x)) :
    ∃ A' : WeakModule W N, (∀ a m x, mode (A'.YM a) m x = T' a m x) ∧ A'.IsIrreducible ∧
      Nonempty (A'.Equiv C) := by
  refine ⟨A.transport e.symm, fun a m y => ?_, (transportEquiv A e.symm).irreducible hA,
    hC.map fun f => (transportEquiv A e.symm).trans f⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [transport_mode, LinearEquiv.symm_symm, e.symm_apply_apply, hT, he]

section Comap

variable {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℂ 𝒲] {T : VertexOperatorAlgebra 𝒲} {φ : 𝒱 →ₗ[ℂ] 𝒲}

theorem comap_mode (A : WeakModule T M) (hφ : IsVOAHom W T φ) (u : 𝒱) (n : ℤ) (x : M) :
    mode ((A.comap hφ).YM u) n x = mode (A.YM (φ u)) n x := rfl

/-- The pullback of an irreducible module along a surjective homomorphism is irreducible. -/
theorem comap_irreducible {A : WeakModule T M} (hA : A.IsIrreducible) (hφ : IsVOAHom W T φ)
    (hs : Function.Surjective φ) : (A.comap hφ).IsIrreducible :=
  ⟨hA.1, fun P => hA.2
    { carrier := P.carrier
      act_mem := fun u n x hx => by
        obtain ⟨u, rfl⟩ := hs u
        exact P.act_mem u n hx }⟩

/-- The pullbacks of equivalent modules are equivalent. -/
def Equiv.comap {A : WeakModule T M} {B : WeakModule T N} (e : A.Equiv B) (hφ : IsVOAHom W T φ) :
    (A.comap hφ).Equiv (B.comap hφ) where
  toLinearEquiv := e.toLinearEquiv
  map_mode u n x := e.map_mode (φ u) n x

end Comap

end VOA.WeakModule
