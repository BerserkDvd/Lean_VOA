/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.RelativeCochain.TensorEnergy

/-!
# Relative comparison with a joint kernel

An abstract criterion for a current action with energy J. The auxiliary
vacuum module U and the ghost module F are kept separate. The only
assumption on the degeneracy of the ghost ground states is made after
intersecting with the antighost kernels.
-/

namespace VOA.RelativeCochain.Spectral
open Module TensorProduct
noncomputable section
variable {K V U F ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [AddCommGroup F] [Module K F]

/-- Ground states satisfying the specified constraints form one vacuum line. -/
structure Ground (K W ι : Type*) [Field K] [AddCommGroup W] [Module K W] where
  H : End K W
  osc : Oscillator H
  vac : W
  ε : W →ₗ[K] K
  norm : ε vac = 1
  zero : H vac = 0
  b : ι → End K W
  clean : ∀ w, H w = 0 → (∀ a, b a w = 0) → w = ε w • vac

variable (C : ZGradedComplex K) (S : Submodule K V)
  (u : Ground K U Empty) (f : Ground K F ι)

/-- A representation of the relative complex in the tensor product.
Any further relative restrictions are allowed as long as the vacuum
representatives of the given kernel S satisfy them. -/
structure Realization where
  embed : C.carrier →ₗ[K] (V ⊗[K] U) ⊗[K] F
  faithful : Function.Injective embed
  horizontal : ∀ x a, (f.b a).lTensor (V ⊗[K] U) (embed x) = 0
  i : S →ₗ[K] C.carrier
  pure : ∀ v, embed (i v) = (v.val ⊗ₜ[K] u.vac) ⊗ₜ[K] f.vac
  closed : ∀ v, C.d (i v) = 0
  deg : ∀ v, i v ∈ C.degSub 0
  separate : ∀ j, j ≠ 0 → Disjoint (C.degSub j) (C.degSub 0)

namespace Realization

variable {C S u f} (A : Realization C S u f)
variable (J : End K V) (G : End K C.carrier)

/-- The anticommutator identity in the ambient tensor product. -/
def Identity : Prop := ∀ x, A.embed (energy C G x) =
  total (total J u.H) f.H (A.embed x)

theorem injective : Function.Injective A.i := by
  intro x y h
  have e := congrArg (fun z => right u.ε (right f.ε (A.embed z))) h
  simp only [A.pure, right_pure, f.norm, one_smul, u.norm] at e
  exact Subtype.ext e

variable {J G}

theorem semisimple (hj : Regular J) (he : A.Identity J G) (x : C.carrier)
    (hx : energy C G (energy C G x) = 0) : energy C G x = 0 := by
  apply A.faithful
  rw [map_zero, he]
  apply ((hj.total u.osc).total f.osc).zero
  rw [← he, ← he, hx, map_zero]

theorem kernel (hj : Regular J) (hs : ∀ v, J v = 0 ↔ v ∈ S) (he : A.Identity J G)
    (x : C.carrier) : energy C G x = 0 ↔ x ∈ LinearMap.range A.i := by
  constructor
  · intro hx
    have h := (he x).symm
    rw [hx, map_zero] at h
    obtain ⟨ha,pa⟩ := peel (hj.total u.osc) f.osc f.b f.vac f.ε f.clean h (A.horizontal x)
    obtain ⟨hv,pv⟩ := peel hj u.osc u.b u.vac u.ε u.clean ha (fun a => nomatch a)
    refine ⟨⟨_, (hs _).mp hv⟩, A.faithful ?_⟩
    rw [A.pure]
    exact (congrArg (fun z => z ⊗ₜ[K] f.vac) pv.symm).trans pa.symm
  · rintro ⟨v, rfl⟩
    apply A.faithful
    rw [he, A.pure, map_zero]
    simp [total, u.zero, f.zero, (hs _).mpr v.property]

/-- No simplicity, Euler characteristic, dimension bound, or unitarity hypothesis. -/
def contraction (hj : Regular J) (hs : ∀ v, J v = 0 ↔ v ∈ S)
    (hg : Lowers C G) (he : A.Identity J G) (hf : LocallyFinite (energy C G)) :
    Retraction C A.i :=
  retract hg hf (A.semisimple hj he) (A.kernel hj hs he) A.injective A.closed
    (fun j h v hv => A.injective (by
      rw [map_zero]; exact Submodule.disjoint_def.mp (A.separate j h) _ hv (A.deg v)))

theorem comparison (hj : Regular J) (hs : ∀ v, J v = 0 ↔ v ∈ S)
    (hg : Lowers C G) (he : A.Identity J G) (hf : LocallyFinite (energy C G)) :
    (inclusion C A.i A.deg A.closed).IsQuasiIso ∧
    (∀ j, j ≠ 0 → C.IsAcyclicAt j) ∧
    (∀ x, C.d x = 0 → ∃! v, ∃ y, C.d y = x - A.i v) := by
  let R := A.contraction hj hs hg he hf
  exact ⟨(R.comparison A.deg A.closed).1, fun _ h => R.acyclic h, fun _ h => R.representatives h⟩

end Realization
end
end VOA.RelativeCochain.Spectral
