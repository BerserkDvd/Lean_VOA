/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixCasimir

/-!
# Traces on the image of the Casimir

The inverse of the restricted Casimir commutes with the root maps
between its weight spaces. Inserting it into the trace identity counts
the dimensions of these spaces.
-/

namespace VOA.TypeAWeyl
open Module Finset
noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

namespace Action.Stable
variable {A : Action n M} {G : Submodule ℂ M} (h : A.Stable G)
local notation "S" => A.imageSpace G

def step (i j : I) {w u : Wt} (e : u = w + root i j) :
    S w →ₗ[ℂ] S u :=
  (A.E i j).restrict fun _ hx => e.symm ▸ h.image_move i j hx

def product (i j : I) (w : Wt) : End ℂ (S w) :=
  (A.E i j * A.E j i).restrict fun _ hx => by
    have e := h.image_move i j (h.image_move j i hx)
    rwa [root, root, add_assoc, sub_add_sub_cancel, sub_self, add_zero] at e

def C (w : Wt) : End ℂ (S w) :=
  A.cas.restrict fun x hx => ⟨x, h.image_le _ hx, rfl⟩

variable [FiniteDimensional ℂ G]

def inverse (w : Wt) : End ℂ (S w) :=
  (LinearEquiv.ofInjectiveEndo (h.C w) (by
    intro x y e
    apply sub_eq_zero.mp
    apply Subtype.ext
    exact h.image_kernel (x-y).property (congrArg Subtype.val
      (show h.C w (x-y) = 0 by rw [map_sub, e, sub_self])))).symm.toLinearMap

theorem right_inv (w : Wt) (x : S w) : h.C w (h.inverse w x) = x :=
  (LinearEquiv.ofInjectiveEndo (h.C w) _).apply_symm_apply x

theorem inverse_step (i j : I) {w u : Wt} (e : u = w + root i j) (x : S w) :
    h.step i j e (h.inverse w x) = h.inverse u (h.step i j e x) := by
  have inj : Function.Injective (h.C u) :=
    LinearMap.injective_iff_surjective.mpr fun v => ⟨_, h.right_inv u v⟩
  apply inj
  rw [right_inv]
  have hc (y : S w) : h.C u (h.step i j e y) = h.step i j e (h.C w y) :=
    Subtype.ext (A.cas_comm i j _)
  rw [hc, right_inv]

def entry (i j : I) (w : Wt) : ℂ :=
  LinearMap.trace ℂ (S w) (h.inverse w ∘ₗ h.product i j w)

def scalar (w : Wt) : ℂ := LinearMap.trace ℂ (S w) (h.inverse w)

theorem cycle (i j : I) (w : Wt) :
    h.entry i j (w + root i j) = h.entry j i w := by
  let f := h.step i j (w := w) rfl
  let g := h.step j i (w := w + root i j) (u := w) (by
    rw [root, root, add_assoc, sub_add_sub_cancel, sub_self, add_zero])
  have e := LinearMap.trace_comp_comm' f (h.inverse w ∘ₗ g)
  refine Eq.trans ?_ e.symm
  apply congrArg (LinearMap.trace ℂ _)
  apply LinearMap.ext
  intro x
  exact (h.inverse_step i j rfl (g x)).symm

theorem trace_step (i j : I) (w : Wt) :
    h.entry i j w - h.entry i j (w + root i j) =
      (w i : ℂ) * h.scalar w - (w j : ℂ) * h.scalar w := by
  have eq : h.product i j w - h.product j i w =
      (w i : ℂ) • LinearMap.id - (w j : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx := (h.image_le w x.property).2
    change A.E i j (A.E j i x.val) - A.E j i (A.E i j x.val) =
      (w i : ℂ) • x.val - (w j : ℂ) • x.val
    rw [A.comm i j j i, ite_eq_left rfl, ite_eq_left rfl, hx, hx, add_sub_cancel_left]
  rw [cycle, entry, entry, ← map_sub, ← LinearMap.comp_sub, eq, LinearMap.comp_sub,
    LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.comp_id, map_sub, map_smul, map_smul]
  rfl

theorem trace_diag (i : I) (w : Wt) : h.entry i i w = (w i : ℂ)^2 * h.scalar w := by
  have eq : h.product i i w = (w i : ℂ)^2 • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx := (h.image_le w x.property).2 i
    change A.E i i (A.E i i x.val) = (w i : ℂ)^2 • x.val
    rw [hx, map_smul, hx, smul_smul, sq]
  rw [entry, eq, LinearMap.comp_smul, LinearMap.comp_id, map_smul]
  rfl

theorem trace_sum (w : Wt) :
    ∑ i, ∑ j, h.entry i j w = finrank ℂ (S w) := by
  have eq : (∑ i, ∑ j, h.product i j w) = h.C w := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.sum_apply, Submodule.coe_sum]
    exact (A.cas_apply x.val).symm
  have e : h.inverse w ∘ₗ h.C w = LinearMap.id := by
    have surj : Function.Surjective (h.C w) := fun v => ⟨_, h.right_inv w v⟩
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    exact (LinearMap.injective_iff_surjective.mpr surj) (h.right_inv w _)
  simp only [entry, ← map_sum]
  rw [← LinearMap.trace_id ℂ (S w), ← e, ← eq]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]

end Action.Stable
end
end VOA.TypeAWeyl
