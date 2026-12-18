/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.SortedSlots
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Products over slots: change of states, blocks, tensor products

Three operations on the products `KoszulSlots.sprod` of operators over the slots of a
finitely supported family of states, in increasing order of the slots.

* **Change of states** (`sprod_mapRange`): if the operator of a slot depends on its state only
  through an additive function of the state, the product is the product over the family of the
  values of the function.
* **Blocks** (`sprod_mapDomain_add`): for a strictly increasing map of slots whose values on
  the support of the first family lie below the support of the second, the product over the
  sum of the transported first family and the second is the product of the two products.
* **Tensor products** (`sprod_tmul`): if the operator of every slot acts on the pure tensors
  factor by factor, so does the product.

## Main declarations

* `KoszulSlots.sprod_congr`, `sprod_mapRange`, `sprod_mapDomain_add`, `sprod_mapDomain`,
  `sprod_tmul`.
-/

namespace VOA.KoszulSlots

open Module (End)
open scoped TensorProduct

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable {Λ : Type*} [LinearOrder Λ]

/-- The product depends only on the operators of the states of the support. -/
theorem sprod_congr {T : Type*} [AddZeroClass T] {G G' : Λ → T → End ℂ M} (κ : Λ →₀ T)
    (h : ∀ l ∈ κ.support, G l (κ l) = G' l (κ l)) : sprod G κ = sprod G' κ := by
  rw [sprod, sprod]
  congr 1
  exact List.map_congr_left fun l hl => h l ((Finset.mem_sort _).mp hl)

theorem mapRange_single_add {T T' : Type*} [AddZeroClass T] [AddZeroClass T'] (f : T → T')
    (hf : f 0 = 0) (hadd : ∀ x y, f (x + y) = f x + f y) (a : Λ) (t : T) (κ : Λ →₀ T) :
    (Finsupp.single a t + κ).mapRange f hf = Finsupp.single a (f t) + κ.mapRange f hf := by
  ext c
  rw [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.add_apply, hadd, Finsupp.mapRange_apply,
    Finsupp.single_apply, Finsupp.single_apply, apply_ite f, hf]

/-- **Change of states.** -/
theorem sprod_mapRange {T T' : Type*} [AddZeroClass T] [AddZeroClass T'] (f : T → T')
    (hf : f 0 = 0) (hadd : ∀ x y, f (x + y) = f x + f y) {H : Λ → T' → End ℂ M}
    (hH : ∀ l, H l 0 = 1) (κ : Λ →₀ T) :
    sprod (fun l t => H l (f t)) κ = sprod H (κ.mapRange f hf) := by
  induction κ using Finsupp.induction_on_min with
  | zero => rw [Finsupp.mapRange_zero, sprod_zero, sprod_zero]
  | single_add a t κ hκ ht ih =>
    have hsup : ∀ c ∈ (κ.mapRange f hf).support, a < c := fun c hc =>
      hκ c (Finsupp.support_mapRange hc)
    rw [sprod_single_add _ hκ ht, ih, mapRange_single_add f hf hadd,
      sprod_single_add' hH (f t) hsup]

/-- **Blocks.** -/
theorem sprod_mapDomain_add {Λ' : Type*} [LinearOrder Λ'] {T : Type*} [AddCommMonoid T]
    (emb : Λ → Λ') (hemb : StrictMono emb) (G : Λ' → T → End ℂ M) (μ : Λ →₀ T) (ν : Λ' →₀ T)
    (h : ∀ l ∈ μ.support, ∀ l' ∈ ν.support, emb l < l') :
    sprod G (μ.mapDomain emb + ν) = sprod (fun l => G (emb l)) μ * sprod G ν := by
  classical
  induction μ using Finsupp.induction_on_min with
  | zero => rw [Finsupp.mapDomain_zero, zero_add, sprod_zero, one_mul]
  | single_add a t μ hμ ht ih =>
    have ha : a ∈ (Finsupp.single a t + μ).support := by
      rw [Finsupp.mem_support_iff, single_add_apply_self hμ]
      exact ht
    have hsub : ∀ c ∈ μ.support, c ∈ (Finsupp.single a t + μ).support := by
      intro c hc
      rw [Finsupp.mem_support_iff, single_add_apply_of_mem hμ hc]
      exact Finsupp.mem_support_iff.mp hc
    have hlt : ∀ c ∈ (μ.mapDomain emb + ν).support, emb a < c := by
      intro c hc
      rcases Finset.mem_union.mp (Finsupp.support_add hc) with h1 | h2
      · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
        exact hemb (hμ c' hc')
      · exact h a ha c h2
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_assoc, sprod_single_add G hlt ht,
      ih fun l hl l' hl' => h l (hsub l hl) l' hl', sprod_single_add _ hμ ht, mul_assoc]

/-- The product over a transported family. -/
theorem sprod_mapDomain {Λ' : Type*} [LinearOrder Λ'] {T : Type*} [AddCommMonoid T]
    (emb : Λ → Λ') (hemb : StrictMono emb) (G : Λ' → T → End ℂ M) (μ : Λ →₀ T) :
    sprod G (μ.mapDomain emb) = sprod (fun l => G (emb l)) μ := by
  have h := sprod_mapDomain_add emb hemb G μ 0 fun _ _ l' hl' => by
    rw [Finsupp.support_zero] at hl'
    exact absurd hl' (Finset.notMem_empty l')
  rwa [add_zero, sprod_zero, mul_one] at h

/-- **Tensor products.** -/
theorem sprod_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : Type*} [AddZeroClass T] {G : Λ → T → End ℂ (A ⊗[ℂ] B)} {G₁ : Λ → T → End ℂ A}
    {G₂ : Λ → T → End ℂ B}
    (h : ∀ l t (v : A) (f : B), G l t (v ⊗ₜ[ℂ] f) = G₁ l t v ⊗ₜ[ℂ] G₂ l t f) (κ : Λ →₀ T)
    (v : A) (f : B) : sprod G κ (v ⊗ₜ[ℂ] f) = sprod G₁ κ v ⊗ₜ[ℂ] sprod G₂ κ f := by
  rw [sprod, sprod, sprod]
  generalize κ.support.sort (· ≤ ·) = L
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, ih, h]

end VOA.KoszulSlots
