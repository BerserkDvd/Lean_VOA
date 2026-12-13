/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.GeneratedMoments
import VOA.Core.InvariantFormCanonicalPStep

/-!
# Descent of a generated subalgebra under comparison of projected words

A separating test on the target suffices to obtain a surjection.
The same test on the source may have a kernel.
-/

namespace VOA.VacuumMoments
open VOASubalgebra
noncomputable section

variable {ι V U M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
  {Z : VertexOperatorAlgebra V} {T : VertexOperatorAlgebra U} {g : ι → V} {f : ι → U}

/-- Intertwining generator modes suffices for a linear map with arbitrary kernel. -/
theorem Cyclic.linear_hom_of_modes (hg : Cyclic Z g) (e : V →ₗ[ℂ] U)
    (hv : e Z.vacuum = T.vacuum)
    (hm : ∀ i n x, e (Z.smul (g i) n x) = T.smul (e (g i)) n (e x)) :
    IsVOAHom Z T e := by
  refine ⟨hv, ?_⟩
  refine hg.induction (P := fun u => ∀ n x, e (Z.smul u n x) = T.smul (e u) n (e x))
    ?_ ?_ ?_ ?_ ?_
  · intro n x
    simp
  · intro a b ha hb n x
    simp only [PreVertexAlgebra.smul_add_left, map_add, ha, hb]
  · intro c a ha n x
    simp only [PreVertexAlgebra.smul_smul_left, map_smul, ha]
  · intro n x
    simp only [hv, PreVertexAlgebra.smul_vacuum_left]
    split_ifs <;> simp
  · intro i m a ha n x
    rw [hm, Z.mode_iterate, T.mode_iterate, map_finsum _
      (mode_iterate_body_support_finite (W := Z) (u := g i) (a := a) (b := x) m n)]
    refine finsum_congr fun j => ?_
    rw [map_smul, map_sub, map_smul, hm, ha, ha, hm]

/-- Surjection with prescribed values under the target test. -/
theorem projected_surjection (hg : Cyclic Z g) (hf : Cyclic T f)
    (p : V →ₗ[ℂ] M) (q : U →ₗ[ℂ] M) (hq : Function.Injective q)
    (he : ∀ w, p (act Z g w Z.vacuum) = q (act T f w T.vacuum)) :
    ∃ e : V →ₗ[ℂ] U, IsVOAHom Z T e ∧ Function.Surjective e ∧
      (∀ i, e (g i) = f i) ∧ ∀ x, q (e x) = p x := by
  have hr : LinearMap.range p = LinearMap.range q := by
    have H : p ∘ (fun w => act Z g w Z.vacuum) = q ∘ (fun w => act T f w T.vacuum) :=
      funext he
    have E := congrArg (fun a : Word ι → M => Submodule.span ℂ (Set.range a)) H
    unfold Cyclic at hg hf
    simpa only [Set.range_comp, ← Submodule.map_span, hg, hf, Submodule.map_top] using E
  let F := LinearEquiv.ofInjective q hq
  let e := F.symm.toLinearMap.comp
    (p.codRestrict (LinearMap.range q) fun x => hr ▸ LinearMap.mem_range_self p x)
  have h (x : V) : q (e x) = p x := by
    dsimp only [e, F, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  have surj : Function.Surjective e := by
    intro u
    have hmem : q u ∈ LinearMap.range p := by rw [hr]; exact LinearMap.mem_range_self q u
    obtain ⟨x,hx⟩ := hmem
    exact ⟨x,hq ((h x).trans hx)⟩
  have hw (w) : e (act Z g w Z.vacuum) = act T f w T.vacuum :=
    hq ((h _).trans (he w))
  have hv : e Z.vacuum = T.vacuum := hw []
  have hm (i : ι) (n : ℤ) (x : V) : e (Z.smul (g i) n x) = T.smul (f i) n (e x) := by
    have hx : x ∈ Submodule.span ℂ (Set.range fun w => act Z g w Z.vacuum) :=
      hg.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ ih jh => simp only [map_add, PreVertexAlgebra.smul_add_right, ih, jh]
    | smul c x _ ih => simp only [map_smul, PreVertexAlgebra.smul_smul_right, ih]
    | mem v hv' =>
      obtain ⟨w,rfl⟩ := hv'
      rw [hw]
      exact hw ((i,n)::w)
  have hgen (i : ι) : e (g i) = f i := by
    simpa only [hv, PreVertexAlgebra.smul_vacuum_neg_one] using hm i (-1) Z.vacuum
  exact ⟨e, hg.linear_hom_of_modes e hv (fun i n x => by rw [hgen, hm]), surj, hgen, h⟩

variable (Z g T f) (p : V →ₗ[ℂ] M) (q : U →ₗ[ℂ] M)

local notation "A" => generated Z (Set.range g)
local notation "B" => generated T (Set.range f)

/-- Conformal descent with the kernel detected by the source test. -/
def GeneratedDescent : Prop :=
  ∃! e : (A).carrier →ₗ[ℂ] (B).carrier,
    IsVOAHom (A).toVOA (B).toVOA e ∧ Function.Surjective e ∧
    (∀ i, e (generatedMark Z g i) = generatedMark T f i) ∧
    e (A).toVOA.conformalVector = (B).toVOA.conformalVector ∧
    (∀ x, q (e x).val = p x.val) ∧ LinearMap.ker e = LinearMap.ker (p.comp (A).carrier.subtype)

theorem generated_descent (hq : Function.Injective q)
    (he : ∀ w, p (act Z g w Z.vacuum) = q (act T f w T.vacuum))
    (i : ι) {c : ℂ} (hc : c ≠ 0) (hi : g i = c • Z.conformalVector)
    (hj : f i = c • T.conformalVector) : GeneratedDescent Z T g f p q := by
  let a := (A).carrier.subtype
  let b := (B).carrier.subtype
  have hq' : Function.Injective (q.comp b) := hq.comp (Submodule.subtype_injective _)
  have test (w) : (p.comp a) (act (A).toVOA (generatedMark Z g) w (A).toVOA.vacuum) =
      (q.comp b) (act (B).toVOA (generatedMark T f) w (B).toVOA.vacuum) := by
    have hZ := map_act (generated_inclusion Z g) (g := generatedMark Z g) (f := g)
      (fun _ => rfl) w (A).toVOA.vacuum
    have hT := map_act (generated_inclusion T f) (g := generatedMark T f) (f := f)
      (fun _ => rfl) w (B).toVOA.vacuum
    exact (congrArg p hZ).trans ((he w).trans (congrArg q hT.symm))
  obtain ⟨e,hom,surj,hgen,eq⟩ := projected_surjection
    (generated_cyclic Z g (generated_stress Z g hc i hi))
    (generated_cyclic T f (generated_stress T f hc i hj)) (p.comp a) (q.comp b) hq' test
  refine ⟨e, ⟨hom, surj, hgen, ?_, eq, ?_⟩, ?_⟩
  · have h := hgen i
    have ha : generatedMark Z g i = c • (A).toVOA.conformalVector := Subtype.ext hi
    have hb : generatedMark T f i = c • (B).toVOA.conformalVector := Subtype.ext hj
    rw [ha, hb, map_smul] at h
    exact smul_right_injective _ hc h
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← eq, map_eq_zero_iff _ hq']
  · intro e' h'
    exact LinearMap.ext fun x => hq' ((h'.2.2.2.2.1 x).trans (eq x).symm)


end
end VOA.VacuumMoments
