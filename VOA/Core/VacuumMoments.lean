/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.RigidityBridge
import VOA.Core.SimpleImage

/-!
# Simple vertex algebras from scalar vacuum moments

A word is read in operator order. Its scalar moment is the vacuum coefficient
of its action on the vacuum. The map taking a state to all its matrix elements
against words embeds a simple cyclic VOA into a common space of functions.
Its image is spanned by the columns of the matrix `(moment (u ++ v)) u v`.

The proof uses simplicity to separate states. It needs no choice of invariant
form, basis, grading on the alphabet, or a priori identification of the carriers.
The same construction identifies any two states with matching matrix elements,
including the conformal vectors when these match.
-/

namespace VOA.VacuumMoments

noncomputable section

variable {ι V U : Type*}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Ordered generator modes, including both creation and annihilation modes. -/
abbrev Word (ι : Type*) := List (ι × ℤ)

variable (W : VertexOperatorAlgebra V) (g : ι → V)

/-- Apply the rightmost letter first. -/
def act : Word ι → Module.End ℂ V
  | [] => LinearMap.id
  | (i, n) :: w => (mode (W.Y (g i)) n).comp (act w)

@[simp] theorem act_nil (x : V) : act W g [] x = x := rfl

@[simp] theorem act_cons (i : ι) (n : ℤ) (w : Word ι) (x : V) :
    act W g ((i, n) :: w) x = W.smul (g i) n (act W g w x) := rfl

theorem act_append (u v : Word ι) (x : V) :
    act W g (u ++ v) x = act W g u (act W g v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => obtain ⟨i, n⟩ := a; simp only [List.cons_append, act_cons, ih]

/-- The states generated from the vacuum span the carrier. -/
def Cyclic : Prop :=
  Submodule.span ℂ (Set.range fun w => act W g w W.vacuum) = ⊤

/-- LeanVOA strong generation implies cyclicity, even for an infinite alphabet. -/
theorem cyclic_of_strong (h : iterProdSpan W (Set.range g) = ⊤) : Cyclic W g := by
  apply eq_top_iff.mpr
  rw [← h]
  apply Submodule.span_mono
  intro x hx
  change IsIterProd W (Set.range g) x at hx
  induction hx with
  | vacuum => exact ⟨[], rfl⟩
  | step s hs m _ _ _ ih =>
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨w, rfl⟩ := ih
    exact ⟨(i, -m) :: w, rfl⟩

/-- The canonical vacuum bra, obtained by projecting to degree zero. -/
def bra (hv : W.vacuum ≠ 0) : V →ₗ[ℂ] ℂ :=
  (RigidBridge.vacCoeff W hv).comp
    ((piHom W 0).codRestrict (W.grading 0) (piHom_mem W 0))

@[simp] theorem bra_vacuum (hv : W.vacuum ≠ 0) : bra W hv W.vacuum = 1 := by
  apply (RigidBridge.vacCoeff_eq_iff hv _ _).mpr
  change piHom W 0 W.vacuum = _
  rw [piHom_of_mem W W.vacuum_mem, one_smul]

theorem bra_vanish (hv : W.vacuum ≠ 0) {n : ℤ} (hn : n ≠ 0)
    {v : V} (hw : v ∈ W.grading n) : bra W hv v = 0 := by
  apply (RigidBridge.vacCoeff_eq_iff hv _ _).mpr
  change piHom W 0 v = _
  rw [piHom_of_mem_ne W hn hw, zero_smul]

/-- Naturality of the vacuum functional under graded linear maps preserving the vacuum. -/
theorem bra_map {T : VertexOperatorAlgebra U} (hv : W.vacuum ≠ 0) (ht : T.vacuum ≠ 0)
    {φ : V →ₗ[ℂ] U} (h0 : φ W.vacuum = T.vacuum)
    (hgr : ∀ n : ℤ, ∀ v ∈ W.grading n, φ v ∈ T.grading n) (x : V) :
    bra T ht (φ x) = bra W hv x := by
  have hx : x ∈ Submodule.span ℂ {v | IsHomog W v} :=
    (span_homog_eq_top W).symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem v h =>
    obtain ⟨n, hn⟩ := h
    by_cases hz : n = 0
    · subst n
      rw [W.vacuum_grade, Submodule.mem_span_singleton] at hn
      obtain ⟨c, rfl⟩ := hn
      rw [map_smul, map_smul, map_smul, h0, bra_vacuum, bra_vacuum]
    · rw [bra_vanish W hv hz hn, bra_vanish T ht hz (hgr _ _ hn)]
  | zero => simp
  | add v u _ _ hv hu => rw [map_add, map_add, map_add, hv, hu]
  | smul c v _ hv => rw [map_smul, map_smul, map_smul, hv]

/-- The vacuum bra does not depend on the other products. -/
theorem bra_eq (W' : VertexOperatorAlgebra V) (hv : W.vacuum ≠ 0) (hv' : W'.vacuum ≠ 0)
    (h0 : W.vacuum = W'.vacuum) (hgr : W.grading = W'.grading) :
    bra W hv = bra W' hv' :=
  LinearMap.ext fun x =>
    (bra_map W hv hv' (φ := LinearMap.id) h0 (fun _ _ h => hgr ▸ h) x).symm

/-- All scalar matrix elements of a state against generator words. -/
def probe (hv : W.vacuum ≠ 0) : V →ₗ[ℂ] (Word ι → ℂ) :=
  LinearMap.pi fun w => (bra W hv).comp (act W g w)

/-- A coefficient of the vacuum correlator of the marked fields. -/
def moment (hv : W.vacuum ≠ 0) (w : Word ι) : ℂ :=
  probe W g hv W.vacuum w

theorem moment_eq (hv : W.vacuum ≠ 0) (w : Word ι) :
    moment W g hv w = bra W hv (act W g w W.vacuum) := rfl

/-- Compare scalar coefficients via a calculation of the generator-mode action
on a fixed graded space. -/
theorem moment_of_act_smul (W' : VertexOperatorAlgebra V) (g' : ι → V)
    (hv : W.vacuum ≠ 0) (hv' : W'.vacuum ≠ 0)
    (h0 : W.vacuum = W'.vacuum) (hgr : W.grading = W'.grading)
    (w : Word ι) (c : ℂ) (h : act W g w W.vacuum = c • act W' g' w W'.vacuum) :
    moment W g hv w = c * moment W' g' hv' w := by
  rw [moment_eq, moment_eq, h, map_smul, smul_eq_mul, bra_eq W W' hv hv' h0 hgr]

theorem probe_act (hv : W.vacuum ≠ 0) (x : V) (u v : Word ι) :
    probe W g hv (act W g v x) u = probe W g hv x (u ++ v) :=
  congrArg (bra W hv) (act_append W g u v x).symm

variable {W g} {T : VertexOperatorAlgebra U} {f : ι → U}

/-- Linear induction on a cyclic family of modes. -/
theorem Cyclic.induction (hg : Cyclic W g) {P : V → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (scale : ∀ c : ℂ, ∀ x, P x → P (c • x)) (vac : P W.vacuum)
    (step : ∀ i n x, P x → P (W.smul (g i) n x)) (x : V) : P x := by
  have hx : x ∈ Submodule.span ℂ (Set.range fun w => act W g w W.vacuum) :=
    (show _ = ⊤ from hg).symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ => P y) ?_ zero
    (fun u v _ _ => add u v) (fun c v _ => scale c v) hx
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact vac
  | cons a w ih => obtain ⟨i, n⟩ := a; exact step i n _ ih

/-- Generator-mode stability suffices to test ideals. -/
theorem Cyclic.isIdeal (hg : Cyclic W g) (I : Submodule ℂ V)
    (hI : ∀ i n x, x ∈ I → W.smul (g i) n x ∈ I) : W.IsIdeal I := by
  refine hg.induction (P := fun u => ∀ v n, v ∈ I → W.smul u n v ∈ I) ?_ ?_ ?_ ?_ ?_
  · intro v n _
    rw [PreVertexAlgebra.smul_zero_left]
    exact I.zero_mem
  · intro x y hx hy v n hv
    rw [PreVertexAlgebra.smul_add_left]
    exact I.add_mem (hx v n hv) (hy v n hv)
  · intro c x hx v n hv
    rw [PreVertexAlgebra.smul_smul_left]
    exact I.smul_mem c (hx v n hv)
  · intro v n hv
    rw [PreVertexAlgebra.smul_vacuum_left]
    split_ifs
    · exact hv
    · exact I.zero_mem
  · intro i m x hx v n hv
    rw [W.mode_iterate]
    exact QuotVOA.finsum_mem_submodule I _ fun j =>
      I.smul_mem _ (I.sub_mem (hI i _ _ (hx v _ hv)) (I.smul_mem _ (hx _ _ (hI i _ _ hv))))

/-- A state invisible to all words belongs to a proper ideal. -/
theorem probe_injective (hg : Cyclic W g) (hs : W.IsSimple) :
    Function.Injective (probe W g hs.vacuum_ne_zero) := by
  let p := probe W g hs.vacuum_ne_zero
  have hi : W.IsIdeal (LinearMap.ker p) := by
    apply hg.isIdeal
    intro i n x hx
    change p x = 0 at hx
    change p (act W g [(i, n)] x) = 0
    funext u
    exact (probe_act W g _ x u [(i, n)]).trans (congrFun hx _)
  apply LinearMap.ker_eq_bot.mp
  refine (hs.2 _ hi).resolve_right ?_
  intro htop
  have hz : W.vacuum ∈ LinearMap.ker p := htop.symm ▸ Submodule.mem_top
  have he : bra W hs.vacuum_ne_zero W.vacuum = 0 :=
    congrFun (LinearMap.mem_ker.mp hz) []
  exact one_ne_zero ((bra_vacuum W hs.vacuum_ne_zero).symm.trans he)

/-- The word matrix determines the image in the common function space. -/
theorem probe_range (hg : Cyclic W g) (hv : W.vacuum ≠ 0) :
    LinearMap.range (probe W g hv) =
      Submodule.span ℂ (Set.range fun v u => moment W g hv (u ++ v)) := by
  have he : (fun v u => moment W g hv (u ++ v)) =
      (probe W g hv) ∘ (fun v => act W g v W.vacuum) := by
    funext v u
    exact (probe_act W g hv W.vacuum u v).symm
  unfold Cyclic at hg
  rw [he, Set.range_comp, ← Submodule.map_span, hg, Submodule.map_top]

/-- A linear equivalence intertwining the generating fields intertwines every field.
This version works across different carriers. -/
theorem Cyclic.hom_of_modes (hg : Cyclic W g) (e : V ≃ₗ[ℂ] U)
    (hv : e W.vacuum = T.vacuum)
    (hm : ∀ i n x, e (W.smul (g i) n x) = T.smul (e (g i)) n (e x)) :
    IsVOAHom W T e.toLinearMap := by
  refine ⟨hv, ?_⟩
  refine hg.induction (P := fun u => ∀ n x, e (W.smul u n x) = T.smul (e u) n (e x))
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
    rw [hm, W.mode_iterate, T.mode_iterate, AddEquivClass.map_finsum]
    refine finsum_congr fun j => ?_
    rw [map_smul, map_sub, map_smul, hm, ha, ha, hm]

/-- Two vacuum-preserving homomorphisms agreeing on generators coincide. -/
theorem Cyclic.hom_ext (hg : Cyclic W g) {p q : V →ₗ[ℂ] U}
    (hp : IsVOAHom W T p) (hq : IsVOAHom W T q) (he : ∀ i, p (g i) = q (g i)) :
    p = q := by
  apply LinearMap.ext
  refine hg.induction (P := fun x => p x = q x) ?_ ?_ ?_ ?_ ?_
  · simp only [map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro c x hx
    rw [map_smul, map_smul, hx]
  · exact hp.map_vacuum.trans hq.map_vacuum.symm
  · intro i n x hx
    rw [hp.map_smul, hq.map_smul, he, hx]

/-- The reconstructed map identifies every pair of states with equal word probes. -/
theorem reconstruct_with_probes (hg : Cyclic W g) (hf : Cyclic T f) (hs : W.IsSimple)
    (ht : T.IsSimple)
    (he : ∀ w, moment W g hs.vacuum_ne_zero w = moment T f ht.vacuum_ne_zero w) :
    ∃ e : V ≃ₗ[ℂ] U, IsVOAHom W T e.toLinearMap ∧ (∀ i, e (g i) = f i) ∧
      ∀ x y, e x = y ↔ probe W g hs.vacuum_ne_zero x = probe T f ht.vacuum_ne_zero y := by
  let p := probe W g hs.vacuum_ne_zero
  let q := probe T f ht.vacuum_ne_zero
  have hr : LinearMap.range p = LinearMap.range q := by
    rw [probe_range hg, probe_range hf]
    simp only [he]
  have hi : Function.Injective q := probe_injective hf ht
  let e := (LinearEquiv.ofInjective p (probe_injective hg hs)).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective q hi).symm)
  have hp (x : V) : q (e x) = p x := by
    dsimp only [e, LinearEquiv.trans_apply]
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  have hv : e W.vacuum = T.vacuum := hi ((hp W.vacuum).trans (funext he))
  have hm (i : ι) (n : ℤ) (x : V) : e (W.smul (g i) n x) = T.smul (f i) n (e x) := by
    apply hi
    rw [hp]
    funext u
    exact (probe_act W g _ x u [(i, n)]).trans
      ((congrFun (hp x).symm _).trans (probe_act T f _ (e x) u [(i, n)]).symm)
  have hgen (i : ι) : e (g i) = f i := by
    simpa only [hv, PreVertexAlgebra.smul_vacuum_neg_one] using hm i (-1) W.vacuum
  have hhom := hg.hom_of_modes e hv (fun i n x => by rw [hgen, hm])
  refine ⟨e, hhom, hgen, fun x y => ?_⟩
  exact ⟨fun h => (hp x).symm.trans (congrArg q h), fun h => hi ((hp x).trans h)⟩

/-- Equality of all ordered scalar vacuum moments gives the unique vertex-algebra
isomorphism taking each marked generator to its counterpart. -/
theorem reconstruct (hg : Cyclic W g) (hf : Cyclic T f) (hs : W.IsSimple) (ht : T.IsSimple)
    (he : ∀ w, moment W g hs.vacuum_ne_zero w = moment T f ht.vacuum_ne_zero w) :
    ∃! e : V ≃ₗ[ℂ] U, IsVOAHom W T e.toLinearMap ∧ ∀ i, e (g i) = f i := by
  obtain ⟨e, hhom, hgen, _⟩ := reconstruct_with_probes hg hf hs ht he
  refine ⟨e, ⟨hhom, hgen⟩, ?_⟩
  rintro e' ⟨hh, hgen'⟩
  have eq := hg.hom_ext hh hhom (fun i => (hgen' i).trans (hgen i).symm)
  exact LinearEquiv.ext fun x => DFunLike.congr_fun eq x

/-- Marking the stress tensor upgrades reconstruction to a conformal isomorphism. -/
theorem reconstruct_conformal (hg : Cyclic W g) (hf : Cyclic T f)
    (hs : W.IsSimple) (ht : T.IsSimple)
    (he : ∀ w, moment W g hs.vacuum_ne_zero w = moment T f ht.vacuum_ne_zero w)
    (i : ι) (hω : g i = W.conformalVector) (hω' : f i = T.conformalVector) :
    ∃! e : V ≃ₗ[ℂ] U, IsVOAHom W T e.toLinearMap ∧ (∀ j, e (g j) = f j) ∧
      e W.conformalVector = T.conformalVector := by
  obtain ⟨e, ⟨hh, hgen⟩, hu⟩ := reconstruct hg hf hs ht he
  exact ⟨e, ⟨hh, hgen, by rw [← hω, ← hω', hgen]⟩, fun e' h => hu e' ⟨h.1, h.2.1⟩⟩

end
end VOA.VacuumMoments
