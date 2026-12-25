/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Modules.ModeDensity
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# The multiplicity spaces of irreducible weak modules

Let `A i` be irreducible weak modules of a vertex operator algebra with Schur's property, without
nonzero homomorphisms between different ones, and let `B` be any weak module.  Then the evaluation
of the homomorphisms

  `⨁ᵢ Aᵢ ⊗ Hom(Aᵢ, B) → B`,   `x ⊗ f ↦ f(x)`

is injective (`WeakModule.evalFamily_injective`).

For one module this is Jacobson's density theorem in the form of `Modules.ModeDensity`: on finitely
many vectors, a linear map of rank one agrees with a finite sum of modes, and the modes commute with
the evaluation. Different modules are separated by the isotypic components of `B` over the algebra
of its modes.

## Main declarations

* `WeakModule.homs`, `WeakModule.evalHoms`, **`WeakModule.evalHoms_injective`**.
* `WeakModule.imageSub`, `isSimple_imageSub`, `imageSub_le_isotypic`,
  **`iSupIndep_range_evalHoms`**.
* `WeakModule.evalFamily`, `mode_mem_range_evalFamily`, **`evalFamily_injective`**.
* `WeakModule.decomposition`, `decomposition_lof`, `decomposition_mode` — if the evaluation is also
  surjective.
-/

namespace VOA.WeakModule

open Module (End)
open scoped TensorProduct DirectSum

noncomputable section

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}

/-! ## §1  Homomorphisms and their evaluation -/

section Eval

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- **The space of the homomorphisms** between two weak modules. -/
def homs (A : WeakModule W M) (B : WeakModule W N) : Submodule ℂ (M →ₗ[ℂ] N) where
  carrier := {f | ∀ (u : 𝒱) (n : ℤ) (x : M), f (mode (A.YM u) n x) = mode (B.YM u) n (f x)}
  zero_mem' u n x := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  add_mem' {f g} hf hg u n x := by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hf u n x, hg u n x]
  smul_mem' c f hf u n x := by rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf u n x]

variable (A : WeakModule W M) (B : WeakModule W N)

/-- **The evaluation** `x ⊗ f ↦ f(x)` of the homomorphisms. -/
def evalHoms : M ⊗[ℂ] homs A B →ₗ[ℂ] N :=
  TensorProduct.lift (LinearMap.flip (homs A B).subtype)

theorem evalHoms_tmul (x : M) (f : homs A B) : evalHoms A B (x ⊗ₜ f) = f.1 x := rfl

/-- The evaluation intertwines the modes. -/
theorem evalHoms_mode (u : 𝒱) (n : ℤ) (z : M ⊗[ℂ] homs A B) :
    evalHoms A B ((mode (A.YM u) n).rTensor _ z) = mode (B.YM u) n (evalHoms A B z) := by
  induction z with
  | tmul x f => rw [LinearMap.rTensor_tmul, evalHoms_tmul, evalHoms_tmul, f.2]
  | add y z hy hz => simp only [map_add, hy, hz]

variable {A B}

/-- **The multiplicity space of an irreducible module**: if `A` is irreducible and has Schur's
property, the evaluation `A ⊗ Hom(A, B) → B` is injective. -/
theorem evalHoms_injective (hA : A.IsIrreducible) (hS : A.Schur) :
    Function.Injective (evalHoms A B) := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ (homs A B)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight (M := M) b).symm.surjective z
  rw [LinearEquiv.map_eq_zero_iff]
  have hsum : ∑ i ∈ c.support, (b i).1 (c i) = 0 := by
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum, map_sum] at hz
    exact hz
  refine Finsupp.ext fun i₀ => ?_
  rw [Finsupp.zero_apply]
  by_contra hne
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ M, φ (c i₀) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp hno)
  -- a rank-one operator agrees on the vectors `c i` with a sum of modes
  have h1 : ∀ y : M, ∑ i ∈ c.support, φ (c i) • (b i).1 y = 0 := fun y => by
    obtain ⟨m, a, k, h⟩ := exists_modes_eq hA hS (Submodule.span ℂ (c.support.image c : Set M))
      (φ.smulRight y)
    have h2 : ∀ i ∈ c.support, φ (c i) • y = ∑ j, mode (A.YM (a j)) (k j) (c i) := fun i hi =>
      h _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem c hi)))
    calc ∑ i ∈ c.support, φ (c i) • (b i).1 y
        = ∑ i ∈ c.support, ∑ j, mode (B.YM (a j)) (k j) ((b i).1 (c i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← map_smul, h2 i hi, map_sum]
          exact Finset.sum_congr rfl fun j _ => (b i).2 _ _ _
      _ = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← map_sum, hsum, map_zero]
  have h3 : ∑ i ∈ c.support, φ (c i) • b i = 0 := by
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    have h4 := h1 y
    rw [← LinearMap.zero_apply (σ₁₂ := RingHom.id ℂ) y] at h4
    simpa [Submodule.coe_sum, LinearMap.sum_apply] using h4
  exact hφ (linearIndependent_iff'.mp b.linearIndependent c.support (fun i => φ (c i)) h3 i₀
    (Finsupp.mem_support_iff.mpr hne))

end Eval

/-! ## §2  Modules without homomorphisms between them -/

section Independent

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : WeakModule W M} {B : WeakModule W N}

/-- An element of the algebra of the modes acts on the images of two homomorphisms by the same
vector of the source. -/
theorem modeAlg_stable₂ (f g : homs A B) (r : B.modeAlg) (x : M) :
    ∃ y, r.1 (f.1 x) = f.1 y ∧ r.1 (g.1 x) = g.1 y := by
  obtain ⟨r, hr⟩ := r
  induction hr using Algebra.adjoin_induction generalizing x with
  | mem r hr =>
    obtain ⟨p, rfl⟩ := hr
    exact ⟨_, (f.2 p.1 p.2 x).symm, (g.2 p.1 p.2 x).symm⟩
  | algebraMap c => exact ⟨c • x, (map_smul f.1 c x).symm, (map_smul g.1 c x).symm⟩
  | add r s _ _ hr hs =>
    obtain ⟨y, hy, hy'⟩ := hr x
    obtain ⟨z, hz, hz'⟩ := hs x
    exact ⟨y + z, by rw [map_add, ← hy, ← hz]; rfl, by rw [map_add, ← hy', ← hz']; rfl⟩
  | mul r s _ _ hr hs =>
    obtain ⟨y, hy, hy'⟩ := hs x
    obtain ⟨z, hz, hz'⟩ := hr y
    exact ⟨z, by rw [← hz, ← hy]; rfl, by rw [← hz', ← hy']; rfl⟩

/-- The image of a homomorphism, as a submodule over the algebra of the modes. -/
def imageSub (f : homs A B) : Submodule B.modeAlg N where
  carrier := Set.range f.1
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add f.1 x y⟩
  zero_mem' := ⟨0, map_zero f.1⟩
  smul_mem' r := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, _⟩ := modeAlg_stable₂ f f r x
    exact ⟨y, hy.symm⟩

theorem mem_imageSub {f : homs A B} {y : N} : y ∈ imageSub f ↔ ∃ x, f.1 x = y := Iff.rfl

/-- A nonzero homomorphism from an irreducible module is injective. -/
theorem injective_of_ne_zero (hA : A.IsIrreducible) {f : homs A B} (hf : f ≠ 0) :
    Function.Injective f.1 := by
  rw [← LinearMap.ker_eq_bot]
  let P : A.Submodule' :=
    { carrier := LinearMap.ker f.1
      act_mem := fun u n {x} hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [act_def, f.2, hx, map_zero] }
  refine (hA.2 P).resolve_right fun h => hf (Subtype.ext ?_)
  have h1 : LinearMap.ker f.1 = ⊤ := h
  exact LinearMap.ker_eq_top.mp h1

/-- The image of a nonzero homomorphism from an irreducible module is a simple module. -/
theorem isSimple_imageSub (hA : A.IsIrreducible) {f : homs A B} (hf : f ≠ 0) :
    IsSimpleModule B.modeAlg (imageSub f) := by
  have hinj := injective_of_ne_zero hA hf
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => ?_, fun P hP => ?_⟩
  · have := hA.1
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have h1 : f.1 x ∈ imageSub f := ⟨x, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    exact hx (hinj (h1.trans (map_zero f.1).symm))
  · let Q : A.Submodule' :=
      { carrier := (P.restrictScalars ℂ).comap f.1
        act_mem := fun u n {x} hx => by
          rw [Submodule.mem_comap] at hx ⊢
          rw [act_def, f.2]
          exact P.smul_mem ⟨_, mode_mem_modeAlg u n⟩ hx }
    rcases hA.2 Q with h | h
    · refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
      obtain ⟨x, rfl⟩ := hP.le hy
      have h1 : x ∈ Q.carrier := hy
      rw [h, Submodule.mem_bot] at h1
      rw [h1, map_zero]
    · refine absurd hP.2 (not_not.mpr ?_)
      rintro _ ⟨x, rfl⟩
      have h1 : x ∈ Q.carrier := h ▸ Submodule.mem_top
      exact h1

/-- An equivalence of the images of two homomorphisms from modules gives a homomorphism of the
modules. -/
def homOfImageEquiv {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {A' : WeakModule W M'}
    {f : homs A B}
    {g : homs A' B} (hg : Function.Injective g.1)
    (e : imageSub f ≃ₗ[B.modeAlg] imageSub g) : homs A A' where
  val :=
    { toFun := fun x => (LinearEquiv.ofInjective g.1 hg).symm
        ⟨(e ⟨f.1 x, x, rfl⟩ : N), (e ⟨f.1 x, x, rfl⟩).2⟩
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        refine Subtype.ext ?_
        have h : (⟨f.1 (x + y), x + y, rfl⟩ : imageSub f) = ⟨f.1 x, x, rfl⟩ + ⟨f.1 y, y, rfl⟩ :=
          Subtype.ext (map_add f.1 x y)
        change (e _ : N) = e _ + e _
        rw [h, map_add]
        rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        refine Subtype.ext ?_
        have h : (⟨f.1 (c • x), c • x, rfl⟩ : imageSub f) =
            algebraMap ℂ B.modeAlg c • ⟨f.1 x, x, rfl⟩ := Subtype.ext (map_smul f.1 c x)
        change (e _ : N) = c • (e _ : N)
        rw [h, map_smul]
        rfl }
  property u n x := by
    refine hg ?_
    have h1 : ∀ y : LinearMap.range g.1, g.1 ((LinearEquiv.ofInjective g.1 hg).symm y)
      = y := fun y =>
      congrArg Subtype.val ((LinearEquiv.ofInjective g.1 hg).apply_symm_apply y)
    refine (h1 _).trans ?_
    rw [g.2]
    refine Eq.trans ?_ (congrArg (fun y => (mode (B.YM u) n) y) (h1 _).symm)
    have h : (⟨f.1 (mode (A.YM u) n x), _, rfl⟩ : imageSub f) =
        (⟨_, mode_mem_modeAlg u n⟩ : B.modeAlg) • ⟨f.1 x, x, rfl⟩ := Subtype.ext (f.2 u n x)
    change (e _ : N) = _
    rw [h, map_smul]
    rfl

theorem homOfImageEquiv_apply {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {A' : WeakModule W M'}
    {f : homs A B} {g : homs A' B} (hg : Function.Injective g.1)
    (e : imageSub f ≃ₗ[B.modeAlg] imageSub g) (x : M) :
    g.1 ((homOfImageEquiv hg e).1 x) = e ⟨f.1 x, x, rfl⟩ :=
  congrArg Subtype.val ((LinearEquiv.ofInjective g.1 hg).apply_symm_apply _)

/-- The images of two injective homomorphisms from the same module are isomorphic. -/
def imageEquiv {f g : homs A B} (hf : Function.Injective f.1) (hg : Function.Injective g.1) :
    imageSub g ≃ₗ[B.modeAlg] imageSub f :=
  let inv : imageSub g → M := fun y => (LinearEquiv.ofInjective g.1 hg).symm ⟨y.1, y.2⟩
  have hinv : ∀ x (h : g.1 x ∈ imageSub g), inv ⟨g.1 x, h⟩ = x := fun x h => by
    refine (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext rfl)
  LinearEquiv.ofBijective
    { toFun := fun y => ⟨f.1 (inv y), inv y, rfl⟩
      map_add' := by
        rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
        refine Subtype.ext ?_
        have h : (⟨g.1 x, x, rfl⟩ : imageSub g) + ⟨g.1 y, y, rfl⟩ = ⟨g.1 (x + y), x + y, rfl⟩ :=
          Subtype.ext (map_add g.1 x y).symm
        rw [h]
        change f.1 (inv ⟨g.1 (x + y), x + y, rfl⟩) =
          f.1 (inv ⟨g.1 x, x, rfl⟩) + f.1 (inv ⟨g.1 y, y, rfl⟩)
        rw [hinv (x + y) ⟨x + y, rfl⟩, hinv x ⟨x, rfl⟩, hinv y ⟨y, rfl⟩, map_add]
      map_smul' := by
        rintro r ⟨_, x, rfl⟩
        refine Subtype.ext ?_
        obtain ⟨y, hy, hy'⟩ := modeAlg_stable₂ f g r x
        have h : r • (⟨g.1 x, x, rfl⟩ : imageSub g) = ⟨g.1 y, y, rfl⟩ := Subtype.ext hy'
        rw [h]
        change f.1 (inv ⟨g.1 y, y, rfl⟩) = r.1 (f.1 (inv ⟨g.1 x, x, rfl⟩))
        rw [hinv y ⟨y, rfl⟩, hinv x ⟨x, rfl⟩, hy] }
    ⟨by
      rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
      have h1 : f.1 (inv ⟨g.1 x, x, rfl⟩) = f.1 (inv ⟨g.1 y, y, rfl⟩) := congrArg Subtype.val h
      rw [hinv x ⟨x, rfl⟩, hinv y ⟨y, rfl⟩] at h1
      exact Subtype.ext (congrArg g.1 (hf h1)), by
      rintro ⟨_, x, rfl⟩
      exact ⟨⟨g.1 x, x, rfl⟩, Subtype.ext (congrArg f.1 (hinv x ⟨x, rfl⟩))⟩⟩

end Independent

/-! ## §3  Sums over pairwise different irreducible modules -/

section Family

variable {I : Type*} {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {N : Type*}
  [AddCommGroup N] [Module ℂ N] {A : ∀ i, WeakModule W (V i)} {B : WeakModule W N}
  (hA : ∀ i, (A i).IsIrreducible) (hne : ∀ i j, i ≠ j → homs (A i) (A j) = ⊥)

/-- The image of a homomorphism lies in the isotypic component of every other nonzero one from the
same irreducible module. -/
theorem imageSub_le_isotypic {M : Type*} [AddCommGroup M] [Module ℂ M] {A : WeakModule W M}
    (hA : A.IsIrreducible) {f : homs A B} (hf : f ≠ 0) (g : homs A B) :
    imageSub g ≤ isotypicComponent B.modeAlg N (imageSub f) := by
  by_cases hg : g = 0
  · rintro _ ⟨x, rfl⟩
    rw [hg]
    exact Submodule.zero_mem _
  have hfi := injective_of_ne_zero hA hf
  have hgi := injective_of_ne_zero hA hg
  exact le_sSup ⟨imageEquiv hfi hgi⟩

include hA hne in
/-- **The images of the multiplicity spaces of pairwise different irreducible modules are
independent.** -/
theorem iSupIndep_range_evalHoms : iSupIndep fun i => LinearMap.range (evalHoms (A i) B) := by
  classical
  -- the images lie in the isotypic components
  have hle : ∀ (i : I) (f : homs (A i) B), f ≠ 0 → LinearMap.range (evalHoms (A i) B) ≤
      (isotypicComponent B.modeAlg N (imageSub f)).restrictScalars ℂ := fun i f hf => by
    rintro _ ⟨z, rfl⟩
    induction z with
    | tmul x g => exact imageSub_le_isotypic (hA i) hf g ⟨x, rfl⟩
    | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  have hzero : ∀ i : I, (∀ f : homs (A i) B, f = 0) → LinearMap.range (evalHoms (A i) B) = ⊥ :=
    fun i h => by
      rw [LinearMap.range_eq_bot]
      refine TensorProduct.ext' fun x f => ?_
      rw [evalHoms_tmul, h f]
      rfl
  -- the components of different modules are different
  have hdiff : ∀ (i j : I) (f : homs (A i) B) (g : homs (A j) B), i ≠ j → f ≠ 0 → g ≠ 0 →
      isotypicComponent B.modeAlg N (imageSub g) ≠ isotypicComponent B.modeAlg N (imageSub f) :=
    fun i j f g hij hf hg h => by
      have := isSimple_imageSub (hA i) hf
      have := isSimple_imageSub (hA j) hg
      have h1 : imageSub g ≤ isotypicComponent B.modeAlg N (imageSub f) :=
        h ▸ imageSub_le_isotypic (hA j) hg g
      obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
        (IsIsotypicOfType.isotypicComponent B.modeAlg N (imageSub f)) _ h1
      have hfi := injective_of_ne_zero (hA i) hf
      have h2 : homOfImageEquiv hfi e = 0 := by
        have h3 := (homOfImageEquiv hfi e).2
        exact Subtype.ext ((Submodule.eq_bot_iff _).mp (hne j i (Ne.symm hij)) _ h3)
      refine hg (Subtype.ext (LinearMap.ext fun x => ?_))
      have h4 := homOfImageEquiv_apply hfi e x
      rw [h2] at h4
      have h5 : e ⟨g.1 x, x, rfl⟩ = 0 := Subtype.ext (h4.symm.trans (map_zero f.1))
      exact congrArg Subtype.val (e.map_eq_zero_iff.mp h5)
  intro i
  by_cases hi : ∀ f : homs (A i) B, f = 0
  · change Disjoint (LinearMap.range (evalHoms (A i) B)) _
    rw [hzero i hi]
    exact disjoint_bot_left
  push Not at hi
  obtain ⟨f, hf⟩ := hi
  have hfs := isSimple_imageSub (hA i) hf
  set c := isotypicComponent B.modeAlg N (imageSub f) with hc
  have hd : Disjoint c (sSup (isotypicComponents B.modeAlg N \ {c})) :=
    sSupIndep_isotypicComponents B.modeAlg N ⟨imageSub f, hfs, hc⟩
  have hs : ⨆ j, ⨆ (_ : j ≠ i), LinearMap.range (evalHoms (A j) B) ≤
      (sSup (isotypicComponents B.modeAlg N \ {c})).restrictScalars ℂ := by
    refine iSup₂_le fun j hj => ?_
    by_cases hj0 : ∀ g : homs (A j) B, g = 0
    · rw [hzero j hj0]
      exact bot_le
    push Not at hj0
    obtain ⟨g, hg⟩ := hj0
    have hmem : isotypicComponent B.modeAlg N (imageSub g) ∈
        isotypicComponents B.modeAlg N \ {c} :=
      ⟨⟨imageSub g, isSimple_imageSub (hA j) hg, rfl⟩, hdiff i j f g (Ne.symm hj) hf hg⟩
    exact (hle j g hg).trans fun x hx => le_sSup hmem hx
  refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
  exact (Submodule.disjoint_def.mp hd) x (hle i f hf hx) (hs hx')

variable (A B) in
/-- **The evaluation of the homomorphisms** from a family of modules. -/
def evalFamily [DecidableEq I] : (⨁ i, V i ⊗[ℂ] homs (A i) B) →ₗ[ℂ] N :=
  DirectSum.toModule ℂ I N fun i => evalHoms (A i) B

theorem evalFamily_lof [DecidableEq I] (i : I) (z : V i ⊗[ℂ] homs (A i) B) :
    evalFamily A B (DirectSum.lof ℂ I (fun i => V i ⊗[ℂ] homs (A i) B) i z) =
      evalHoms (A i) B z := by
  rw [evalFamily, DirectSum.toModule_lof]

/-- The image of the evaluation is stable under the modes. -/
theorem mode_mem_range_evalFamily [DecidableEq I] (u : 𝒱) (n : ℤ) {y : N}
    (hy : y ∈ LinearMap.range (evalFamily A B)) :
    mode (B.YM u) n y ∈ LinearMap.range (evalFamily A B) := by
  obtain ⟨z, rfl⟩ := hy
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add y z hy hz => rw [map_add, map_add]; exact Submodule.add_mem _ hy hz
  | of i z =>
    refine ⟨DirectSum.lof ℂ I _ i ((mode ((A i).YM u) n).rTensor _ z), ?_⟩
    rw [evalFamily_lof, evalHoms_mode]
    exact congrArg (fun y => (mode (B.YM u) n) y) (evalFamily_lof i z).symm

include hA hne in
/-- **The sum of the multiplicity spaces.**  For irreducible modules `A i` with Schur's property and
without homomorphisms between different ones, the evaluation `⨁ᵢ Aᵢ ⊗ Hom(Aᵢ, B) → B` is
injective. -/
theorem evalFamily_injective [DecidableEq I] (hS : ∀ i, (A i).Schur) :
    Function.Injective (evalFamily A B) := by
  have hind := (iSupIndep_range_evalHoms (B := B) hA hne).dfinsupp_lsum_injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  let G : ∀ i, V i ⊗[ℂ] homs (A i) B →ₗ[ℂ] LinearMap.range (evalHoms (A i) B) :=
    fun i => (evalHoms (A i) B).rangeRestrict
  have h0 : (DFinsupp.lsum ℕ fun i => (LinearMap.range (evalHoms (A i) B)).subtype) ∘ₗ
      DFinsupp.mapRange.linearMap G = evalFamily A B := by
    refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, evalFamily_lof]
    have h2 : DFinsupp.mapRange.linearMap G
        (DirectSum.lof ℂ I (fun i => V i ⊗[ℂ] homs (A i) B) i x) = DFinsupp.single i (G i x) :=
      DFinsupp.mapRange_single (hf := fun i => map_zero (G i))
    rw [h2, DFinsupp.lsum_single]
    rfl
  have h1 : DFinsupp.mapRange.linearMap G z = 0 := by
    refine hind ?_
    rw [map_zero]
    exact (LinearMap.congr_fun h0 z).trans hz
  refine DFinsupp.ext fun i => ?_
  have h2 := DFunLike.congr_fun h1 i
  rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply] at h2
  exact evalHoms_injective (hA i) (hS i) ((congrArg Subtype.val h2).trans (map_zero _).symm)

section Decomposition

variable [DecidableEq I] {H : I → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (φ : ∀ i, H i ≃ₗ[ℂ] homs (A i) B) (hb : Function.Bijective (evalFamily A B))

/-- **The decomposition of a module** into the modules of a family, with multiplicity spaces `H i`
that are identified with the spaces of homomorphisms. -/
def decomposition : (⨁ i, V i ⊗[ℂ] H i) ≃ₗ[ℂ] N :=
  (DFinsupp.mapRange.linearEquiv fun i => TensorProduct.congr
    (LinearEquiv.refl ℂ (V i)) (φ i)).trans
    (LinearEquiv.ofBijective _ hb)

theorem decomposition_lof (i : I) (v : V i) (u : H i) :
    decomposition φ hb (DirectSum.lof ℂ I (fun i => V i ⊗[ℂ] H i) i (v ⊗ₜ u)) = (φ i u).1 v := by
  have h1 : DFinsupp.mapRange.linearEquiv (fun i => TensorProduct.congr (LinearEquiv.refl ℂ (V i))
      (φ i)) (DirectSum.lof ℂ I (fun i => V i ⊗[ℂ] H i) i (v ⊗ₜ u)) =
        DirectSum.lof ℂ I (fun i => V i ⊗[ℂ] homs (A i) B) i (v ⊗ₜ φ i u) :=
    DFinsupp.mapRange_single (hf := fun i => map_zero (TensorProduct.congr
      (LinearEquiv.refl ℂ (V i)) (φ i)))
  rw [decomposition, LinearEquiv.trans_apply, h1, LinearEquiv.ofBijective_apply, evalFamily_lof,
    evalHoms_tmul]

/-- The decomposition intertwines the modes, which act on the modules of the family. -/
theorem decomposition_mode (i : I) (a : 𝒱) (m : ℤ) (v : V i) (u : H i) :
    decomposition φ hb (DirectSum.lof ℂ I (fun i => V i ⊗[ℂ] H i) i (mode ((A i).YM a) m v ⊗ₜ u)) =
      mode (B.YM a) m (decomposition φ hb (DirectSum.lof ℂ I (fun i => V i ⊗[ℂ] H i) i
        (v ⊗ₜ u))) := by
  rw [decomposition_lof, decomposition_lof, (φ i u).2]

end Decomposition

end Family

end

end VOA.WeakModule
