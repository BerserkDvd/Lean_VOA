/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.SimpleCurrentProjection
import VOA.Core.CurrentMoments

/-!
# Comparing cyclic submodules of two affine vacuum representations

Generate the graph of the comparison on negative current words.
The commutator makes it stable under all modes. If the second module
is separated by vacuum matrix elements, this graph is single-valued.
-/

namespace VOA.AffineGeneral.VacuumCurrents
open DiagonalProjection VacuumMoments
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤}
  {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {k : ℂ} {v : V} {u : U} (A : VacuumCurrents κ k v) (B : VacuumCurrents κ k u)

/-- Simultaneous evaluation of linear combinations of creation words. -/
inductive Paired : V → U → Prop where
  | vacuum : Paired v u
  | zero : Paired 0 0
  | add {x y z w} : Paired x y → Paired z w → Paired (x+z) (y+w)
  | smul {x y} (c : ℂ) : Paired x y → Paired (c • x) (c • y)
  | create {x y} (n : ℤ) (hn : n < 0) (a : 𝔤) :
      Paired x y → Paired (A.op n a x) (B.op n a y)

variable {A B}

theorem Paired.act {x : V} {y : U} (h : A.Paired B x y) (m : ℤ) (a : 𝔤) :
    A.Paired B (A.op m a x) (B.op m a y) := by
  induction h generalizing m a with
  | vacuum =>
    by_cases hm : m < 0
    · exact .create m hm a .vacuum
    rw [A.vacuum m (by omega), B.vacuum m (by omega)]
    exact .zero
  | zero =>
    rw [map_zero, map_zero]
    exact .zero
  | add _ _ hx hy =>
    rw [map_add, map_add]
    exact .add (hx m a) (hy m a)
  | smul c _ hx =>
    rw [map_smul, map_smul]
    exact .smul c (hx m a)
  | create n hn b h ih =>
    rw [A.comm, B.comm]
    exact .add (.add (.create n hn b (ih m a)) (ih (m+n) ⁅a,b⁆)) (.smul _ h)

theorem Paired.sum {α : Type*} (s : Finset α) (x : α → V) (y : α → U)
    (h : ∀ i ∈ s, A.Paired B (x i) (y i)) :
    A.Paired B (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable (A B)

def graph : Submodule ℂ (V × U) where
  carrier := {p | A.Paired B p.1 p.2}
  zero_mem' := .zero
  add_mem' hx hy := .add hx hy
  smul_mem' c _ h := .smul c h

/-- The cyclic module, expressed as the domain of the comparison. -/
def cyclic : Submodule ℂ V :=
  (A.graph A).map (LinearMap.fst ℂ V V)

variable {A B}
theorem Paired.left {x : V} {y : U} (h : A.Paired B x y) : x ∈ A.cyclic := by
  suffices A.Paired A x x from ⟨(x,x), this, rfl⟩
  induction h with
  | vacuum => exact .vacuum
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | smul c _ h => exact .smul c h
  | create n hn a _ h => exact .create n hn a h

theorem paired_of_cyclic (B : VacuumCurrents κ k u) {x : V} (hx : x ∈ A.cyclic) :
    ∃ y, A.Paired B x y := by
  obtain ⟨⟨v,w⟩, h, rfl⟩ := hx
  change A.Paired A v w at h
  change ∃ y, A.Paired B v y
  induction h with
  | vacuum => exact ⟨_, .vacuum⟩
  | zero => exact ⟨_, .zero⟩
  | add _ _ hx hy => exact ⟨_, .add hx.choose_spec hy.choose_spec⟩
  | smul c _ h => exact ⟨_, .smul c h.choose_spec⟩
  | create n hn a _ h => exact ⟨_, .create n hn a h.choose_spec⟩

/-- A comparison only prescribes the map on the cyclic submodule.
A linear extension permits using the ordinary tensor and composition APIs. -/
def Compares (A : VacuumCurrents κ k v) (B : VacuumCurrents κ k u) (P : V →ₗ[ℂ] U) : Prop :=
  ∀ ⦃x y⦄, A.Paired B x y → P x = y

theorem Compares.vacuum {P : V →ₗ[ℂ] U} (h : Compares A B P) : P v = u :=
  h .vacuum

theorem Compares.intertwines {P : V →ₗ[ℂ] U} (h : Compares A B P)
    {x : V} (hx : x ∈ A.cyclic) (m : ℤ) (a : 𝔤) :
    P (A.op m a x) = B.op m a (P x) := by
  obtain ⟨y, hy⟩ := paired_of_cyclic B hx
  rw [h hy, h (hy.act m a)]

variable (A B)

/-- Separation on the target turns the simultaneous word relation into a map. -/
theorem exists_comparison (π : V →ₗ[ℂ] V) (ε : U →ₗ[ℂ] ℂ)
    (hv : v ≠ 0) (hπ : π v = v) (hε : ε u = 1)
    (hA : ∀ m, m < 0 → ∀ a x, π (A.op m a x) = 0)
    (hB : ∀ m, m < 0 → ∀ a y, ε (B.op m a y) = 0)
    (hs : Separates (fun p : 𝔤 × ℕ => B.op p.2 p.1) ε) :
    ∃ P, Compares A B P := by
  have coeff {x y} (h : A.Paired B x y) : π x = ε y • v := by
    induction h with
    | vacuum => rw [hπ, hε, one_smul]
    | zero => rw [map_zero, map_zero, zero_smul]
    | add _ _ hx hy => rw [map_add, hx, hy, map_add, add_smul]
    | smul c _ h => rw [map_smul, h, map_smul, smul_eq_mul, smul_smul]
    | create n hn a _ _ => rw [hA n hn, hB n hn, zero_smul]
  let K := (A.graph B).comap (LinearMap.inr ℂ V U)
  have bot : K = ⊥ := by
    apply hs
    · rintro ⟨a,n⟩ y (hy : A.Paired B 0 y)
      have hh := hy.act n a
      rw [map_zero] at hh
      exact hh
    · intro y hy
      have e := coeff (show A.Paired B 0 y from hy)
      rw [map_zero, eq_comm, smul_eq_zero] at e
      exact e.resolve_right hv
  let L := (LinearMap.fst ℂ V U).comp (A.graph B).subtype
  let R := (LinearMap.snd ℂ V U).comp (A.graph B).subtype
  have inj : LinearMap.ker L = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨⟨x,y⟩,h⟩ (hx : x = 0)
    subst x
    have hy : y ∈ K := h
    rw [bot, Submodule.mem_bot] at hy
    subst y
    rw [Submodule.mem_bot]
    rfl
  obtain ⟨inv, hi⟩ := L.exists_leftInverse_of_injective inj
  refine ⟨R.comp inv, ?_⟩
  intro x y h
  exact congrArg R (LinearMap.congr_fun hi (⟨(x,y),h⟩ : A.graph B))

variable {A B}

theorem Compares.cyclic_surjective {P : V →ₗ[ℂ] U} (h : Compares A B P)
    (W : VertexOperatorAlgebra U) (g : 𝔤 → U) (hg : Cyclic W g)
    (h0 : W.vacuum = u) (hm : ∀ n a, mode (W.Y (g a)) n = B.op n a) :
    A.cyclic.map P = ⊤ := by
  apply eq_top_iff.mpr
  rw [← hg]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  suffices ∃ x, A.Paired B x (act W g w W.vacuum) by
    obtain ⟨x,hx⟩ := this
    exact ⟨x,hx.left,h hx⟩
  induction w with
  | nil => rw [act_nil, h0]; exact ⟨_, .vacuum⟩
  | cons z w ih =>
    obtain ⟨a,n⟩ := z
    obtain ⟨x,hx⟩ := ih
    change ∃ x, A.Paired B x (mode (W.Y (g a)) n (act W g w W.vacuum))
    rw [hm]
    exact ⟨_, hx.act n a⟩

section Simple

variable [FiniteDimensional ℂ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : LieData κ ι) (hk : k + D.h ≠ 0)
local notation "W" => simpleVOA D k hk
local notation "Y" => simple D k hk

/-- A nonzero vacuum and a projection killing creation modes suffice
to map the cyclic submodule onto the simple affine vacuum module. -/
theorem to_simple (A : VacuumCurrents κ k v) (π : V →ₗ[ℂ] V)
    (hv : v ≠ 0) (hπ : π v = v) (hA : ∀ m, m < 0 → ∀ a x, π (A.op m a x) = 0) :
    ∃ P, Compares A Y P ∧ A.cyclic.map P = ⊤ := by
  have hs := simpleVOA_isSimple D k hk
  have neg (m : ℤ) (hm : m < 0) (a : 𝔤) (y) :
      bra W hs.vacuum_ne_zero ((Y).op m a y) = 0 := by
    have h : simpleCurrentState D k hk a ∈ (W).grading 1 := by
      rw [simple_grading_one_eq_range]
      exact LinearMap.mem_range_self _ _
    exact bra_creation hs.vacuum_ne_zero (by decide : (0:ℤ) < 1) h hm y
  obtain ⟨P,hP⟩ := exists_comparison A Y π _ hv hπ (bra_vacuum W hs.vacuum_ne_zero)
    hA neg (simple_separates D k hk)
  exact ⟨P,hP,hP.cyclic_surjective W _ (universal_cyclic D k hk).quotient rfl
    (fun _ _ => rfl)⟩

end Simple

end
end VOA.AffineGeneral.VacuumCurrents
