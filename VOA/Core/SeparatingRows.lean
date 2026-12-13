/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Finite reconstruction by separating linear forms

From a possibly infinite family of tests, select a square nonsingular
matrix on a prescribed basis. Every nonsingular choice gives the same
coordinates by Cramer's rule.
-/

namespace VOA.SeparatingRows
open Module Matrix
noncomputable section

variable {K V ι α : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]

def table (v : ι → V) (f : α → Dual K V) (r : ι → α) : Matrix ι ι K :=
  Matrix.of fun i j => f (r i) (v j)

theorem select (b : Basis ι K V) (f : α → Dual K V)
    (h : ∀ x, (∀ a, f a x = 0) → x = 0) :
    ∃ r : ι → α, (table b f r).det ≠ 0 := by
  classical
  let := Module.Finite.of_basis b
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact h x fun a => (Submodule.mem_dualCoannihilator x).mp hx (f a)
      (Submodule.subset_span (Set.mem_range_self a))
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span K (Set.range f)), hbot, Submodule.dualAnnihilator_bot]
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent K (Set.range f)
  let d := Basis.mk hi (by rw [Subtype.range_coe, he, htop])
  let e := b.dualBasis.indexEquiv d
  choose r hr using fun i : ι => hs (e i).property
  refine ⟨r, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  let p : Dual K V →ₗ[K] (ι → K) := LinearMap.pi fun j => Dual.eval K V (b j)
  have hp : Function.Injective p := fun _ _ hx => b.ext (fun j => congrFun hx j)
  have eq : (table b f r).row = p ∘ (Subtype.val ∘ e) := by
    funext i j
    change f (r i) (b j) = (e i).val (b j)
    rw [hr]
  rw [eq]
  exact (hi.comp e e.injective).map' p (LinearMap.ker_eq_bot.mpr hp)

def ratio (A : Matrix ι ι K) (u : ι → K) (j : ι) : K :=
  (A.updateCol j u).det / A.det

theorem solve (A : Matrix ι ι K) (ha : A.det ≠ 0) (c u : ι → K) (he : A *ᵥ c = u) :
    ratio A u = c := by
  have hx : A.cramer u = A.det • c := by
    rw [← he, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  funext i
  rw [ratio, ← cramer_apply, hx, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ha]

theorem reconstruct (b : Basis ι K V) (f : α → Dual K V) (r : ι → α)
    (ha : (table b f r).det ≠ 0) (u : α → K) {x : V} (hx : ∀ a, f a x = u a) :
    ∑ j, ratio (table b f r) (u ∘ r) j • b j = x := by
  have he : (table b f r) *ᵥ (fun j => b.repr x j) = u ∘ r := by
    funext i
    rw [Function.comp_apply, ← hx]
    conv_rhs => rw [← b.sum_repr x, map_sum]
    simp only [mulVec, dotProduct, table, of_apply, map_smul, smul_eq_mul, mul_comm]
  rw [solve _ ha _ _ he]
  exact b.sum_repr x

/-- Adjoin a normalization test to the rows of a linear map. -/
def augment (p : V →ₗ[K] (α → K)) (g : Dual K V) : Option α → Dual K V
  | none => g
  | some a => (LinearMap.proj a).comp p

def target (t : K) : Option α → K
  | none => t
  | some _ => 0

/-- The expansion for a prescribed selection of rows. -/
def expansion (v : ι → V) (p : V →ₗ[K] (α → K)) (g : Dual K V)
    (t : K) (r : ι → Option α) : V :=
  ∑ j, ratio (table v (augment p g) r) (target t ∘ r) j • v j

/-- One test nonzero on the kernel line suffices. The determinant
condition can be checked without knowing the vector being recovered. -/
theorem recover_line (b : Basis ι K V) (p : V →ₗ[K] (α → K)) (g : Dual K V)
    (t : K) (ht : t ≠ 0) (x : V) (hp : LinearMap.ker p = K ∙ x) (hg : g x = t) :
    (∃ r, (table b (augment p g) r).det ≠ 0) ∧
    ∀ r, (table b (augment p g) r).det ≠ 0 → expansion b p g t r = x := by
  constructor
  · apply select
    intro y hy
    have he : y ∈ LinearMap.ker p := LinearMap.mem_ker.mpr (funext fun a => hy (some a))
    rw [hp] at he
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp he
    have h : g (c • x) = 0 := hy none
    rw [map_smul, hg, smul_eq_mul] at h
    rw [(mul_eq_zero.mp h).resolve_right ht, zero_smul]
  intro r hr
  apply reconstruct b _ _ hr
  rintro (_ | a)
  · exact hg
  have hx : x ∈ LinearMap.ker p := hp.ge (Submodule.mem_span_singleton_self _)
  exact congrFun (LinearMap.mem_ker.mp hx) a

/-- Read a functional through representatives of a common class.
The representatives need only exist and agree on the measurement. -/
theorem through_class {P R : Type*} [AddCommGroup P] [Module K P]
    [AddCommGroup R] [Module K R] (p : V →ₗ[K] R) (u : P →ₗ[K] R)
    (S : Submodule K P) (f : Dual K P)
    (hr : ∀ x, ∃ y ∈ S, p x = u y)
    (he : ∀ y ∈ S, ∀ z ∈ S, u y = u z → f y = f z) :
    ∃! g : Dual K V, ∀ x y, y ∈ S → p x = u y → g x = f y := by
  choose a ha hu using hr
  have hv (x y) (hy : y ∈ S) (h : p x = u y) : f (a x) = f y :=
    he _ (ha x) _ hy ((hu x).symm.trans h)
  let g : Dual K V :=
    { toFun := fun x => f (a x)
      map_add' := fun x y => by
        rw [← map_add]
        exact hv _ _ (S.add_mem (ha x) (ha y)) (by rw [map_add, map_add, hu, hu])
      map_smul' := fun c x => by
        change f (a (c • x)) = c • f (a x)
        rw [← map_smul]
        exact hv _ _ (S.smul_mem c (ha x)) (by rw [map_smul, map_smul, hu]) }
  exact ⟨g,hv,fun g' h => LinearMap.ext fun x => h x _ (ha x) (hu x)⟩

/-- A nonsingular selection exists and every nonsingular selection
recovers the specified vector. -/
def Recovers (v : ι → V) (p : V →ₗ[K] (α → K)) (g : Dual K V) (t : K) (x : V) : Prop :=
  (∃ r, (table v (augment p g) r).det ≠ 0) ∧
    ∀ r, (table v (augment p g) r).det ≠ 0 → expansion v p g t r = x

theorem recovers_of_basis (v : ι → V) (p : V →ₗ[K] (α → K)) (g : Dual K V)
    (t : K) (ht : t ≠ 0) (x : V) (hp : LinearMap.ker p = K ∙ x) (hg : g x = t)
    (hb : ∃ b : Basis ι K V, ∀ j, b j = v j) : Recovers v p g t x := by
  obtain ⟨b,he⟩ := hb
  rw [← funext he]
  exact recover_line b p g t ht x hp hg

end
end VOA.SeparatingRows
