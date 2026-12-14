/-
Copyright (c) 2026 Leonardo Rastelli, Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.SimpleTrace

/-!
# The Casimir on finite-dimensional stable subspaces

The dual-basis calculation adapts VOA.AffineGeneral.Casimir by Leonardo Rastelli.
The restriction argument adapts the finite-dimensional matrix trace calculation.
-/

namespace VOA.AffineGeneral.SimpleTrace
open Module
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : LieData κ ι) {M : Type*} [AddCommGroup M] [Module ℂ M]
  (R : 𝔤 →ₗ⁅ℂ⁆ End ℂ M)

/-- The two terms obtained by differentiating the dual tensor cancel. -/
private theorem dual_cancel (a : 𝔤) :
    (∑ i, R ⁅a, D.dual i⁆ * R (D.basis i)) +
    (∑ i, R (D.dual i) * R ⁅a, D.basis i⁆) = 0 := by
  have e (i : ι) : ⁅a, D.basis i⁆ = ∑ j, κ ⁅a, D.basis i⁆ (D.dual j) • D.basis j := by
    conv_lhs => rw [← D.basis.sum_repr ⁅a, D.basis i⁆]
    exact Finset.sum_congr rfl fun j _ => by rw [coord_eq_pair D.basis D.dual D.pair]
  have f (i : ι) : ⁅a, D.dual i⁆ = ∑ j, κ ⁅a, D.dual i⁆ (D.basis j) • D.dual j :=
    dual_expand D.invariant D.basis D.dual D.pair _
  simp only [fun i => congrArg R (f i), fun i => congrArg R (e i), map_sum, map_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [D.invariant.symm ⁅a, D.dual j⁆ (D.basis i), ← lie_skew a (D.basis i), map_neg,
    LinearMap.neg_apply, D.invariant.invariant, neg_smul, add_neg_cancel]

theorem commute (a : 𝔤) (x : M) : casimir D R (R a x) = R a (casimir D R x) := by
  suffices h : casimir D R * R a = R a * casimir D R from LinearMap.congr_fun h x
  rw [casimir, Finset.sum_mul, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h := dual_cancel D R a
  rw [← Finset.sum_add_distrib] at h
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [R.map_lie, R.map_lie, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
  abel

/-- Stability of a subspace under all operators of a representation. -/
def Stable (G : Submodule ℂ M) : Prop := ∀ a x, x ∈ G → R a x ∈ G

variable {R} {G : Submodule ℂ M} (s : Stable R G)

private def onSpace (s : Stable R G) : 𝔤 →ₗ⁅ℂ⁆ End ℂ G where
  toFun a := (R a).restrict (fun {_} hx => s a _ hx)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_add R a b) x.val)
  map_smul' r a := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_smul R r a) x.val)
  map_lie' {a b} := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (R.map_lie a b) x.val)

private theorem onSpace_apply (x : G) : (casimir D (onSpace s) x).val = casimir D R x.val := by
  rw [casimir_apply, casimir_apply, Submodule.coe_sum]
  rfl

variable [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ G] {x : M}
include s

/-- Every eigenvalue divided by the adjoint eigenvalue is a nonnegative rational.
The zero eigenspace consists of invariants. -/
theorem eigen (hx : x ∈ G) (hn : x ≠ 0) {c : ℂ} (hc : casimir D R x = c • x) :
    (∃ p q : ℕ, q ≠ 0 ∧ 2 * D.h * p = (q : ℂ) * c) ∧ (c = 0 → ∀ a, R a x = 0) := by
  let P := G ⊓ LinearMap.ker (casimir D R - c • LinearMap.id)
  have mem (y : M) : y ∈ P ↔ y ∈ G ∧ casimir D R y = c • y := by
    simp [P, sub_eq_zero]
  have hp : Stable R P := by
    intro a y hy
    obtain ⟨hy, e⟩ := (mem _).mp hy
    exact (mem _).mpr ⟨s a _ hy, by rw [commute, e, map_smul]⟩
  let u : P := ⟨x, (mem _).mpr ⟨hx, hc⟩⟩
  have : Nontrivial P := ⟨u, 0, fun e => hn (congrArg Subtype.val e)⟩
  have ec : casimir D (onSpace hp) = c • LinearMap.id := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rw [onSpace_apply]
    exact ((mem y.val).mp y.property).2
  obtain ⟨p, q, hq, he, hz⟩ := trace_ratio D (onSpace hp)
  rw [ec, map_smul, LinearMap.trace_id, smul_eq_mul] at he
  refine ⟨⟨p * finrank ℂ 𝔤, q * finrank ℂ P, mul_ne_zero hq finrank_pos.ne', ?_⟩,
    fun e a => ?_⟩
  · push_cast
    linear_combination -he
  have := LieAlgebra.IsSimple.nontrivial ℂ 𝔤
  have hdim : (finrank ℂ 𝔤 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [e, zero_mul, mul_zero, eq_comm] at he
  have h0 : p = 0 := Nat.cast_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hdim)).resolve_left
      (mul_ne_zero two_ne_zero (h_ne D)))
  exact congrArg Subtype.val (LinearMap.congr_fun (hz h0 a) u)

/-- On any finite-dimensional stable space the generalized zero space of order two
is precisely the invariant subspace. -/
theorem square_iff (hx : x ∈ G) : casimir D R (casimir D R x) = 0 ↔ ∀ a, R a x = 0 := by
  have kill (y : M) (hy : y ∈ G) (e : casimir D R y = 0) : ∀ a, R a y = 0 := by
    by_cases hz : y = 0
    · simp [hz]
    exact (eigen D s hy hz (c := 0) (by rw [e, zero_smul])).2 rfl
  constructor
  · intro he
    have ht : casimir D R x ∈ G := by
      rw [casimir_apply]
      exact Submodule.sum_mem _ fun i _ => s _ _ (s _ _ hx)
    have hf := kill _ ht he
    apply kill _ hx
    rw [casimir_apply]
    exact Finset.sum_eq_zero fun i _ =>
      kill _ (s _ _ hx) (by rw [commute, hf]) (D.dual i)
  · intro hf
    rw [casimir_apply D R x]
    simp only [hf, map_zero, Finset.sum_const_zero]

end
end VOA.AffineGeneral.SimpleTrace
