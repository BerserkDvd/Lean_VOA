/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.GradedVARestriction
import VOA.Core.ModeCommutant
import VOA.Core.SimpleImage

/-!
# Conformal structure on a commutant

For a Virasoro vector in the bicommutant, the difference from the ambient
stress tensor induces a VOA structure whenever it belongs to the commutant.
Membership of the Virasoro vector in the product span is a sufficient test.

See Goddard, Kent and Olive, *Virasoro algebras and coset space models* (1985).
-/

namespace VOA.ModeCommutant

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {S : Set V} {d : V} {c : ℂ}

/-- Homogeneous tests give a graded restriction even before choosing a stress tensor. -/
def restriction (hS : ∀ a ∈ S, IsHomog W a) : GradedVARestriction W where
  carrier := commutant W S
  vacuum_mem := vacuum_mem W S
  smul_mem := fun _ hx n _ hy => smul_mem hx n hy
  graded := fun n _ hx => graded hS n hx

/-- The vector `d` plays the role of the subalgebra stress tensor in a coset.
It may be any Virasoro vector with the stated commutation properties. -/
structure Denominator (W : VertexOperatorAlgebra V) (S : Set V) (d : V) (c : ℂ) : Prop where
  commutes : d ∈ commutant W (commutant W S : Set V)
  virasoro : IsVirasoroVector W d c
  difference_mem : W.conformalVector - d ∈ commutant W S

namespace Denominator

/-- It suffices to check the singular products on a generating set. -/
theorem of_generators (generated : d ∈ iterProdSpan W S) (virasoro : IsVirasoroVector W d c)
    (agreement : ∀ a ∈ S, ∀ n : ℤ, 0 ≤ n → W.smul d n a = W.smul W.conformalVector n a) :
    Denominator W S d c := by
  refine ⟨mem_bicommutant_of_mem_iterProdSpan generated, virasoro, ?_⟩
  intro a ha
  apply regular_iff_commute.mpr
  have e : ∀ n : ℤ, 0 ≤ n → W.smul (W.conformalVector - d) n a = 0 := by
    intro n hn
    simp only [PreVertexAlgebra.smul_def, map_sub, mode_sub, LinearMap.sub_apply]
    exact sub_eq_zero.mpr (agreement a ha n hn).symm
  exact fun m n => (regular_iff_commute.mp e n m).symm

variable (h : Denominator W S d c)
include h

theorem difference_action {x : V} (hx : x ∈ commutant W S) (n : ℤ) (hn : 0 ≤ n) :
    W.smul (W.conformalVector - d) n x = W.smul W.conformalVector n x := by
  have hd := swap h.commutes hx
  have hz : W.smul d n x = 0 := hd d (Set.mem_singleton d) n hn
  simp only [PreVertexAlgebra.smul_def, map_sub, mode_sub, LinearMap.sub_apply]
  exact sub_eq_self.mpr hz

/-- The GKO stress tensor satisfies Virasoro already on the ambient space. -/
theorem difference_virasoro :
    IsVirasoroVector W (W.conformalVector - d) (W.centralCharge - c) := by
  let L := W.L
  let D := fun n : ℤ => mode (W.Y d) (n + 1)
  have hc : ∀ m n : ℤ, D m * (L n - D n) = (L n - D n) * D m := by
    intro m n
    have hd := h.commutes _ h.difference_mem
    have e := (regular_iff_commute.mp hd (n + 1) (m + 1)).symm
    simpa only [L, D, VertexOperatorAlgebra.L_def, map_sub, mode_sub] using e.eq
  intro m n
  simp only [map_sub, mode_sub]
  have hb : ⁅L m - D m, L n - D n⁆ = ⁅L m, L n⁆ - ⁅D m, D n⁆ := by
    have hzero (i j : ℤ) : ⁅D i, L j - D j⁆ = 0 := by
      rw [Ring.lie_def, hc i j, sub_self]
    have hrev : ⁅L m - D m, D n⁆ = 0 := by
      rw [← lie_skew, hzero, neg_zero]
    have he := hzero m n
    rw [lie_sub, sub_eq_zero] at he
    rw [lie_sub, hrev, sub_zero, sub_lie, he]
  have hD := h.virasoro m n
  have hL := W.virasoro m n
  dsimp only [L, D, VertexOperatorAlgebra.L_def] at hb
  rw [hb, hL, hD]
  split_ifs
  · simp only [smul_sub, mul_sub, sub_smul]
    abel
  · simp only [add_zero, smul_sub]

/-- The difference acts by the ambient grading operator on the commutant,
even for a test set consisting of inhomogeneous states. -/
theorem graded (n : ℤ) {x : V} (hx : x ∈ commutant W S) : piHom W n x ∈ commutant W S := by
  refine piHom_mem_of_L0_stable (W := W) ?_ n hx
  intro y hy
  change W.smul W.conformalVector 1 y ∈ commutant W S
  rw [← h.difference_action hy 1 zero_le_one]
  exact smul_mem h.difference_mem 1 hy

/-- The underlying graded restriction without a homogeneity assumption on the tests. -/
def restriction : GradedVARestriction W :=
  ⟨commutant W S, vacuum_mem W S, fun _ hx n _ hy => smul_mem hx n hy, fun n _ hx => h.graded n hx⟩

/-- The conformal coset with the inherited grading and state-field map. -/
noncomputable def coset : VertexOperatorAlgebra (commutant W S) :=
  h.restriction.toVOA (W.conformalVector - d) (W.centralCharge - c)
    h.difference_mem h.difference_virasoro
    (fun _ hx => h.difference_action hx 0 le_rfl)
    (fun _ hx => h.difference_action hx 1 zero_le_one)

@[simp] theorem centralCharge : h.coset.centralCharge = W.centralCharge - c := rfl

@[simp] theorem conformalVector : (h.coset.conformalVector : V) = W.conformalVector - d := rfl

@[simp] theorem vacuum : (h.coset.vacuum : V) = W.vacuum := rfl

@[simp] theorem coe_smul (x : commutant W S) (n : ℤ) (y : commutant W S) :
    (h.coset.smul x n y : V) = W.smul x n y := rfl

/-- The inclusion preserves the vacuum and all products. -/
theorem isVOAHom_subtype : IsVOAHom h.coset W (commutant W S).subtype :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem grading_eq (n : ℤ) : h.coset.grading n = (W.grading n).comap (commutant W S).subtype := rfl

end Denominator
end VOA.ModeCommutant
