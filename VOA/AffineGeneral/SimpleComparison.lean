/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.AffineGeneral.SimpleSpectrum
import VOA.Examples.GaugeVacuum
import VOA.Examples.GaugeProducts

/-!
# Relative BRST comparison for a simple Lie algebra

The map sends a current-invariant state to the class of its tensor product
with the auxiliary and ghost vacua. Both the universal and simple auxiliary
are available at the complementary level. The ghost system is constructed
from the dimension of the algebra.

Start with comparison or comparison_simple. Both supply one map with the
cohomology and product conclusions of ComputesWithProducts. Notes/SimpleBRST.md
records the precise operators, the exclusions on the level and the references.
-/

namespace VOA.AffineGeneral.Gauging
open Sl2SemiInfinite ComplexFermion
open RelativeEnergy (GhostPower)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
  {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {U : Space M} {k : ℂ}
  (D : LieData κ (Fin n)) (X : Action U κ k)

/-- The cohomology calculation and the operations preserved by the same insertion.
Translation is expressed as the mode of index -2 applied to the vacuum. -/
structure ComputesWithProducts {N : Type*} [AddCommGroup N] [Module ℂ N]
    {V : SuperVertexAlgebra N} {F : Family (Fin n) V} {D : LieData κ (Fin n)}
    {A : Gauge D.basis F} (I : Gauge.Insertion A X.C.invariants) : Prop where
  computes : Computes I
  map_mode : ∀ x y m, I.mapH (X.product m x y) = A.stable.prod m (I.mapH x) (I.mapH y)
  map_vacuum : I.mapH X.vacuum = Gauge.Insertion.vacuumClass («A» := A)
  map_translation : ∀ x, I.mapH (X.product (-2) x X.vacuum) =
    A.stable.prod (-2) (I.mapH x) (Gauge.Insertion.vacuumClass («A» := A))

namespace Simple

variable [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]

include D in
theorem dim_pos : 0 < n := by
  have := LieAlgebra.IsSimple.nontrivial ℂ 𝔤
  simpa [Module.finrank_eq_card_basis D.basis] using (Module.finrank_pos (R := ℂ) (M := 𝔤))

/-- One ghost pair for each basis vector. -/
def pairs (D : LieData κ (Fin n)) : GhostPower n :=
  (Nat.succ_pred_eq_of_pos (dim_pos D)) ▸ GhostPower.power _

variable (h : Nonresonant D.h k)

include h in
/-- General comparison for any complementary auxiliary satisfying the vacuum conditions. -/
theorem comparison_auxiliary {N : Type*} [AddCommGroup N] [Module ℂ N]
    {W : Space N} {l : ℂ} (Z : Action W κ l) (P : GhostPower n)
    (hl : k + l = -(2 * D.h)) (H : Auxiliary D Z) :
    ComputesWithProducts X (insertion D X Z P hl H) where
  computes := Gauging.comparison D X Z P hl H h.ne
    ⟨zero D X h, negative D X h⟩ (kernel D X h)
  map_mode := Gauging.map_mode D X Z P hl H
  map_vacuum := Gauging.map_vacuum D X Z P hl H
  map_translation := Gauging.map_translation D X Z P hl H

/-- With the universal affine auxiliary at level -k-2h. -/
theorem comparison : ComputesWithProducts X (universalMap D X (pairs D) h.ne) :=
  comparison_auxiliary D X h (universalAction D _ (shifted D h.ne)) (pairs D)
    (levels D k) (universalAux D _ (shifted D h.ne))

/-- With the simple affine auxiliary at level -k-2h. -/
theorem comparison_simple : ComputesWithProducts X (simpleMap D X (pairs D) h.ne) :=
  comparison_auxiliary D X h (simpleAction D _ (shifted D h.ne)) (pairs D)
    (levels D k) (simpleAux D _ (shifted D h.ne))

end Simple
end
end VOA.AffineGeneral.Gauging
