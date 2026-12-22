/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeReduction

/-!
# Complementary vacuum algebras for general Lie data

The two auxiliary choices have the same level and different carriers.
Each comparison uses the action on the given matter space directly.
The hypotheses on its energy are recorded in Notes/AffineGauging.md.
-/

namespace VOA.AffineGeneral.Gauging
open Sl2SemiInfinite ComplexFermion VacuumCurrents
open Module (End)
open scoped TensorProduct
noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N R : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup R] [Module ℂ R] {k l : ℂ}
open Sl2CosetConcrete
open VOA.RelativeCochain VOA.RelativeCochain.Spectral
open RelativeEnergy (GhostPower)
variable {n : ℕ} {U : Space M} {W : Space N}
    (D : LieData κ (Fin n)) (X : Action U κ k)


/-- Bijections onto the full quotient and degree zero, vanishing in other degrees,
and uniqueness of the invariant representative. A boundary witness need not be unique. -/
def Computes {V : SuperVertexAlgebra M} {F : Family (Fin n) V} {e : Module.Basis (Fin n) ℂ 𝔤}
    {A : Gauge e F}
    {S : Type*} [AddCommGroup S] [Module ℂ S] (I : Gauge.Insertion A S) : Prop :=
  Function.Bijective I.mapH ∧
  Function.Bijective (fun x =>
    (inclusion A.rel I.i I.degree I.closed).HMap 0 (classOf x)) ∧
  (∀ j : ℤ, j ≠ 0 → Subsingleton (A.rel.Cohomology j)) ∧
  (∀ x, A.rel.d x = 0 → ∃! v, ∃ y, A.rel.d y = x - I.i v)

def ordinary (V : VertexOperatorAlgebra M) : Space M :=
  ⟨V.toPreVertexAlgebra.toSuper, voaTranslation V, voaParityCompatible V,
    .of_natSupported (voaNatSupported V)⟩

def ordinaryAction (V : VertexOperatorAlgebra M) (C : VacuumCurrents κ k V.vacuum)
    (hr : Realized V.toPreVertexAlgebra.toSuper C) (hw : WeightOne V C) :
    Action (ordinary V) κ k :=
  ⟨C,hr,fun _ => DSMor.mem_parity_zero_toSuper _ _,hw⟩

def ordinaryAuxiliary (V : VertexOperatorAlgebra M) (C : VacuumCurrents κ k V.vacuum)
    (hr : Realized V.toPreVertexAlgebra.toSuper C) (hw : WeightOne V C)
    (hv : V.vacuum ≠ 0) (hs : V.conformalVector = sugawara D C) :
    Auxiliary D (ordinaryAction V C hr hw) where
  ground := RelativeEnergy.auxiliary V hv
  vac := rfl
  energy := by
    change mode (V.Y (sugawara D C)) 1 = _
    rw [← hs]
    exact RelativeEnergy.auxiliary_energy V hv

variable [FiniteDimensional ℂ 𝔤]

def universalAction (k : ℂ) (hk : k + D.h ≠ 0) :
    Action (ordinary (affineVOA D k hk)) κ k :=
  ordinaryAction _ (universal D k) (universal_realized D k hk) (universal_weightOne D k hk)

def universalAux (k : ℂ) (hk : k + D.h ≠ 0) : Auxiliary D (universalAction D k hk) :=
  ordinaryAuxiliary D (affineVOA D k hk) (universal D k)
    (universal_realized D k hk) (universal_weightOne D k hk)
    (vacuumA_ne_zero D k) (universal_sugawara D k)

def simpleAction (k : ℂ) (hk : k + D.h ≠ 0) :
    Action (ordinary (simpleVOA D k hk)) κ k :=
  ordinaryAction _ (simple D k hk) (simple_realized D k hk) (simple_weightOne D k hk)

/-- A different complex, with the simple auxiliary at the indicated level. -/
def simpleAux (k : ℂ) (hk : k + D.h ≠ 0) : Auxiliary D (simpleAction D k hk) :=
  ordinaryAuxiliary D (simpleVOA D k hk) (simple D k hk)
    (simple_realized D k hk) (simple_weightOne D k hk)
    (simpleVOA_isSimple D k hk).vacuum_ne_zero (simple_sugawara D k hk)

def complementary (k : ℂ) : ℂ := -k - 2 * D.h

omit [FiniteDimensional ℂ 𝔤] in
theorem levels (k : ℂ) : k + complementary D k = -(2 * D.h) := by
  unfold complementary
  ring

omit [FiniteDimensional ℂ 𝔤] in
theorem shifted (hk : k + D.h ≠ 0) : complementary D k + D.h ≠ 0 := by
  rw [show complementary D k + D.h = -(k+D.h) by unfold complementary; ring]
  exact neg_ne_zero.mpr hk

variable (P : GhostPower n) (hk : k + D.h ≠ 0)
local notation "l₀" => complementary D k
local notation "hs₀" => shifted D hk

/-- Insert the auxiliary universal vacuum and the ghost vacuum, in that order. -/
def universalMap := insertion D X (universalAction D l₀ hs₀) P (levels D k)
    (universalAux D l₀ hs₀)

/-- Insert the auxiliary simple vacuum and the ghost vacuum, in that order. -/
def simpleMap := insertion D X (simpleAction D l₀ hs₀) P (levels D k)
    (simpleAux D l₀ hs₀)

/-- Compute the relative quotient for a universal complementary module. -/
theorem universal_comparison (reg : Regular (X.energy D))
    (ker : ∀ x, X.energy D x = 0 ↔ x ∈ X.C.invariants) :
    Computes (universalMap D X P hk) :=
  comparison D X (universalAction D l₀ hs₀) P (levels D k) (universalAux D l₀ hs₀) hk reg ker

/-- Compute the relative quotient for a simple complementary module. -/
theorem simple_comparison (reg : Regular (X.energy D))
    (ker : ∀ x, X.energy D x = 0 ↔ x ∈ X.C.invariants) :
    Computes (simpleMap D X P hk) :=
  comparison D X (simpleAction D l₀ hs₀) P (levels D k) (simpleAux D l₀ hs₀) hk reg ker

end
end VOA.AffineGeneral.Gauging
