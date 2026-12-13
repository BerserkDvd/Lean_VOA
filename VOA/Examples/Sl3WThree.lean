/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DiagonalSpinThree
import VOA.Examples.SimpleCurrentProjection
import VOA.Examples.Sl3TraceContraction
import VOA.Examples.Sl3WeightFour

/-!
# The Zamolodchikov W₃ products of the diagonal sl₃ coset

The trace cubic is normalized up to sign. Only the projection tests
at weights one, two and four enter the OPE argument.
-/

namespace VOA.Sl3CubicCoset
open AffineGeneral AffineGeneral.VacuumCurrents SpinThree
open scoped TensorProduct
noncomputable section

/-- Sixth-order pole before rescaling the cubic. -/
def sixthPole (k : ℂ) : ℂ :=
  1600 * k * (k+3) * (2*k+3) * (k+4) * (k+7) * (2*k+11)

theorem central_formula (k : ℂ) :
    cubicCentral sl3Data (traceCubic (Fin 3)) k 1 = sixthPole k := by
  rw [cubicCentral, AffineSl3.trace_contraction, show sl3Data.h = 3 from rfl, sixthPole]
  ring

/-- The square specifies the normalization independently of a square-root branch. -/
def scaleSquare (k : ℂ) : ℂ :=
  (2400 * (2*k+3) * (2*k+11) * (k+3)^2 * (k+4)^2)⁻¹

theorem scale_exists (k : ℂ) : ∃ r : ℂ, r ^ 2 = scaleSquare k :=
  IsAlgClosed.exists_pow_nat_eq _ (by decide)

/-- These four exclusions correspond to c = 0 or 22 + 5c = 0
away from the two critical levels. -/
def singularCharges : Set ℂ := {0, -7, -3/2, -11/2}

theorem singularCharges_finite : singularCharges.Finite := by
  unfold singularCharges
  exact Set.finite_singleton _ |>.insert _ |>.insert _ |>.insert _

variable (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)

theorem regular_factors (he : k ∉ singularCharges) :
    k ≠ 0 ∧ k+7 ≠ 0 ∧ 2*k+3 ≠ 0 ∧ 2*k+11 ≠ 0 := by
  simp only [singularCharges, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he
  refine ⟨he.1, fun h => he.2.1 ?_, fun h => he.2.2.1 ?_, fun h => he.2.2.2 ?_⟩
  · linear_combination h
  · linear_combination h/2
  · linear_combination h/2

include hk hd in
theorem regular_charge (he : k ∉ singularCharges) :
    charge k ≠ 0 ∧ 22 + 5*charge k ≠ 0 := by
  obtain ⟨h0, h7, h3, h11⟩ := regular_factors k he
  have hc : charge k = 2*k*(k+7)/((k+3)*(k+4)) := by unfold charge; field_simp; ring
  have hl : 22 + 5*charge k = 8*(2*k+3)*(2*k+11)/((k+3)*(k+4)) := by
    unfold charge
    field_simp
    ring
  rw [hl, hc]
  constructor <;> exact div_ne_zero (by repeat' first | apply mul_ne_zero | assumption | norm_num)
    (mul_ne_zero hk hd)

include hk hd in
theorem scale_central (he : k ∉ singularCharges) {r : ℂ} (hr : r ^ 2 = scaleSquare k) :
    r ^ 2 * sixthPole k = charge k / 3 := by
  obtain ⟨_, _, h3, h11⟩ := regular_factors k he
  rw [hr, scaleSquare, sixthPole, charge]
  field_simp
  ring

private theorem fifth_scale {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U : SuperVertexAlgebra M) (x : M) {a b r : ℂ}
    (hx : mode (U.Y x) 5 x = a • U.vacuum) (hr : r ^ 2 * a = b) :
    mode (U.Y (r • x)) 5 (r • x) = b • U.vacuum := by
  rw [map_smul U.Y, mode_smul, LinearMap.smul_apply, map_smul, hx, smul_smul,
    smul_smul, ← sq, hr]

/-- Central product with the original trace normalization. -/
def HasSixth {M : Type*} [AddCommGroup M] [Module ℂ M] (U : SuperVertexAlgebra M)
    (x : M) (s : ℂ) : Prop := mode (U.Y x) 5 x = s • U.vacuum

section General


variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (A : VacuumCurrents AffineSl3.form k V.vacuum) (B : VacuumCurrents AffineSl3.form 1 W.vacuum)
  (ra : Realized V.toPreVertexAlgebra.toSuper A) (ha : WeightOne V A)
  (rb : Realized W.toPreVertexAlgebra.toSuper B) (hb : WeightOne W B)

local notation "U" => ambient V W
local notation "H" => ambient_translation V W
local notation "J" => A.tensor B
local notation "Ω" => cosetOmega sl3Data V W A B
local notation "C" => tensorCubic sl3Data (traceCubic (Fin 3)) A B

private theorem scale_tensor (x : M ⊗[ℂ] N) {a b r : ℂ}
    (hx : mode ((U).Y x) 5 x = a • (U).vacuum) (hr : r ^ 2 * a = b) :
    mode ((U).Y (r • x)) 5 (r • x) = b • (U).vacuum :=
  fifth_scale U x (a := a) (b := b) (r := r) hx hr

include ra ha rb hb in
theorem trace_central (hp : PrimaryThree U Ω C) :
    HasSixth U C (sixthPole k) := by
  unfold HasSixth
  have h : sl3Data.h ≠ 0 := by change (3 : ℂ) ≠ 0; norm_num
  have hu : C ∈ (U).grading 3 := diagonal_grade sl3Data V W A B ra rb
    (tensorCubic_mem sl3Data (traceCubic (Fin 3)) h A B) (d := 3) hp.1
  have hx := tensor_central sl3Data (traceCubic (Fin 3)) V W A B ra rb
    ha hb h hu
  exact hx.trans (congrArg (fun z : ℂ => z • (U).vacuum) (central_formula k))

include ra ha rb hb hk hd in
theorem products_of_bounds (he : k ∉ singularCharges)
    (hv : V.vacuum ≠ 0) (hw : W.vacuum ≠ 0)
    (p : SpinThreePair U (J).invariants Ω C (charge k))
    (h1 : Module.finrank ℂ (piece U J (↑(1 : ℕ))) = 0)
    (h2 : Module.finrank ℂ (piece U J (↑(2 : ℕ))) ≤ 1)
    (h4 : Module.finrank ℂ (piece U J (↑(4 : ℕ))) ≤ 3)
    {r : ℂ} (hr : r ^ 2 = scaleSquare k) :
    Pair H Ω (r • C) (charge k) ∧ Products H Ω (r • C) (charge k) := by
  have hω := diagonal_pair sl3Data V W A B ra rb
    p.stress_mem p.cubic_mem p.virasoro p.primary
  have h5 : mode ((U).Y (r • C)) 5 (r • C) = (charge k / 3) • (U).vacuum :=
    scale_tensor V W C (a := sixthPole k) (b := charge k / 3) (r := r)
      (trace_central k V W A B ra ha rb hb p.primary)
      (scale_central k hk hd he (r := r) hr)
  obtain ⟨hc, hl⟩ := regular_charge k hk hd he
  have hn : (U).vacuum ≠ 0 := by
    intro e
    change V.vacuum ⊗ₜ[ℂ] W.vacuum = 0 at e
    have h := congrArg (DiagonalProjection.project (VacuumMoments.bra V hv)) e
    rw [DiagonalProjection.project_tmul, VacuumMoments.bra_vacuum, one_smul, map_zero] at h
    exact hw h
  rw [Nat.cast_one] at h1
  rw [Nat.cast_ofNat] at h2 h4
  exact ⟨hω.scale r, diagonal_products sl3Data V W A B ra rb
    p.stress_mem (Submodule.smul_mem _ _ p.cubic_mem) (hω.scale r) hc hl hn h5 h1 h2 h4⟩

end General


section Universal

local notation "V" => affineVOA sl3Data k hk
local notation "A" => universal sl3Data k
local notation "U" => ambient V levelOneVOA
local notation "H" => ambient_translation V levelOneVOA
local notation "Ω" => cosetOmega sl3Data V levelOneVOA A levelOneAction
local notation "C" => tensorCubic sl3Data (traceCubic (Fin 3)) A levelOneAction

include hd in
/-- The sixth pole holds at every noncritical pair of levels. -/
theorem universal_sixth :
    HasSixth U C (sixthPole k) :=
  trace_central k V levelOneVOA A levelOneAction
    (universal_realized sl3Data k hk) (universal_weightOne sl3Data k hk)
    (simple_realized sl3Data 1 level_one) (simple_weightOne sl3Data 1 level_one)
    (universal_pair_noncritical k hk hd).primary

include hd in
/-- In the universal coset the only projection bound needed is in grade four. -/
theorem universal_products (he : k ∉ singularCharges) (h4 : k ∉ exceptional 4)
    {r : ℂ} (hr : r ^ 2 = scaleSquare k) :
    Pair H Ω (r • C) (charge k) ∧ Products H Ω (r • C) (charge k) := by
  have h1 : Module.finrank ℂ (grade k hk 1) = 0 := low_character k hk hd 1 (by decide)
  have h2 : Module.finrank ℂ (grade k hk 2) ≤ 1 := (low_character k hk hd 2 (by decide)).le
  have h : Module.finrank ℂ (grade k hk 4) ≤ 3 :=
    (character_upper_bound k hk 4 h4).trans singlet_four_upper
  exact products_of_bounds k hk hd V levelOneVOA A levelOneAction
    (universal_realized sl3Data k hk) (universal_weightOne sl3Data k hk)
    (simple_realized sl3Data 1 level_one) (simple_weightOne sl3Data 1 level_one)
    he (vacuumA_ne_zero sl3Data k) level_one_model.nonzero
    (universal_pair_noncritical k hk hd) h1 h2 h hr

end Universal

section Simple

local notation "V" => simpleVOA sl3Data k hk
local notation "A" => simple sl3Data k hk
local notation "U" => ambient V levelOneVOA
local notation "H" => ambient_translation V levelOneVOA
local notation "Ω" => cosetOmega sl3Data V levelOneVOA A levelOneAction
local notation "C" => tensorCubic sl3Data (traceCubic (Fin 3)) A levelOneAction

/-- No resonance exclusions are needed for an upper bound in the simple factors. -/
theorem simple_bound (n : ℕ) :
    Module.finrank ℂ (piece U ((A).tensor levelOneAction) n) ≤ Nat.card (Partitions n) :=
  (simple_horizontal_bound sl3Data k hk levelOneVOA levelOneAction n).trans_eq (singlet_count n)

include hd in
/-- The simple first factor needs no free-generation hypothesis. -/
theorem simple_products (he : k ∉ singularCharges)
    {r : ℂ} (hr : r ^ 2 = scaleSquare k) :
    Pair H Ω (r • C) (charge k) ∧ Products H Ω (r • C) (charge k) := by
  obtain ⟨h0, _, h3, _⟩ := regular_factors k he
  have h := simple_horizontal_bound sl3Data k hk levelOneVOA levelOneAction
  have h1 := (h 1).trans (small_singlet_upper 1 (by decide))
  have h2 := (h 2).trans (small_singlet_upper 2 (by decide))
  have h4 := (h 4).trans singlet_four_upper
  exact products_of_bounds k hk hd V levelOneVOA A levelOneAction
    (simple_realized sl3Data k hk) (simple_weightOne sl3Data k hk)
    (simple_realized sl3Data 1 level_one) (simple_weightOne sl3Data 1 level_one)
    he (simpleVOA_isSimple sl3Data k hk).vacuum_ne_zero level_one_model.nonzero
    (simple_pair k hk hd h0 h3) (Nat.eq_zero_of_le_zero h1) h2 h4 hr

end Simple
end
end VOA.Sl3CubicCoset
