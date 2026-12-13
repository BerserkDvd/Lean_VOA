/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceMultiplicity

/-!
# Root independence of the normalized first null

The even Virasoro probe takes the same nonzero value on every root
string. It therefore fixes the relative scalar of the representatives
in the first null line.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection VacuumMoments QuotVOA
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "N" => (Fintype.card I : ℂ)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)

namespace TraceFactor
variable {k : TraceLevel n} {κ q : ℕ}

private theorem scalar_one {a c : ℂ} (ha : a ≠ 0) (he : c • a = a) : c = 1 :=
  mul_right_cancel₀ ha (he.trans (one_mul a).symm)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (C : TraceFactor n k V)

/-- The vacuum classes cannot be distinct nontrivial multiples of one another. -/
theorem root_scalar (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    (hf : C.Free) {i j a b : I} (hij : i ≠ j) (hab : a ≠ b)
    {c : ℂ} (he : c • C.classMap (C.Z.vacuum ⊗ₜ[ℂ] rootState i j q) =
      C.classMap (C.Z.vacuum ⊗ₜ[ℂ] rootState a b q)) : c = 1 := by
  have hc := ((simple_singlet_count (n := n) (q * (q + 1))).trans
    (hf.count (q * (q + 1))).symm).le.trans (C.piece_ge (q * (q + 1)))
  have hz := simple_zero_L D 1 (levelOne_shift I)
  have hw := simple_covariant D 1 (levelOne_shift I)
  have hprobe := probe_class C.Z W C.A B (C.energy_control hg hp) hg simple_cartan_model
    (integral_of_generated B (simple_generated 1 (levelOne_shift I))) hc
    (evenProbe W simple_cartan_model.nonzero q) (probe_zero W B simple_cartan_model hz q)
    (ground_string_grade W B simple_cartan_model i j q)
    (ground_string_grade W B simple_cartan_model a b q) (c := c) he
  rw [probe_string W B simple_cartan_model hw hz hij,
    probe_string W B simple_cartan_model hw hz hab] at hprobe
  exact scalar_one (by exact_mod_cast Nat.factorial_ne_zero q) hprobe

end

private theorem normalized_line {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t : ℕ}
    (S : Submodule ℂ M) (R : Fin (t + 2) → Fin (t + 2) → M → Prop)
    (h : ∀ i j, i ≠ j → ∃! x, R i j x ∧ x ≠ 0 ∧ x ∈ S)
    (hr : Module.finrank ℂ S = 1)
    (hs : ∀ i j, i ≠ j → ∀ x c, R 0 1 x → R i j (c • x) → c = (1 : ℂ)) :
    ∃! x, (∀ i j, i ≠ j → R i j x) ∧ x ≠ 0 ∧ S = ℂ ∙ x := by
  obtain ⟨x,⟨hx,hne,hx'⟩,hu⟩ := h 0 1 zero_ne_one
  have hn : (⟨x,hx'⟩ : S) ≠ 0 := fun e => hne (congrArg Subtype.val e)
  have hm (z : M) (hz : z ∈ S) : ∃ c : ℂ, c • x = z := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hn).mp hr ⟨z,hz⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  refine ⟨x,⟨?_,hne,le_antisymm (fun z hz => Submodule.mem_span_singleton.mpr (hm z hz))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx'))⟩, ?_⟩
  · intro i j hij
    obtain ⟨z,⟨hz,_,hz'⟩,_⟩ := h i j hij
    obtain ⟨c,rfl⟩ := hm z hz'
    rwa [hs i j hij x c hx hz, one_smul] at hz
  rintro z ⟨hz,hz',he⟩
  exact hu z ⟨hz 0 1 zero_ne_one,hz',he.ge (Submodule.mem_span_singleton_self _)⟩

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (C : TraceFactor n k V)

/-- One vector represents every root class and spans the full null space. -/
def CommonNull (q : ℕ) : Prop :=
  ∃! x : C.algebra.grading (↑(q * (q + 1) : ℕ)),
    (∀ i j : I, i ≠ j → C.Represents x.val (rootState i j q)) ∧
      x ≠ 0 ∧ nullSpace C.algebra (↑(q * (q + 1) : ℕ)) = ℂ ∙ x

theorem common_of_line (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    (hf : C.Free) (h : ∀ i j : I, i ≠ j → C.RootNull i j q)
    (hr : Module.finrank ℂ (nullSpace C.algebra (↑(q * (q + 1) : ℕ))) = 1) :
    C.CommonNull q := by
  let d := q * (q + 1)
  have hs (i j : I) (hne : i ≠ j) (x : C.algebra.grading d) (c : ℂ)
      (hx : C.Represents x.val (rootState 0 1 q))
      (he : C.Represents (c • x.val) (rootState i j q)) : c = 1 := by
    exact C.root_scalar hg hp hf zero_ne_one hne (q := q) (c := c)
      ((congrArg (fun y => c • y) (Eq.symm hx)).trans
        (((map_smul C.classMap c x.val.val).symm).trans he))
  exact normalized_line (t := n) (M := ↥(C.algebra.grading d)) (nullSpace C.algebra d)
    (fun i j x => C.Represents x.val (rootState i j q)) h hr hs

end

theorem common_null (hk : k.val = κ) : (universalFactor k).CommonNull (κ + 1) :=
  common_of_line _ (universal_generated k.val) (natural_shift hk) (universal_basis k)
    (fun _ _ h => first_null hk h) (first_multiplicity hk).1

theorem integral_common_null (r κ : ℕ) (hk : 0 < κ) :
    (universalFactor (positiveLevel r κ (by simpa using hk))).CommonNull (κ + 1) :=
  common_null (κ := κ) rfl

end TraceFactor

end
end VOA.AffineGeneral.MatrixCurrent
