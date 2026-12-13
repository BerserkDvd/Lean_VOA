/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TypeASinglets

/-!
# Ordered trace words form a graded basis of the level-one singlets

Combine the Cartan count and the leading-symbol independence theorem.
The order of the letters can be chosen separately for each multiset.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents OscillatorTowers
noncomputable section

variable {n : ℕ}
/-- Multisets of creation letters in a fixed grade. -/
abbrev TraceParts (n d : ℕ) := Parts (fun i : Fin (n + 1) => i.val + 1) d

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (W : VertexOperatorAlgebra V) (B : VacuumCurrents (form (Fin (n + 2))) 1 W.vacuum)

theorem singlet_piece (d : ℕ) :
    horizontal W B d = singlets B ⊓ (W).toPreVertexAlgebra.toSuper.grading d := by
  rw [horizontal, inf_comm]
  rfl

theorem basis_of_model (C : CartanModel W B) (he : DiagonalRecursion B) {d : ℕ}
    (w : TraceParts n d → List (Fin (n + 1) × ℕ))
    (hw : ∀ p, (w p : Multiset (Fin (n + 1) × ℕ)) = p.val) :
    ∃ b : Module.Basis (TraceParts n d) ℂ (horizontal W B d), ∀ p,
      (b p).val = CreationWord.state W.toPreVertexAlgebra.toSuper
        (fun i => freeCurrent B (spin i)) (w p) := by
  let u := fun i : Fin (n + 1) => freeCurrent B (spin i)
  let f := fun p => CreationWord.state W.toPreVertexAlgebra.toSuper u (w p)
  have hg (i : Fin (n + 1)) : u i ∈ W.toPreVertexAlgebra.toSuper.grading (spin i) :=
    Submodule.smul_mem _ _ (companion_grade W B
      (raises_of_current W B C.real C.one) (spin i) 1)
  have hf (p : TraceParts n d) : f p ∈ horizontal W B d := by
    rw [singlet_piece]
    refine ⟨free_horizontal W B C.real _, ?_⟩
    have e := p.property
    rw [← hw p, Multiset.map_coe, Multiset.sum_coe] at e
    have hem : CreationWord.weight (fun i : Fin (n + 1) => (spin i : ℂ)) (w p) = d := by
      simp only [CreationWord.weight, ← e, Nat.cast_list_sum, List.map_map, Function.comp_def,
        OscillatorTowers.weight, spin, Nat.cast_add, Nat.cast_one]
    have m := CreationWord.state_mem_grading W.toPreVertexAlgebra.toSuper u _ hg (w p)
    rw [hem] at m
    exact m
  let g : TraceParts n d → horizontal W B d := fun p => ⟨_, hf p⟩
  have hi : LinearIndependent ℂ g := by
    apply LinearIndependent.of_comp (horizontal W B d).subtype
    exact independent_of_diagonal W B C.nonzero C.real he w
      (fun p q e => Subtype.ext ((hw p).symm.trans (e.trans (hw q))))
  let := Fintype.ofFinite (TraceParts n d)
  have hcard : Fintype.card (TraceParts n d) = Module.finrank ℂ (horizontal W B d) := by
    rw [singlet_piece, C.singlet_count]
    exact Nat.card_eq_fintype_card.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' g hi hcard, fun p => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

end

local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)

theorem simple_cartan_model : CartanModel W B where
  real := simple_realized D 1 (levelOne_shift I)
  one := simple_weightOne D 1 (levelOne_shift I)
  nonzero := (simpleVOA_isSimple D 1 (levelOne_shift I)).vacuum_ne_zero
  stress := cartan_stress W B D rfl (simple_sugawara D 1 (levelOne_shift I))
    (simple_diagonal (n := n))

theorem simple_singlet_count (d : ℕ) :
    Module.finrank ℂ (horizontal W B d) = Nat.card (TraceParts n d) := by
  rw [singlet_piece]
  exact (simple_cartan_model (n := n)).singlet_count d

/-- Equality in the oscillator lower bound for the simple level-one module. -/
theorem free_character (d : ℕ) :
    (Module.finrank ℂ (horizontal W B d) : ℤ) =
      PowerSeries.coeff d (∏ i : Fin (n + 1), tower (i.val + 1) : PowerSeries ℤ) := by
  rw [simple_singlet_count]
  exact (coeff_product (fun i : Fin (n + 1) => i.val+1) d).symm

/-- Ordered trace words give a basis for every ordering of each multiset. -/
theorem singlet_basis {d : ℕ} (w : TraceParts n d → List (Fin (n + 1) × ℕ))
    (hw : ∀ p, (w p : Multiset (Fin (n + 1) × ℕ)) = p.val) :
    ∃ b : Module.Basis (TraceParts n d) ℂ (horizontal W B d), ∀ p,
      (b p).val = CreationWord.state (W).toPreVertexAlgebra.toSuper
        (fun i => freeCurrent B (spin i)) (w p) :=
  basis_of_model W B (simple_cartan_model (n := n)) (simple_diagonal (n := n)) w hw

end
end VOA.AffineGeneral.MatrixCurrent
