/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixWeightTrace

/-!
# Type A Weyl extraction in a finite-dimensional stable subspace

Read the multiplicity of the trivial representation from joint diagonal
eigenspaces, with the signs of the permutations. No decomposition into
irreducibles, weight basis, or positive form is assumed.
-/

namespace VOA.TypeAWeyl
open Module Finset
noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

namespace Action.Stable
variable {A : Action n M} {G : Submodule ℂ M} [FiniteDimensional ℂ G] (h : A.Stable G)

include h in
theorem multiplicity_complex :
    (finrank ℂ (A.fixed G) : ℂ) =
      alt (fun w => (finrank ℂ (A.space G w) : ℂ)) := by
  have e := trace_zero h.entry h.scalar h.trace_diag h.trace_step
  simp_rw [h.trace_sum] at e
  have rank' (w : Wt) : (finrank ℂ (A.space G w) : ℂ) =
      (finrank ℂ (A.imageSpace G w) : ℂ) +
        if w = 0 then (finrank ℂ (A.fixed G) : ℂ) else 0 := by
    rw [h.rank, Nat.cast_add]
    split <;> simp
  simp_rw [rank']
  unfold alt
  simp only [mul_add, sum_add_distrib]
  unfold alt at e
  rw [e, zero_add]
  exact (alt_origin (n := n) _).symm

include h in
/-- The all-rank alternating sum, over the integers. -/
theorem multiplicity :
    (finrank ℂ (A.fixed G) : ℤ) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
        (finrank ℂ (A.space G (weight σ)) : ℤ) := by
  have e := h.multiplicity_complex
  unfold alt at e
  apply (Int.cast_injective (α := ℂ))
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul]
  exact e

end Action.Stable
end
end VOA.TypeAWeyl
