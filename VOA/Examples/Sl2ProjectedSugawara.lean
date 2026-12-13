/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2DiagonalProjection
import VOA.Examples.Sl2CosetConcreteConformal

/-!
# Vacuum projection of the diagonal Sugawara action

On the commutant, the minus-second Sugawara mode acts by a quadratic
expression in the minus-first current modes. Vacuum contraction replaces
both diagonal modes by the corresponding modes on the remaining factor.
-/

namespace VOA.Sl2DiagonalProjection

open AffineVOA Sl2Coset Sl2CosetConcrete Sl2SemiInfinite
open VacuumMoments DiagonalProjection AffineSl2GeneralRigidity
open scoped TensorProduct

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {V : SuperVertexAlgebra M} {l : ℂ} (B : AffineSl2Action V l)

/-- The creation part of the quadratic Casimir at weight two. -/
def quadraticCreation : Module.End ℂ M :=
  ∑ a : Fin 3, ∑ b : Fin 3, kappaInv a b •
    (mode (V.Y (B.current a)) (-1) * mode (V.Y (B.current b)) (-1))

theorem quadraticCreation_vacuum : quadraticCreation B V.vacuum = quadraticState B := by
  simp only [quadraticCreation, quadraticState, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, (V.creation _).1]

theorem sugawara_on_coset (H : TranslationCovariant V) {x : M} (hx : x ∈ cosetSubspace B) :
    mode (V.Y (sugawaraState B)) (-1) x = (2 * (l + 2))⁻¹ • quadraticCreation B x := by
  let F := mode (V.Y x) (-1)
  have comm : quadraticCreation B * F = F * quadraticCreation B := by
    simp only [quadraticCreation, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, mul_assoc, F, current_mode_coset_mode_commute B H hx,
      ← mul_assoc (mode (V.Y (B.current _)) (-1)) (mode (V.Y x) (-1))]
  have hs := congrArg (fun f : Module.End ℂ M => f V.vacuum)
    (sugawara_mode_coset_mode_commute B H hx (-1) (-1))
  simp only [Module.End.mul_apply, (V.creation _).1] at hs
  rw [hs, sugawaraState, map_smul, ← quadraticCreation_vacuum]
  have he := congrArg (fun f : Module.End ℂ M => f V.vacuum) comm.symm
  simp only [F, Module.End.mul_apply, (V.creation _).1] at he
  rw [he]

variable (k : ℂ) (hk : k + 2 ≠ 0) (hV : TensorVA.ParityCompatible V)
  (hG : TensorVA.TensorGradingHyp (simpleSVA k hk) V)

local notation "P" => project (U := M) (bra (simple k hk) (simple_vacuum_ne_zero k hk))
local notation "A" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction k hk)
local notation "D" => tensorAffineAction A B (simpleParityCompatible k hk) hV hG
local notation "R" => TensorVA.tensorSVA (simpleSVA k hk) V (simpleParityCompatible k hk) hV hG

theorem project_negative_current (a : Fin 3) (n : ℤ) (hn : n < 0)
    (x : (WakModule k ⧸ QuotVOA.maxGradedIdeal (universal k hk)) ⊗[ℂ] M) :
    P (mode ((R).Y ((D).current a)) n x) = mode (V.Y (B.current a)) n (P x) := by
  change P (mode (TensorVA.tenY (simpleSVA k hk) V (tensorCurrentState A B a)) n x) = _
  rw [diagonal_mode]
  exact project_creation _ (by decide : (0 : ℤ) < 1) (currents_weight k hk a) hn _ x

theorem project_quadraticCreation
    (x : (WakModule k ⧸ QuotVOA.maxGradedIdeal (universal k hk)) ⊗[ℂ] M) :
    P (quadraticCreation D x) = quadraticCreation B (P x) := by
  simp only [quadraticCreation, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul, project_negative_current B k hk hV hG _ (-1) (by decide)]

/-- Diagonal Sugawara contribution to the projected stress-tensor recursion. -/
theorem project_sugawara (H : TranslationCovariant R)
    {x : (WakModule k ⧸ QuotVOA.maxGradedIdeal (universal k hk)) ⊗[ℂ] M}
    (hx : x ∈ cosetSubspace D) :
    P (mode ((R).Y (sugawaraState D)) (-1) x) =
      (2 * (k + l + 2))⁻¹ • quadraticCreation B (P x) := by
  rw [sugawara_on_coset _ H hx, map_smul, project_quadraticCreation]

end
end VOA.Sl2DiagonalProjection
