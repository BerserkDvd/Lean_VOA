/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.VirasoroVacuumEvaluation
import VOA.Examples.VirasoroMoments
import VOA.Core.InvariantFormCanonicalPStep

/-!
# The universal conformal homomorphism from the Virasoro vacuum VOA

Every VOA is a Virasoro vacuum representation at its central charge.
Evaluation descends to the universal vacuum module. The iterate identity
extends intertwining of the Virasoro modes to all vertex products.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VOA

open VirDeformModes VirModule Module
noncomputable section

/-- Intertwining the generators of a cyclic VOA suffices for an arbitrary
linear map preserving the vacuum, including maps with nontrivial kernel. -/
theorem VacuumMoments.Cyclic.hom_of_intertwining {V U ι : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {W : VertexOperatorAlgebra V} {T : VertexOperatorAlgebra U} {g : ι → V}
    (hg : VacuumMoments.Cyclic W g) (e : V →ₗ[ℂ] U)
    (hv : e W.vacuum = T.vacuum)
    (hm : ∀ i n x, e (W.smul (g i) n x) = T.smul (e (g i)) n (e x)) :
    IsVOAHom W T e := by
  refine ⟨hv, ?_⟩
  refine hg.induction (P := fun u => ∀ n x, e (W.smul u n x) = T.smul (e u) n (e x))
    ?_ ?_ ?_ ?_ ?_
  · intro n x
    simp
  · intro a b ha hb n x
    simp only [PreVertexAlgebra.smul_add_left, map_add, ha, hb]
  · intro c a ha n x
    simp only [PreVertexAlgebra.smul_smul_left, map_smul, ha]
  · intro n x
    simp only [hv, PreVertexAlgebra.smul_vacuum_left]
    split_ifs <;> simp
  · intro i m a ha n x
    have hs := mode_iterate_body_support_finite (W := W) (u := g i) (a := a) (b := x) m n
    rw [hm, W.mode_iterate, T.mode_iterate, map_finsum e (f := _) hs]
    refine finsum_congr fun j => ?_
    rw [map_smul, map_sub, map_smul, hm, ha, ha, hm]

namespace VirModule

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (W : VertexOperatorAlgebra M)
  {c : ℂ} (hc : W.centralCharge = c)

private def modes : CentralVirasoroData M where
  L := W.L
  central := W.centralCharge • (1 : End ℂ M)
  comm m n := by rw [W.L_virasoro, smul_smul]
  central_comm n := by rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- The ordinary Virasoro representation on a VOA with its vacuum. -/
def vacuumRealization (hc : W.centralCharge = c) : VacuumVirasoroRealization c M :=
  fixedVacuum (modes W) (show (modes W).central = c • (1 : End ℂ M) by
    rw [← hc]; rfl) W.vacuum (fun n hn => (W.creation _).2 (n+1) (by omega))

/-- The canonical map from the Virasoro vacuum algebra of matching charge. -/
def vacuumMap (hc : W.centralCharge = c) : VirUniv c →ₗ[ℂ] M :=
  (vacuumRealization W hc).eval

theorem vacuumMap_vacuum : vacuumMap W hc (virasoroVOA c).vacuum = W.vacuum :=
  (vacuumRealization W hc).eval_vacuum

theorem vacuumMap_mode (n : ℤ) (x : VirUniv c) :
    vacuumMap W hc ((virasoroVOA c).smul (virasoroVOA c).conformalVector n x) =
      W.smul W.conformalVector n (vacuumMap W hc x) := by
  change (vacuumRealization W hc).eval (mode (virYA c (omegaVir c)) n x) = _
  rw [virYA_omega, mode_YomegaVir, show Lop c (n-1) = virVacRho c (VOA.L (n-1)) from rfl,
    VacuumVirasoroRealization.eval_action]
  unfold vacuumRealization fixedVacuum
  dsimp only
  rw [fixedRho_L]
  change W.L (n-1) (vacuumMap W hc x) = _
  rw [VertexOperatorAlgebra.L_def, sub_add_cancel]
  rfl

theorem vacuumMap_conformal :
    vacuumMap W hc (virasoroVOA c).conformalVector = W.conformalVector := by
  simpa only [PreVertexAlgebra.smul_vacuum_neg_one, vacuumMap_vacuum] using
    vacuumMap_mode W hc (-1) (virasoroVOA c).vacuum

theorem vacuumMap_hom : IsVOAHom (virasoroVOA c) W (vacuumMap W hc) := by
  apply (VirasoroMoments.cyclic c).hom_of_intertwining _ (vacuumMap_vacuum W hc)
  intro i n x
  rw [VirasoroMoments.mark, vacuumMap_conformal, vacuumMap_mode]

/-- The universal property with no surjectivity or simplicity hypotheses. -/
theorem existsUnique_vacuumMap (hc : W.centralCharge = c) :
    ∃! f : VirUniv c →ₗ[ℂ] M, IsVOAHom (virasoroVOA c) W f ∧
      f (virasoroVOA c).conformalVector = W.conformalVector := by
  refine ⟨_, ⟨vacuumMap_hom W hc, vacuumMap_conformal W hc⟩, ?_⟩
  intro f hf
  exact (VirasoroMoments.cyclic c).hom_ext hf.1 (vacuumMap_hom W hc)
    (fun _ => hf.2.trans (vacuumMap_conformal W hc).symm)

end VirModule
end
end VOA
