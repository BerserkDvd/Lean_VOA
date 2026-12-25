/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.TensorHom
import VOA.Examples.DSSlnTensorInvariants
import VOA.Examples.LevelOneRelative
import VOA.Examples.MatrixHighest
import VOA.Examples.TypeACosetComplex

/-!
# The complex of `V^k(𝔰𝔩_N)` with a second factor at level one

`Examples.TypeACosetComplex` treats the complex of the diagonal currents of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`.
Here `L₁(𝔰𝔩_N)` is replaced by any even vertex algebra `P` with currents of `𝔰𝔩_N` at level one, of
weight one, whose weights are natural numbers (`SecondFactor`).  The example in view is the
square-zero extension of `L₁(𝔰𝔩_N)` by a level-one module (`Examples.TypeACosetModules`), which
gives the products of the coset on the multiplicity spaces of a module.

A vector `u` of `V^k ⊗ P` killed by the nonnegative modes of the diagonal currents of the strictly
upper triangular matrices (`closedVec`) is closed in the complex (`emb_closed`), and so has a Miura
image `miura (emb u)` in the bosons at level `k + N` tensored with `P`.

## Main declarations

* `DSSln.SecondFactor`, `SecondFactor.cplx`, `data`, `miura`, `diag`, `emb`, `closedVec`.
* **`SecondFactor.emb_closed`**, `diagTen_eq_dgOp`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura
open scoped TensorProduct
open Module (End)

noncomputable section

/-- **A second factor**: an even vertex algebra with currents of `𝔰𝔩_N`, `N = n + 2`, at level one,
of weight one, whose weights are natural numbers. -/
structure SecondFactor (n : ℕ) (P : Type*) [AddCommGroup P] [Module ℂ P] where
  /-- The vertex algebra. -/
  alg : SuperVertexAlgebra P
  /-- Its translation. -/
  translation : TranslationCovariant alg
  even : ∀ y, y ∈ alg.parity 0
  supported : DSMor.NatSupported alg.grading
  /-- The currents. -/
  currents : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 alg.vacuum
  real : Realized alg currents
  weight : ∀ x, currents.op (-1) x alg.vacuum ∈ alg.grading 1

namespace SecondFactor

variable {n : ℕ} {P : Type*} [AddCommGroup P] [Module ℂ P] (F : SecondFactor n P)

/-! ## §1  The complex -/

/-- The current of the traceless part of a matrix unit. -/
def J (r s : Fin (n + 2)) : P := F.currents.op (-1) (proj (unit (r, s))) F.alg.vacuum

theorem J_even (r s : Fin (n + 2)) : F.J r s ∈ F.alg.parity 0 := F.even _

theorem J_mode (r s : Fin (n + 2)) (m : ℤ) :
    mode (F.alg.Y (F.J r s)) m = F.currents.op m (proj (unit (r, s))) := F.real m _

/-- The products of the currents. -/
theorem J_J (r s t u : Fin (n + 2)) (j : ℕ) :
    mode (F.alg.Y (F.J r s)) j (F.J t u) =
      if j = 0 then (if s = t then F.J r u else 0) - (if u = r then F.J t s else 0)
      else if j = 1 then ((1 : ℂ) * kd (n + 2) r s t u) • F.alg.vacuum else 0 := by
  rw [J_mode]
  refine op_creation_of F.currents (proj (unit (r, s))) (proj (unit (t, u))) _ _ _
    (lie_proj_unit r s t u) (form_proj_unit r s t u) ?_ j
  rw [map_sub, LinearMap.sub_apply]
  congr 1
  · split_ifs
    · rfl
    · rw [map_zero, LinearMap.zero_apply]
  · split_ifs
    · rfl
    · rw [map_zero, LinearMap.zero_apply]

theorem compatible : TensorVA.ParityCompatible F.alg :=
  TensorVA.parityCompatible_of_parity_zero_eq_top F.alg (eq_top_iff.mpr fun y _ => F.even y)

variable (k : ℂ) (hk : k + (slD n).h ≠ 0)

theorem gradingHyp : TensorVA.TensorGradingHyp (dsSVA n k hk) F.alg :=
  DSMor.tensorGradingHyp_of_natSupported _ _ (dsSVA_natSupported n k hk) F.supported

/-- The super vertex algebra of the complex. -/
abbrev cplx : SuperVertexAlgebra ((Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] P) :=
  TensorVA.tensorSVA (dsSVA n k hk) F.alg (dsSVA_compatible n k hk) F.compatible
    (F.gradingHyp k hk)

/-- **The complex of the diagonal currents** of `V^k(𝔰𝔩_N) ⊗ P`. -/
def data : Data (F.cplx k hk) (n + 2) (k + 1) :=
  (dsData n k hk).tensorRight (dsSVA n k hk) F.alg (dsSVA_compatible n k hk) F.compatible
    (F.gradingHyp k hk) F.translation 1 F.J F.J_even F.J_J

/-- **The Miura map on the closed vectors of the complex.** -/
def miura (z : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] P) : FockN (n + 2) ⊗[ℂ] P :=
  Data.cohMiura (dsSVA n k hk) F.alg (dsSVA_compatible n k hk) F.compatible (F.gradingHyp k hk)
    (dsData n k hk) F.translation 1 F.J F.J_even F.J_J (dsData_free n k hk) z

/-! ## §2  The tensor product in the complex -/

/-- **The diagonal currents.** -/
abbrev diag : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) (k + 1)
    (vacuumA (slD n) k ⊗ₜ[ℂ] F.alg.vacuum) := (universal (slD n) k).tensor F.currents

/-- The embedding of the tensor product in the complex: the vectors without ghosts. -/
def emb (P : Type*) [AddCommGroup P] [Module ℂ P] (k : ℂ) : Vacuum (slD n) k ⊗[ℂ] P →ₗ[ℂ]
    (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] P :=
  insertMid (Vacuum (slD n) k) P (ghM n).W.vacuum

theorem diagMode_eq (r s : Fin (n + 2)) (m : ℤ) :
    diagMode (affSVA n k hk) F.alg (fun r s => cur n k (proj (unit (r, s)))) F.J r s m =
      (F.diag k).op m (proj (unit (r, s))) :=
  congrArg₂ (fun (f : End ℂ (Vacuum (slD n) k)) (g : End ℂ P) =>
      f.rTensor P + g.lTensor (Vacuum (slD n) k))
    (cur_realized n k hk (proj (unit (r, s))) m) (F.J_mode r s m)

/-- **The vectors killed by the nonnegative modes of the diagonal currents of the strictly upper
triangular matrices.** -/
abbrev closedVec : Submodule ℂ (Vacuum (slD n) k ⊗[ℂ] P) := upper (F.diag k)

/-- **These vectors are closed in the complex.** -/
theorem emb_closed {u : Vacuum (slD n) k ⊗[ℂ] P} (hu : u ∈ F.closedVec k) :
    (F.data k hk).Q 0 (emb P k u) = 0 :=
  Q_insertMid_eq_zero (affSVA n k hk) (ghM n).W F.alg (affSVA_compatible n k hk)
    (ghM n).compatible (ds_gradingHyp n k hk) (dsSVA_compatible n k hk) F.compatible
    (F.gradingHyp k hk) (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) k hk)) (ghM n).fields
    (rootEquiv n) k (fun r s => cur n k (proj (unit (r, s))))
    (fun _ _ => DSMor.mem_parity_zero_toSuper _ _) (cur_J_J n k hk) F.translation 1 F.J F.J_even
    F.J_J (fun x => DSMor.mem_parity_zero_toSuper _ x)
    (fun r s hrs m hm => (congrArg (fun f : End ℂ (Vacuum (slD n) k ⊗[ℂ] P) => f u)
      (F.diagMode_eq k hk r s m)).trans (hu r s hrs m hm))

theorem diagTen_eq_dgOp (t : Fin (n + 2)) (m : ℤ) :
    Data.diagTen F.alg (ℓ := k) F.J t m = dgOp (k + ((n + 2 : ℕ) : ℂ)) F.currents t m :=
  congrArg (fun f : End ℂ P =>
      (oscθ (k + ((n + 2 : ℕ) : ℂ)) (theta t) m).rTensor P + f.lTensor (FockN (n + 2)))
    (F.J_mode t t m)

end SecondFactor

end

end VOA.DSSln
