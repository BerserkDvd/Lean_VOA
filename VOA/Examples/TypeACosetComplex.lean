/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnTensorScreening
import VOA.Examples.DSSlnFree
import VOA.Examples.FreeSingletBasis

/-!
# The complex of the diagonal coset of `𝔰𝔩_N`

For `N = n + 2` and `k ≠ −N`, the tensor product of the complex of `V^k(𝔰𝔩_N)`
(`Examples.DSSlnAffine`) with the simple affine vertex algebra `L₁(𝔰𝔩_N)` carries the data of
the complex of `𝔰𝔩_N` for the diagonal currents, at the level `k + 1` (`cosetData`): the
construction of `Examples.DSSlnTensorRight` with the currents of `L₁(𝔰𝔩_N)`.  Its differential
of the zero character computes the semi-infinite cohomology of the strictly upper triangular
currents of the diagonal action on `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`.

The complex of `V^k(𝔰𝔩_N)` is freely generated, so the results of `Examples.DSSlnTensorKoszul`,
`Examples.DSSlnTensorMiura` and `Examples.DSSlnTensorScreening` apply: the closed vectors have a
Miura map to the bosons at level `k + N` tensored with `L₁(𝔰𝔩_N)` (`cosetMiura`), which vanishes
on the exact vectors, and whose images are killed by the screening operators with coefficients
(`scrTen_cosetMiura`).

## Main declarations

* `DSSln.l1VOA`, `l1Cur`, `l1J`, `l1J_l1J` — the currents of `L₁(𝔰𝔩_N)`.
* `DSSln.cosetSVA`, `cosetData` — **the complex.**
* `DSSln.cosetMiura`, `cosetMiura_exact`, `scrTen_cosetMiura`, `diagTen_cosetMiura` — the Miura
  map on its closed vectors.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN
open scoped TensorProduct
open Module (End)

noncomputable section

variable (n : ℕ)

/-! ## §1  The currents of `L₁(𝔰𝔩_N)` -/

/-- The space of `L₁(𝔰𝔩_N)`. -/
abbrev L1Space : Type :=
  Vacuum (slD n) 1 ⧸ maxIdeal (slD n) 1 (levelOne_shift (Fin (n + 2)))

/-- The simple affine vertex operator algebra `L₁(𝔰𝔩_N)`. -/
def l1VOA : VertexOperatorAlgebra (L1Space n) :=
  simpleVOA (slD n) 1 (levelOne_shift (Fin (n + 2)))

/-- `L₁(𝔰𝔩_N)` as a super vertex algebra. -/
abbrev l1SVA : SuperVertexAlgebra (L1Space n) := (l1VOA n).toPreVertexAlgebra.toSuper

/-- The currents of `L₁(𝔰𝔩_N)`. -/
def l1Cur : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 (l1VOA n).vacuum :=
  simple (slD n) 1 (levelOne_shift (Fin (n + 2)))

/-- The modes of the fields of the currents are the operators of the affine algebra. -/
theorem l1_realized : Realized (l1SVA n) (l1Cur n) :=
  simple_realized (slD n) 1 (levelOne_shift (Fin (n + 2)))

/-- The current of the traceless part of a matrix unit. -/
def l1J (r s : Fin (n + 2)) : L1Space n :=
  (l1Cur n).op (-1) (proj (unit (r, s))) (l1VOA n).vacuum

theorem l1J_even (r s : Fin (n + 2)) : l1J n r s ∈ (l1SVA n).parity 0 :=
  DSMor.mem_parity_zero_toSuper _ _

omit n in
private theorem ite_sub_apply {𝔤 X : Type*} [AddCommGroup 𝔤] [Module ℂ 𝔤] [AddCommGroup X]
    [Module ℂ X] (F : 𝔤 →ₗ[ℂ] End ℂ X) (v : X) (p q : Prop) [Decidable p] [Decidable q]
    (a b : 𝔤) :
    F ((if p then a else 0) - (if q then b else 0)) v =
      (if p then F a v else 0) - (if q then F b v else 0) := by
  rw [map_sub, LinearMap.sub_apply]
  congr 1
  · split_ifs
    · rfl
    · rw [map_zero, LinearMap.zero_apply]
  · split_ifs
    · rfl
    · rw [map_zero, LinearMap.zero_apply]

omit n in
/-- The products of the currents of a module with a vacuum, with the bracket and the form
given. -/
theorem op_creation_of {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    {X : Type*} [AddCommGroup X] [Module ℂ X] {k : ℂ} {v : X} (A : VacuumCurrents κ k v)
    (x y z : 𝔤) (c : ℂ) (w : X) (hz : ⁅x, y⁆ = z) (hc : κ x y = c) (hw : A.op (-1) z v = w)
    (j : ℕ) :
    A.op (j : ℤ) x (A.op (-1) y v) =
      if j = 0 then w else if j = 1 then (k * c) • v else 0 := by
  subst hz hc hw
  exact op_creation A x y j

/-- **The products of the currents of `L₁(𝔰𝔩_N)`.** -/
theorem l1J_l1J (r s t u : Fin (n + 2)) (j : ℕ) :
    mode ((l1SVA n).Y (l1J n r s)) j (l1J n t u) =
      if j = 0 then (if s = t then l1J n r u else 0) - (if u = r then l1J n t s else 0)
      else if j = 1 then ((1 : ℂ) * kd (n + 2) r s t u) • (l1SVA n).vacuum else 0 :=
  (congrArg (fun f => f (l1J n t u)) (l1_realized n (j : ℤ) (proj (unit (r, s))))).trans
    (op_creation_of (l1Cur n) (proj (unit (r, s))) (proj (unit (t, u))) _ _ _
      (lie_proj_unit r s t u) (form_proj_unit r s t u)
      (ite_sub_apply ((l1Cur n).op (-1)) (l1VOA n).vacuum (s = t) (u = r)
        (proj (unit (r, u))) (proj (unit (t, s)))) j)

/-! ## §2  The complex -/

variable (k : ℂ) (hk : k + (slD n).h ≠ 0)

theorem dsSVA_compatible : TensorVA.ParityCompatible (dsSVA n k hk) :=
  parityCompatible_tensorSVA _ _ (affSVA_compatible n k hk) (ghM n).compatible
    (ds_gradingHyp n k hk)

theorem dsSVA_natSupported : DSMor.NatSupported (dsSVA n k hk).grading :=
  natSupported_tensorSVA _ _ _ _ _
    (DSMor.natSupported_toSuper _ (affineVOA (slD n) k hk).positivity) (ghM n).supported

theorem coset_gradingHyp : TensorVA.TensorGradingHyp (dsSVA n k hk) (l1SVA n) :=
  DSMor.tensorGradingHyp_of_natSupported _ _ (dsSVA_natSupported n k hk)
    (Sl2CosetConcrete.voaNatSupported (l1VOA n))

/-- The super vertex algebra of the complex of the coset: the complex of `V^k(𝔰𝔩_N)` tensored
with `L₁(𝔰𝔩_N)`. -/
abbrev cosetSVA : SuperVertexAlgebra
    ((Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n) :=
  TensorVA.tensorSVA (dsSVA n k hk) (l1SVA n) (dsSVA_compatible n k hk)
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n)) (coset_gradingHyp n k hk)

/-- **The complex of the diagonal coset**: the data of the complex of `𝔰𝔩_N` on
`V^k(𝔰𝔩_N) ⊗ (bc)^{N(N−1)/2} ⊗ L₁(𝔰𝔩_N)` for the diagonal currents, at the level `k + 1`. -/
def cosetData : Data (cosetSVA n k hk) (n + 2) (k + 1) :=
  (dsData n k hk).tensorRight (dsSVA n k hk) (l1SVA n) (dsSVA_compatible n k hk)
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n)) (coset_gradingHyp n k hk)
    (Sl2CosetConcrete.voaTranslation (l1VOA n)) 1 (l1J n) (l1J_even n) (l1J_l1J n)

/-! ## §3  The Miura map on the closed vectors -/

/-- **The Miura map on the closed vectors of the complex of the coset**, with values in the
bosons at level `k + N` tensored with `L₁(𝔰𝔩_N)`. -/
def cosetMiura (z : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n) :
    FockN (n + 2) ⊗[ℂ] L1Space n :=
  Data.cohMiura (dsSVA n k hk) (l1SVA n) (dsSVA_compatible n k hk)
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n)) (coset_gradingHyp n k hk) (dsData n k hk)
    (Sl2CosetConcrete.voaTranslation (l1VOA n)) 1 (l1J n) (l1J_even n) (l1J_l1J n)
    (dsData_free n k hk) z

theorem cosetMiura_exact (y : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n) :
    cosetMiura n k hk ((cosetData n k hk).Q 0 y) = 0 :=
  Data.cohMiura_exact _ _ _ _ _ _ _ _ _ _ _ _ y

theorem cosetMiura_add {z z' : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n}
    (hz : (cosetData n k hk).Q 0 z = 0) (hz' : (cosetData n k hk).Q 0 z' = 0) :
    cosetMiura n k hk (z + z') = cosetMiura n k hk z + cosetMiura n k hk z' :=
  Data.cohMiura_add _ _ _ _ _ _ _ _ _ _ _ _ hz hz'

theorem cosetMiura_smul (c : ℂ) {z : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n}
    (hz : (cosetData n k hk).Q 0 z = 0) :
    cosetMiura n k hk (c • z) = c • cosetMiura n k hk z :=
  Data.cohMiura_smul _ _ _ _ _ _ _ _ _ _ _ _ c hz

include hk in
theorem coset_kappa_ne : k + ((n + 2 : ℕ) : ℂ) ≠ 0 := by
  rw [slD_h] at hk
  convert hk using 1
  push_cast
  ring

/-- **The Miura image of a closed vector of the complex of the coset is killed by the screening
operators with coefficients**: for every simple root `(i, i+1)`,
`∑_m (V₍₋ₘ₋₁₎ ⊗ (E_{i,i+1})₍ₘ₎) (cosetMiura z) = 0`, with `V` the vertex operator of the root at
`β = 1/(k + N)` and `E_{i,i+1}` the root current of `L₁(𝔰𝔩_N)`. -/
theorem scrTen_cosetMiura {i i' : Fin (n + 2)} (hi : i'.val = i.val + 1)
    {z : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n}
    (hz : (cosetData n k hk).Q 0 z = 0) :
    scrTen (l1SVA n) (scrCharge i i') (k + ((n + 2 : ℕ) : ℂ))⁻¹ (l1J n i i')
      (cosetMiura n k hk z) = 0 :=
  Data.scrTen_cohMiura _ _ _ _ _ _ _ _ _ _ _ _ hi (coset_kappa_ne n k hk) hz

/-- **The Miura image of a closed vector killed by a mode of a diagonal hatted current** is
killed by the corresponding mode of the bosons plus the mode of the Cartan current of
`L₁(𝔰𝔩_N)`. -/
theorem diagTen_cosetMiura (t : Fin (n + 2)) (m : ℤ)
    {z : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n}
    (hz : (cosetData n k hk).Q 0 z = 0)
    (h0 : mode ((cosetSVA n k hk).Y ((cosetData n k hk).Jhat t t)) m z = 0) :
    Data.diagTen (l1SVA n) (ℓ := k) (l1J n) t m (cosetMiura n k hk z) = 0 :=
  Data.diagTen_cohMiura _ _ _ _ _ _ _ _ _ _ _ _ t m hz h0

end

end VOA.DSSln
