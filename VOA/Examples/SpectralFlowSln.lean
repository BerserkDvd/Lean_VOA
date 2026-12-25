/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.SpectralFlow
import VOA.Examples.LevelOneModules
import VOA.Examples.TypeACosetRelative
import VOA.Examples.WeylModuleSln

/-!
# The spectral flow of modules of the affine Lie algebra of type A

For integers `w_1, …, w_n` the element `h_w = ∑_i w_i H_i` of the Cartan subalgebra of `𝔰𝔩_n`, `H_i`
the traceless part of the matrix unit `E_ii`, is a coweight (`isCoweight_cartanEl`): the coweights
of the adjoint group `PGL_n`.  The spectral flow by `h_w` of a module of level `k` has the currents

  `E_ij'₍ₘ₎ = E_ij₍ₘ₊w_i−w_j₎`,  `i ≠ j`,    `H_i'₍ₘ₎ = H_i₍ₘ₎ + δ_{m,0} k (w_i − mean w)`

(`flow_root`, `flow_axis`), and the vacuum vector of the spectral flow of the vacuum module has the
conformal weight `k|w|²/2`, with the norm of the traceless part of `w` (`flow_vacuum_energy`).

At level one the spectral flows of `L₁(𝔰𝔩_n)` are the modules `M_w` of `Examples.LevelOneFlow` and
`Examples.LevelOneModules`.  For a dominant weight `μ` the vacuum vector of `M_μ` is a highest
weight vector of weight `μ`; so every dominant weight is the highest weight of a finite-dimensional
irreducible representation of `𝔰𝔩_n` (`DSSln.exists_irreducible_rep`).

## Main declarations

* **`MatrixCurrent.isCoweight_cartanEl`**.
* `MatrixCurrent.flow_root`, `MatrixCurrent.flow_axis`.
* `MatrixCurrent.form_cartanEl_cartanEl`, **`MatrixCurrent.flow_vacuum_energy`**.
* `MatrixCurrent.flowCur_locallyFinite`, `MatrixCurrent.exists_irreducible_of_flow`,
  `DSSln.l1_integral`, **`DSSln.exists_irreducible_rep`**.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl
open Module (End)

noncomputable section

variable {n : ℕ} [NeZero n]

/-! ## §1  The coweights, and the currents of the spectral flow -/

/-- **The coweights of `𝔰𝔩_n`**: the element `h_w = ∑_i w_i H_i` of the Cartan subalgebra, `H_i` the
traceless part of the matrix unit `E_ii`, is a coweight for all integers `w_i`. -/
theorem isCoweight_cartanEl (w : Fin n → ℤ) : IsCoweight (cartanEl w) := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  rw [← proj_sl x, ← expand x.val, map_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (w p.1 - w p.2) (mem_charge.mpr ?_))
  exact cartanEl_root w p.1 p.2

variable {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X] (A : SmoothModule (form (Fin n)) k X)
  (w : Fin n → ℤ)

/-- **The root currents of the spectral flow**: `E_ij'₍ₘ₎ = E_ij₍ₘ₊w_i−w_j₎`. -/
theorem flow_root {i j : Fin n} (hij : i ≠ j) (m : ℤ) :
    (A.flow (isCoweight_cartanEl w) invariant).op m (matrixRoot i j) =
      A.op (m + (w i - w j)) (matrixRoot i j) := LinearMap.ext fun u => by
  rw [A.flow_op _ _ m (cartanEl_root w i j), form_cartanEl_root w hij, mul_zero,
    ite_self, zero_smul,
    add_zero]

/-- **The Cartan currents of the spectral flow**: `H_i'₍ₘ₎ = H_i₍ₘ₎ + δ_{m,0} k (w_i − mean w)`. -/
theorem flow_axis (i : Fin n) (m : ℤ) (u : X) :
    (A.flow (isCoweight_cartanEl w) invariant).op m (axis i) u =
      A.op m (axis i) u + (if m = 0 then k * ((w i : ℂ) - mean w) else 0) • u := by
  have h : ⁅cartanEl w, axis i⁆ = ((0 : ℤ) : ℂ) • axis i := by
    rw [cartanEl_axis, Int.cast_zero, zero_smul]
  rw [A.flow_op _ _ m h, form_cartanEl_axis, add_zero]
  rfl

theorem form_cartanEl_cartanEl : form (Fin n) (cartanEl w) (cartanEl w) = tracelessNorm w := by
  have h : ∀ i, form (Fin n) (∑ j, (w j : ℂ) • axis j) (axis i) =
      (w i : ℂ) - (n : ℂ)⁻¹ * ∑ j, (w j : ℂ) := form_cartanEl_axis w
  rw [cartanEl, map_sum]
  simp only [map_smul, smul_eq_mul, h, tracelessNorm, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  ring_nf

/-- **The conformal weight of the vacuum vector of the spectral flow** of the vacuum module of level
`k` by the coweight `w` is `k|w|²/2`, with the norm of the traceless part of `w`. -/
theorem flow_vacuum_energy [Nontrivial (Fin n)] (hk : k + (data (Fin n)).h ≠ 0) :
    ((vacuumSmooth (data (Fin n)).invariant k).flow (isCoweight_cartanEl w)
        (data (Fin n)).invariant).energy (data (Fin n)) hk
      (AffineLie.vacuumVector (form (Fin n)) (data (Fin n)).invariant k) =
        (k * tracelessNorm w / 2) •
          AffineLie.vacuumVector (form (Fin n)) (data (Fin n)).invariant k := by
  rw [flow_energy_vacuum, form_cartanEl_cartanEl]

/-! ## §2  The spectral flows of a level-one algebra -/

/-- **The zero modes of the currents of a spectral flow of a level-one algebra are locally
finite.** -/
theorem flowCur_locallyFinite {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
    (C : CartanModel W B) (hi : (matrixAction B).Integral) (w : Fin n → ℤ) :
    (matrixAction (flowCur C hi w)).LocallyFinite := fun x => by
  obtain ⟨G, hG, hst, hx⟩ := flowAction_locallyFinite hi C w x
  refine ⟨G, hG, fun i j y hy => ?_, hx⟩
  have h := hst i j y hy
  rw [flowAction_eq C hi] at h
  exact (Submodule.add_mem_iff_left G (G.smul_mem _ hy)).mp h

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The representation that the vacuum vector of a spectral flow generates**: for a dominant
weight `μ` the vacuum vector of the spectral flow by `μ` of a level-one algebra is a highest weight
vector of weight `μ`, and it generates a finite-dimensional irreducible representation of
`𝔰𝔩_n`. -/
theorem exists_irreducible_of_flow {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}
    (C : CartanModel W B) (hi : (matrixAction B).Integral) {μ : Fin n → ℤ}
    (hdom : ∀ r s : Fin n, r < s → μ s ≤ μ r) :
    ∃ (F : Submodule ℂ V) (ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ F) (e : F),
      FiniteDimensional ℂ F ∧ (repAction ρ).Irreducible ∧ IsHighestVector ρ μ e := by
  obtain ⟨F, ρ, e, h1, h2, h3, -⟩ := exists_irreducible_of_highest
    (flowCur_locallyFinite C hi μ) C.nonzero (μ := μ)
    (fun i j hij => by
      rw [flowCur_root _ _ _ hij.ne]
      exact B.vacuum _ (by have := hdom i j hij; omega) _)
    (fun t => by
      rw [flowCur_axis, B.vacuum 0 le_rfl, zero_add, ite_eq_left rfl]
      rfl)
  exact ⟨F, ρ, e, h1, h2, h3⟩

end

end VOA.AffineGeneral.MatrixCurrent

/-! ## §3  Irreducible representations of `𝔰𝔩_N` -/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear TypeAWeyl
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The zero modes of the currents of `L₁(𝔰𝔩_N)` have integral weights. -/
theorem l1_integral (n : ℕ) : (matrixAction (l1Cur n)).Integral :=
  integral_of_generated _ (simple_generated 1 _)

/-- **Every dominant weight is the highest weight of a finite-dimensional irreducible
representation** of `𝔰𝔩_N`, `N ≥ 2`: the vacuum vector of the spectral flow of `L₁(𝔰𝔩_N)` by the
weight is a highest weight vector of this weight, and it generates the representation. -/
theorem exists_irreducible_rep {μ : Fin (n + 2) → ℤ} (hdom : ∀ r s : Fin (n + 2),
    r < s → μ s ≤ μ r) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (ρ :
      sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ E) (e : E),
      FiniteDimensional ℂ E ∧ (repAction ρ).Irreducible ∧ IsHighestVector ρ μ e :=
  Exists.elim (exists_irreducible_of_flow (l1_cartanModel n) (l1_integral n) hdom) fun F hF =>
    Exists.elim hF fun ρ h => Exists.elim h fun e he =>
      ⟨F, inferInstance, inferInstance, ρ, e, he⟩

end VOA.DSSln
