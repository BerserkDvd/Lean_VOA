/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.HeisenbergReconstruction
import VOA.Gauging.GaugedBetaGamma
import VOA.Gauging.NearVOA

/-!
# Abelian gauge algebras

The Killing form of an abelian Lie algebra vanishes, so symplectic bosons alone can be gauged only
if the trace form of the charges is zero. Here the level is cancelled by a Heisenberg algebra.

Let `𝔤` be abelian and let `N` beta-gamma systems have charges given by a linear map
`q : 𝔤 → ℂ^N`. Their currents have level `-∑ᵢ qᵢ(x) qᵢ(y)`. The Heisenberg algebra of rank `N` at
level one carries the currents `∑ᵢ qᵢ(x) hᵢ`, whose level is the opposite.

## Main definitions and results

* `chargeRep`: the diagonal representation with charges `q`.
* `heisenbergCurrents`: the currents of the Heisenberg algebra.
* `abelianCurrents`: the total currents, of level zero. They do not vanish unless all charges do,
  by `abelianCurrents_K_ne_zero`.
* `abelian_Q_ne_zero`: the BRST charge is nonzero unless all charges vanish.
* `abelian_weight_zero`: in relative BRST cohomology the vacuum is nonzero and spans weight zero.
* `abelianNearVOA`: the conformal structure, of central charge `-2 dim 𝔤` for every choice of
  charges, by `abelianNearVOA_centralCharge`.
-/

namespace VOA.AffineGeneral.Gauging

open HeisenbergN
open Module (End finrank)
open RelativeEnergy (GhostPower)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Charges -/

section Charges

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [IsLieAbelian 𝔤] {N : ℕ}

/-- The diagonal representation of an abelian Lie algebra with charges `q`. The product on `ℂ^N` is
taken componentwise. -/
def chargeRep (q : 𝔤 →ₗ[ℂ] (Fin N → ℂ)) : 𝔤 →ₗ⁅ℂ⁆ End ℂ (Fin N → ℂ) where
  __ := (Algebra.lmul ℂ (Fin N → ℂ)).toLinearMap ∘ₗ q
  map_lie' {x y} := by
    change Algebra.lmul ℂ (Fin N → ℂ) (q ⁅x, y⁆) = Algebra.lmul ℂ (Fin N → ℂ) (q x) *
      Algebra.lmul ℂ (Fin N → ℂ) (q y) - Algebra.lmul ℂ (Fin N → ℂ) (q y) *
        Algebra.lmul ℂ (Fin N → ℂ) (q x)
    rw [trivial_lie_zero, map_zero, map_zero, ← map_mul (Algebra.lmul ℂ (Fin N → ℂ)),
      ← map_mul (Algebra.lmul ℂ (Fin N → ℂ)), mul_comm (q x), sub_self]

@[simp] theorem chargeRep_apply (q : 𝔤 →ₗ[ℂ] (Fin N → ℂ)) (x : 𝔤) (u : Fin N → ℂ) :
    chargeRep q x u = q x * u := rfl

theorem traceForm_chargeRep (q : 𝔤 →ₗ[ℂ] (Fin N → ℂ)) (x y : 𝔤) :
    traceForm (chargeRep q) x y = ∑ i, q x i * q y i := by
  rw [traceForm_apply, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin N)), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    Module.End.mul_apply, chargeRep_apply, chargeRep_apply, Pi.mul_apply, Pi.mul_apply,
    Pi.single_eq_same, mul_one]

end Charges

/-! ### The Heisenberg algebra as matter -/

section Heisenberg

/-- The Heisenberg algebra of rank `N` at level one. -/
def heisenbergMatter (N : ℕ) : SuperNearVOA (FockN N) :=
  (heisenbergNVOA N 1 one_ne_zero).toSuper.toSuperNearVOA

/-- The same algebra with the data used by the gauging construction. -/
def heisenbergSpace (N : ℕ) : Space (FockN N) :=
  .ofNearVOA (heisenbergMatter N) (heisenbergNVOA N 1 one_ne_zero).positiveEnergy

variable {N : ℕ}

private theorem products (i j : Fin N) (n : ℤ) (hn : 0 ≤ n) :
    mode ((heisenbergSpace N).va.Y (HeisenbergCoset.J 1 i)) n (HeisenbergCoset.J 1 j) =
      (if i = j ∧ n = 1 then (1 : ℂ) else 0) • (heisenbergSpace N).va.vacuum := by
  have h := LinearMap.congr_fun (oscN_comm N 1 i j n (-1)) (vacuumN N)
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, oscN_vacuum N 1 i n hn,
    map_zero, sub_zero, LinearMap.smul_apply, LinearMap.id_apply] at h
  change mode ((heisenbergNVOA N 1 one_ne_zero).Y (HeisenbergCoset.J 1 i)) n
    (oscN N 1 j (-1) (vacuumN N)) = _ • vacuumN N
  rw [HeisenbergCoset.mode_current, h]
  congr 1
  by_cases hij : i = j ∧ n = 1
  · rw [ite_eq_left hij, ite_eq_left ⟨hij.1, by omega⟩, hij.2]
    norm_num
  · rw [ite_eq_right hij, ite_eq_right fun h => hij ⟨h.1, by omega⟩]

private theorem weight_one (i : Fin N) :
    HeisenbergCoset.J 1 i ∈ (heisenbergSpace N).va.grading 1 := by
  rw [← Int.cast_one (R := ℂ)]
  exact (PreVertexAlgebra.gradingC_intCast (heisVAN N 1 one_ne_zero) 1).ge
    (HeisenbergCoset.current_weight one_ne_zero i)

private theorem primary_current (i : Fin N) :
    mode ((heisenbergSpace N).va.Y (heisenbergMatter N).conformalVector) 2
      (HeisenbergCoset.J 1 i) = 0 := by
  have h := LvirN_oscN N 1 one_ne_zero i 1 (-1) (vacuumN N)
  rw [LvirN_vacuum N 1 (by norm_num), map_zero, add_zero, oscN_vacuum N 1 i (1 + -1) le_rfl,
    smul_zero, LvirN_eq_mode_YN_omega] at h
  exact h

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [IsLieAbelian 𝔤] (q : 𝔤 →ₗ[ℂ] (Fin N → ℂ))

private theorem sum_products (a b : Fin N → ℂ) (n : ℤ) (hn : 0 ≤ n) :
    mode ((heisenbergSpace N).va.Y (∑ i, a i • HeisenbergCoset.J 1 i)) n
      (∑ i, b i • HeisenbergCoset.J 1 i) =
        (if n = 1 then ∑ i, a i * b i else 0) • (heisenbergSpace N).va.vacuum := by
  have h (i j : Fin N) : mode ((heisenbergSpace N).va.Y (a i • HeisenbergCoset.J 1 i)) n
      (b j • HeisenbergCoset.J 1 j) =
        (if i = j ∧ n = 1 then a i * b j else 0) • (heisenbergSpace N).va.vacuum := by
    rw [map_smul, map_smul, mode_smul, LinearMap.smul_apply, products i j n hn, smul_smul,
      smul_smul]
    congr 1
    split_ifs
    · rw [mul_one, mul_comm]
    · rw [mul_zero]
  rw [ComplexFermion.Family.mode_sum]
  refine (Finset.sum_congr rfl fun i _ => (map_sum _ _ _).trans
    (Finset.sum_congr rfl fun j _ => h i j)).trans ?_
  simp only [← Finset.sum_smul]
  congr 1
  by_cases hn : n = 1
  · simp [hn]
  · simp [hn]

/-- The currents `∑ᵢ qᵢ(x) hᵢ` of the Heisenberg algebra. -/
def heisenbergCurrents : Currents (heisenbergSpace N).va (traceForm (chargeRep q)) where
  K := Fintype.linearCombination ℂ (HeisenbergCoset.J 1) ∘ₗ q
  even _ := DSMor.mem_parity_zero_toSuper (heisVAN N 1 one_ne_zero) _
  weight x := by
    change ∑ i, q x i • HeisenbergCoset.J 1 i ∈ _
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (weight_one i)
  simple x y := by
    rw [trivial_lie_zero, map_zero]
    exact (sum_products (q x) (q y) 0 le_rfl).trans (by rw [ite_eq_right zero_ne_one, zero_smul])
  double x y := by
    rw [traceForm_chargeRep]
    exact (sum_products (q x) (q y) 1 zero_le_one).trans (by rw [ite_eq_left rfl])

theorem heisenbergCurrents_K (x : 𝔤) :
    (heisenbergCurrents q).K x = ∑ i, q x i • HeisenbergCoset.J 1 i := rfl

theorem heisenbergCurrents_primary (x : 𝔤) :
    mode ((heisenbergSpace N).va.Y (heisenbergMatter N).conformalVector) 2
      ((heisenbergCurrents q).K x) = 0 := by
  rw [heisenbergCurrents_K, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, primary_current, smul_zero]

end Heisenberg

/-! ### Gauging -/

section Gauging

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [IsLieAbelian 𝔤] {N : ℕ}
  (q : 𝔤 →ₗ[ℂ] (Fin N → ℂ)) (A : SymplecticBosonAlgebra (cotangentForm (Fin N → ℂ)))

theorem abelian_anomaly : traceForm (cotangentRep (chargeRep q)) =
    (2 : ℂ) • (killingForm ℂ 𝔤 + traceForm (chargeRep q)) := by
  rw [traceForm_cotangentRep, killingForm, LieModule.traceForm_eq_zero_of_isTrivial, zero_add]

/-- **Abelian gauging.** The currents of `N` beta-gamma systems with charges `q`, together with
those of the Heisenberg algebra of rank `N`. The total level is zero. -/
def abelianCurrents : Currents (A.algebra.tensor (heisenbergSpace N)).va (-killingForm ℂ 𝔤) :=
  A.couple nondegenerate_cotangentForm (preserves_cotangentForm (chargeRep q))
    (heisenbergCurrents q) (abelian_anomaly q)

/-- The currents do not vanish unless all charges vanish. -/
theorem abelianCurrents_K_ne_zero {x : 𝔤} (hx : q x ≠ 0) : (abelianCurrents q A).K x ≠ 0 :=
  A.couple_K_ne_zero nondegenerate_cotangentForm (preserves_cotangentForm (chargeRep q))
    (heisenbergCurrents q) (abelian_anomaly q) (one_ne_zero (α := FockN N)) (x := x) fun h =>
      hx (by
        have := congrArg Prod.fst (LinearMap.congr_fun h ((1 : Fin N → ℂ), 0))
        exact (mul_one _).symm.trans this)

variable {n : ℕ} (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n)

/-- The BRST charge is not zero unless all charges vanish. -/
theorem abelian_Q_ne_zero {x : 𝔤} (hx : q x ≠ 0) :
    ((abelianCurrents q A).standardGauge e P).Q ≠ 0 :=
  (abelianCurrents q A).standardGauge_Q_ne_zero e P (abelianCurrents_K_ne_zero q A hx)

/-- The vacuum of relative BRST cohomology is nonzero and spans weight zero. -/
theorem abelian_weight_zero :
    ((abelianCurrents q A).standardGauge e P).cohomology.vacuum ≠ 0 ∧
      ((abelianCurrents q A).standardGauge e P).cohomology.grading 0 =
        Submodule.span ℂ {((abelianCurrents q A).standardGauge e P).cohomology.vacuum} :=
  A.couple_weight_zero nondegenerate_cotangentForm (preserves_cotangentForm (chargeRep q))
    (heisenbergCurrents q) (abelian_anomaly q) e P
    (heisenbergNVOA N 1 one_ne_zero).toSuper.vacuum_grade.le (one_ne_zero (α := FockN N))

/-- The conformal structure of relative BRST cohomology. -/
def abelianNearVOA :
    SuperNearVOA ((abelianCurrents q A).standardGauge e P).relativeComplex.Coh :=
  A.coupleNearVOA nondegenerate_cotangentForm (preserves_cotangentForm (chargeRep q))
    (heisenbergCurrents q) (abelian_anomaly q) e P (.ofNearVOA (heisenbergMatter N) _)
    (heisenbergCurrents_primary q) .of_abelian

/-- The central charge does not depend on the charges. -/
theorem abelianNearVOA_centralCharge :
    (abelianNearVOA q A e P).centralCharge = -2 * finrank ℂ 𝔤 := by
  refine (A.coupleNearVOA_centralCharge nondegenerate_cotangentForm
    (preserves_cotangentForm (chargeRep q)) (heisenbergCurrents q) (abelian_anomaly q) e P
    (.ofNearVOA (heisenbergMatter N) _) (heisenbergCurrents_primary q) .of_abelian).trans ?_
  change (N : ℂ) - _ - _ = _
  rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]
  push_cast
  ring

end Gauging

end
end VOA.AffineGeneral.Gauging
