/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.MomentQuotient
import VOA.SphereCorrelators.Functoriality

/-!
# Correlation functions of generators

The vacuum moments of a family of states (`VacuumMoments.moment`) are the vacuum expectation values
of products of their modes, hence the coefficients of the expansions of their correlation functions
in the region `|z₀| > |z₁| > ⋯`.  The reconstruction of a simple vertex operator algebra from the
vacuum moments of its generators therefore becomes a statement about rational functions: the
correlation functions of the generators determine it.  For an algebra that is not simple they
determine the simple quotient.

## Main declarations

* `radialCoeff_sphereCorr_eq_moment` — vacuum moments are coefficients of correlation functions.
* `moment_eq_iff_sphereCorr_eq` — two families have the same vacuum moments exactly when they have
  the same correlation functions.
* `sphereCorr_maxQuotient` — **an algebra and its simple quotient have the same correlation
  functions**; more generally `sphereCorr_ofVOA_map` applies to homomorphisms that preserve the
  weights.
* `existsUnique_linearEquiv_of_sphereCorr_eq` — **a simple vertex operator algebra is determined by
  the correlation functions of its generators**, up to unique isomorphism.
* `existsUnique_linearEquiv_maxQuotient_of_sphereCorr_eq` — in general the correlation functions of
  the generators determine the simple quotient.
-/

namespace VOA.SphereCorrelators

variable {ι V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {W : VertexOperatorAlgebra V} {T : VertexOperatorAlgebra U} {g : ι → V} {f : ι → U} {n : ℕ}

/-- The products of modes used for vacuum moments and for correlation functions agree. -/
theorem act_ofFn_vacuum (W : VertexOperatorAlgebra V) (g : ι → V) (a : Fin n → ι) (k : Fin n → ℤ) :
    VacuumMoments.act W g (List.ofFn fun i => (a i, k i)) W.vacuum =
      modeWord W.toSuper.toSuperNearVOA (fun i => g (a i)) k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, VacuumMoments.act_cons, modeWord_succ]
    exact congrArg _ (ih (Fin.tail a) (Fin.tail k))

/-- The coefficients of the vacuum used for vacuum moments and for correlation functions agree. -/
theorem bra_eq_ofVOA (W : VertexOperatorAlgebra V) (hne : W.vacuum ≠ 0) (x : V) :
    VacuumMoments.bra W hne x = VacuumFunctional.ofVOA W hne x :=
  (RigidBridge.vacCoeff_eq_iff hne _ _).mpr (grade0_eq_vacCoord_smul W hne x)

theorem moment_ofFn (W : VertexOperatorAlgebra V) (g : ι → V) (hne : W.vacuum ≠ 0)
    (a : Fin n → ι) (k : Fin n → ℤ) :
    VacuumMoments.moment W g hne (List.ofFn fun i => (a i, k i)) =
      VacuumFunctional.ofVOA W hne (modeWord W.toSuper.toSuperNearVOA (fun i => g (a i)) k) := by
  rw [VacuumMoments.moment_eq, act_ofFn_vacuum, bra_eq_ofVOA]

/-- **Vacuum moments are the coefficients of the correlation functions** in the region
`|z₀| > |z₁| > ⋯`. -/
theorem radialCoeff_sphereCorr_eq_moment (W : VertexOperatorAlgebra V) (g : ι → V)
    (hne : W.vacuum ≠ 0) (a : Fin n → ι) (k : Fin n → ℤ) :
    radialCoeff n k (sphereCorr (VacuumFunctional.ofVOA W hne) n fun i => g (a i)) =
      VacuumMoments.moment W g hne (List.ofFn fun i => (a i, k i)) := by
  rw [radialCoeff_sphereCorr, moment_ofFn]

/-- Two families of states have the same vacuum moments exactly when they have the same correlation
functions. -/
theorem moment_eq_iff_sphereCorr_eq (hW : W.vacuum ≠ 0) (hT : T.vacuum ≠ 0) :
    (∀ w, VacuumMoments.moment W g hW w = VacuumMoments.moment T f hT w) ↔
      ∀ (n : ℕ) (a : Fin n → ι), sphereCorr (VacuumFunctional.ofVOA W hW) n (fun i => g (a i)) =
        sphereCorr (VacuumFunctional.ofVOA T hT) n fun i => f (a i) := by
  refine ⟨fun h n a => sphereCorr_eq_iff.mpr fun k => ?_, fun h w => ?_⟩
  · rw [← moment_ofFn, ← moment_ofFn, h]
  · obtain ⟨n, a, k, rfl⟩ : ∃ (n : ℕ) (a : Fin n → ι) (k : Fin n → ℤ),
        w = List.ofFn fun i => (a i, k i) :=
      ⟨w.length, fun i => (w.get i).1, fun i => (w.get i).2, (List.ofFn_get w).symm⟩
    rw [moment_ofFn, moment_ofFn, sphereCorr_eq_iff.mp (h n a)]

/-- A homomorphism of vertex operator algebras that preserves the weights preserves the correlation
functions. -/
theorem sphereCorr_ofVOA_map {φ : V →ₗ[ℂ] U} (hW : W.vacuum ≠ 0) (hT : T.vacuum ≠ 0)
    (hφ : IsVOAHom W T φ) (hgr : ∀ m : ℤ, ∀ x ∈ W.grading m, φ x ∈ T.grading m) (v : Fin n → V) :
    sphereCorr (VacuumFunctional.ofVOA T hT) n (φ ∘ v) =
      sphereCorr (VacuumFunctional.ofVOA W hW) n v :=
  sphereCorr_map _ _ _ hφ.map_vacuum hφ.map_smul (fun x => by
    rw [← bra_eq_ofVOA, ← bra_eq_ofVOA, VacuumMoments.bra_map W hW hT hφ.map_vacuum hgr]) v

/-- **A vertex operator algebra and its simple quotient have the same correlation functions.** -/
theorem sphereCorr_maxQuotient (hW : W.vacuum ≠ 0) (v : Fin n → V) :
    sphereCorr (VacuumFunctional.ofVOA (QuotVOA.maxQuotientVOA W)
      (QuotVOA.isSimple_maxQuotientVOA' W hW).vacuum_ne_zero) n
        ((QuotVOA.maxGradedIdeal W).mkQ ∘ v) = sphereCorr (VacuumFunctional.ofVOA W hW) n v :=
  sphereCorr_ofVOA_map hW _ (isVOAHom_mkQ_max W) (fun _ _ h => Submodule.mem_map_of_mem h) v

/-- **A simple vertex operator algebra is determined by the correlation functions of its
generators**: if two simple vertex operator algebras are generated by families with the same
correlation functions, there is a unique isomorphism between them that matches the generators. -/
theorem existsUnique_linearEquiv_of_sphereCorr_eq (hg : VacuumMoments.Cyclic W g)
    (hf : VacuumMoments.Cyclic T f) (hW : W.IsSimple) (hT : T.IsSimple)
    (h : ∀ (n : ℕ) (a : Fin n → ι),
      sphereCorr (VacuumFunctional.ofVOA W hW.vacuum_ne_zero) n (fun i => g (a i)) =
        sphereCorr (VacuumFunctional.ofVOA T hT.vacuum_ne_zero) n fun i => f (a i)) :
    ∃! e : V ≃ₗ[ℂ] U, IsVOAHom W T e.toLinearMap ∧ ∀ i, e (g i) = f i :=
  VacuumMoments.reconstruct hg hf hW hT ((moment_eq_iff_sphereCorr_eq _ _).mpr h)

/-- The correlation functions of generators determine the simple quotient of a vertex operator
algebra. -/
theorem existsUnique_linearEquiv_maxQuotient_of_sphereCorr_eq (hg : VacuumMoments.Cyclic W g)
    (hf : VacuumMoments.Cyclic T f) (hW : W.vacuum ≠ 0) (hT : T.vacuum ≠ 0)
    (h : ∀ (n : ℕ) (a : Fin n → ι),
      sphereCorr (VacuumFunctional.ofVOA W hW) n (fun i => g (a i)) =
        sphereCorr (VacuumFunctional.ofVOA T hT) n fun i => f (a i)) :
    ∃! e : (V ⧸ QuotVOA.maxGradedIdeal W) ≃ₗ[ℂ] (U ⧸ QuotVOA.maxGradedIdeal T),
      IsVOAHom (QuotVOA.maxQuotientVOA W) (QuotVOA.maxQuotientVOA T) e.toLinearMap ∧
        ∀ i, e ((QuotVOA.maxGradedIdeal W).mkQ (g i)) = (QuotVOA.maxGradedIdeal T).mkQ (f i) :=
  VacuumMoments.reconstruct_quotients hW hT hg.quotient hf.quotient
    ((moment_eq_iff_sphereCorr_eq _ _).mpr h)

end VOA.SphereCorrelators
