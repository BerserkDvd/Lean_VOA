/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.ConformalWard
import VOA.SphereCorrelators.CorrelatorReconstruction
import VOA.SphereCorrelators.Radical

/-!
# Reconstruction of a conformal vertex superalgebra from its correlation functions

Suppose that a system of correlation functions contains a state `ω` with the operator product
expansions of a stress tensor: the pole of first order with a state `v` gives the derivative of the
correlation functions of `v`, the pole of second order the weight of `v`, and in the expansion of
`ω` with itself the pole of fourth order is `c / 2` and there are no poles of higher order.  Then
the vertex superalgebra on the space of states is conformal, with central charge `c`.  (The pole of
third order in the expansion of `ω` with itself vanishes automatically.)

The expectation value of the system is a vacuum functional on this algebra, and its correlation
functions are the given ones.  Conversely, a vertex superalgebra with a vacuum functional whose
radical vanishes is recovered from its correlation functions up to isomorphism.

## Main declarations

* `ConformalCorrelatorSystem 𝒱` — systems of correlation functions with a stress tensor.
* `ConformalCorrelatorSystem.toSuperNearVOA` — **the conformal vertex superalgebra of the system.**
* `ConformalCorrelatorSystem.toVacuumFunctional` — its vacuum functional.
* `ConformalCorrelatorSystem.sphereCorr_toVacuumFunctional` — **the correlation functions of the
  reconstructed algebra are the given ones.**
* `ConformalCorrelatorSystem.correlatorRadical_toVacuumFunctional` — their radical vanishes.
* `CorrelatorSystem.exists_linearEquiv` — **uniqueness of the reconstruction.**

## References

* M. R. Gaberdiel, P. Goddard, *Axiomatic conformal field theory*, Commun. Math. Phys. 209 (2000),
  549–594.
-/

open Module (End)

namespace VOA

namespace SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {n : ℕ}

/-- **A system of correlation functions with a stress tensor.** -/
structure ConformalCorrelatorSystem (𝒱 : Type u) [AddCommGroup 𝒱] [Module ℂ 𝒱]
    extends CorrelatorSystem 𝒱 where
  /-- The conformal vector. -/
  conformalVector : 𝒱
  conformal_mem : conformalVector ∈ grading 2
  conformal_parity : conformalVector ∈ parity 0
  /-- The central charge. -/
  centralCharge : ℂ
  /-- The pole of first order gives the derivative. -/
  conformal_ope_zero : ∀ {n : ℕ} (v : 𝒱) (w : Fin n → 𝒱),
    corr (n + 1) (Fin.cons (ope conformalVector 0 v) w) =
      pderivRat 0 (corr (n + 1) (Fin.cons v w))
  /-- The pole of second order gives the weight. -/
  conformal_ope_one : ∀ {n : ℕ} {h : ℂ}, ∀ v ∈ grading h, ∀ w : Fin n → 𝒱,
    corr (n + 1) (Fin.cons (ope conformalVector 1 v) w) = h • corr (n + 1) (Fin.cons v w)
  /-- The pole of fourth order in the expansion of the conformal vector with itself. -/
  conformal_ope_three : ∀ {n : ℕ} (w : Fin n → 𝒱),
    corr (n + 1) (Fin.cons (ope conformalVector 3 conformalVector) w) =
      (centralCharge / 2) • shift0 n (corr n w)
  /-- There are no poles of higher order in the expansion of the conformal vector with itself. -/
  conformal_ope_of_four_le : ∀ {n : ℕ} {m : ℤ}, 4 ≤ m → ∀ w : Fin n → 𝒱,
    corr (n + 1) (Fin.cons (ope conformalVector m conformalVector) w) = 0

namespace ConformalCorrelatorSystem

/-- **The correlation functions of a conformal vertex superalgebra** with a vacuum functional that
vanishes on the states of nonzero weight. -/
noncomputable def ofSuperNearVOA {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V)
    (hω : ∀ h ≠ 0, ∀ u ∈ V.grading h, ω u = 0) : ConformalCorrelatorSystem 𝒱 where
  toCorrelatorSystem := CorrelatorSystem.ofSuperNearVOA ω hω
  conformalVector := V.conformalVector
  conformal_mem := V.conformal_mem
  conformal_parity := V.conformal_parity
  centralCharge := V.centralCharge
  conformal_ope_zero v w := by
    have h := sphereCorr_L_neg_one ω (Fin.cons v w) 0
    rwa [Fin.update_cons_zero] at h
  conformal_ope_one v hv w :=
    (congrArg (fun x => sphereCorr ω _ (Fin.cons x w)) (V.L0_eigenvalue hv)).trans
      (MultilinearMap.cons_smul _ _ _ _)
  conformal_ope_three w := by
    refine (congrArg (fun x => sphereCorr ω _ (Fin.cons x w))
      (V.L_conformalVector_of_pos (m := 2) (by norm_num))).trans ?_
    rw [ite_eq_left rfl, MultilinearMap.cons_smul, sphereCorr_cons_vacuum]
    rfl
  conformal_ope_of_four_le {n m} hm w := by
    have h := V.L_conformalVector_of_pos (m := m - 1) (by omega)
    rw [ite_eq_right (by omega), V.L_def, show m - 1 + 1 = m by ring] at h
    exact (sphereCorr ω (n + 1)).map_coord_zero 0 h

/-- The correlation functions of a conformal vertex superalgebra with a Möbius invariant vacuum
functional. -/
noncomputable def ofMobius {V : SuperNearVOA 𝒱} (ω : MobiusVacuumFunctional V) :
    ConformalCorrelatorSystem 𝒱 :=
  ofSuperNearVOA ω.toVacuumFunctional ω.map_of_mem_ne

variable (S : ConformalCorrelatorSystem 𝒱)

/-! ## The Virasoro algebra -/

/-- The conformal vector as an element of the space of states. -/
noncomputable def conformalQ : S.StateSpace := S.mkQ S.conformalVector

theorem conformalQ_mem_gradingQ : S.conformalQ ∈ S.gradingQ 2 :=
  Submodule.mem_map_of_mem S.conformal_mem

theorem conformalQ_mem_parityQ : S.conformalQ ∈ S.parityQ 0 :=
  Submodule.mem_map_of_mem S.conformal_parity

theorem modeQ_zero_conformalQ (a : S.StateSpace) :
    S.modeQ 0 S.conformalQ a = S.modeQ (-2) a (S.mkQ S.vacuum) := by
  obtain ⟨u, rfl⟩ := S.mkQ_surjective a
  exact CorrelatorSystem.ext_corrQ fun n _ w _ =>
    (S.conformal_ope_zero u w).trans (S.corr_cons_ope_vacuum_neg_two u w).symm

theorem modeQ_one_conformalQ {h : ℂ} {a : S.StateSpace} (ha : a ∈ S.gradingQ h) :
    S.modeQ 1 S.conformalQ a = h • a := by
  obtain ⟨u, hu, rfl⟩ := ha
  exact CorrelatorSystem.ext_corrQ fun n _ w _ => by
    rw [map_smul]
    exact S.conformal_ope_one u hu w

private theorem modeQ_three_conformalQ :
    S.modeQ 3 S.conformalQ S.conformalQ = (S.centralCharge / 2) • S.mkQ S.vacuum :=
  CorrelatorSystem.ext_corrQ fun n _ w _ => by
    rw [map_smul, CorrelatorSystem.corrQ_mkQ, S.corr_cons_vacuum]
    exact S.conformal_ope_three w

private theorem modeQ_conformalQ_of_four_le {m : ℤ} (hm : 4 ≤ m) :
    S.modeQ m S.conformalQ S.conformalQ = 0 :=
  CorrelatorSystem.ext_corrQ fun _ _ w _ =>
    (S.conformal_ope_of_four_le hm w).trans (map_zero (S.corrQ w)).symm

/-- The commutator of the modes of the conformal vector, up to the pole of third order. -/
private theorem commutator_conformalQ (m k : ℤ) :
    S.modeQ (m + 1) S.conformalQ * S.modeQ (k + 1) S.conformalQ -
        S.modeQ (k + 1) S.conformalQ * S.modeQ (m + 1) S.conformalQ =
      ((m : ℂ) - k) • S.modeQ (m + k + 1) S.conformalQ +
        ((m + 1) * m / 2 : ℂ) • S.modeQ (m + k) (S.modeQ 2 S.conformalQ S.conformalQ) +
        if m + k = 0 then (((m : ℂ) ^ 3 - m) / 12 * S.centralCharge) • 1 else 0 := by
  have h := S.modeQ_commutator S.conformalQ_mem_parityQ S.conformalQ_mem_parityQ (N := 4)
    (fun i hi => S.modeQ_conformalQ_of_four_le (by omega)) (m + 1) (k + 1)
  rw [koszul_zero_left, one_smul] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, sub_zero]
  rw [S.modeQ_zero_conformalQ, S.modeQ_translation,
    S.modeQ_one_conformalQ S.conformalQ_mem_gradingQ, S.modeQ_three_conformalQ, map_smul,
    map_smul, S.modeQ_vacuum,
    show m + 1 + (k + 1) - 1 = m + k + 1 by ring, show m + 1 + (k + 1) - 2 = m + k by ring]
  simp only [gBinom, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  by_cases hmk : m + k = 0
  · rw [ite_eq_left (by omega), ite_eq_left hmk]
    push_cast
    module
  · rw [ite_eq_right (by omega), ite_eq_right hmk]
    push_cast
    module

/-- The pole of third order in the expansion of the conformal vector with itself vanishes, since
the commutator is antisymmetric. -/
private theorem modeQ_two_conformalQ : S.modeQ 2 S.conformalQ S.conformalQ = 0 := by
  have key (s : ℤ) : S.modeQ s (S.modeQ 2 S.conformalQ S.conformalQ) = 0 := by
    have h₁ := S.commutator_conformalQ (s + 2) (-2)
    have h₂ := S.commutator_conformalQ (-2) (s + 2)
    rw [show s + 2 + -2 = s by ring] at h₁
    rw [show -2 + (s + 2) = s by ring] at h₂
    have hs : ((s : ℂ) ^ 2 + 5 * s + 8) / 2 ≠ 0 := by
      have h : (s ^ 2 + 5 * s + 8 : ℤ) ≠ 0 := by nlinarith [sq_nonneg (2 * s + 5)]
      exact div_ne_zero (by exact_mod_cast h) two_ne_zero
    refine (smul_eq_zero.mp ?_).resolve_left hs
    by_cases hs₀ : s = 0
    · rw [ite_eq_left hs₀] at h₁ h₂
      push_cast [hs₀] at h₁ h₂ ⊢
      linear_combination (norm := module) -h₁ - h₂
    · rw [ite_eq_right hs₀] at h₁ h₂
      push_cast at h₁ h₂
      linear_combination (norm := module) -h₁ - h₂
  rw [← S.modeQ_neg_one_vacuum (S.modeQ 2 S.conformalQ S.conformalQ), key, LinearMap.zero_apply]

/-- **The conformal vertex superalgebra of a system of correlation functions with a stress
tensor.** -/
noncomputable def toSuperNearVOA : SuperNearVOA S.StateSpace where
  toSuperVertexAlgebra := S.toSuperVertexAlgebra
  conformalVector := S.conformalQ
  conformal_mem := S.conformalQ_mem_gradingQ
  conformal_parity := S.conformalQ_mem_parityQ
  centralCharge := S.centralCharge
  virasoro m k := by
    change ⁅mode (S.YQ S.conformalQ) (m + 1), mode (S.YQ S.conformalQ) (k + 1)⁆ =
      ((m : ℂ) - k) • mode (S.YQ S.conformalQ) (m + k + 1) + _
    rw [S.mode_YQ, S.mode_YQ, S.mode_YQ, LieRing.of_associative_ring_bracket,
      S.commutator_conformalQ, S.modeQ_two_conformalQ, map_zero, smul_zero, add_zero]
  L0_grading a ha := (S.toSuperVertexAlgebra_smul _ 1 a).trans (S.modeQ_one_conformalQ ha)
  translation a := by
    rw [← S.toSuperVertexAlgebra_Y_T a]
    refine congrArg S.YQ ?_
    exact (S.toSuperVertexAlgebra_smul _ 0 a).trans <| (S.modeQ_zero_conformalQ a).trans
      (S.toSuperVertexAlgebra_smul a (-2) _).symm

@[simp]
theorem toSuperNearVOA_smul_mkQ (u : 𝒱) (m : ℤ) (x : 𝒱) :
    S.toSuperNearVOA.smul (S.mkQ u) m (S.mkQ x) = S.mkQ (S.ope u m x) :=
  S.toSuperVertexAlgebra_smul_mkQ u m x

/-! ## The correlation functions of the reconstructed algebra -/

/-- **The vacuum functional of the reconstructed algebra.** -/
noncomputable def toVacuumFunctional : VacuumFunctional S.toSuperNearVOA where
  toLinearMap := S.vacValQ
  map_vacuum := S.vacVal_vacuum
  map_odd := by
    rintro _ ⟨u, hu, rfl⟩
    exact S.vacVal_odd u hu
  map_smul_neg a ha k hk b := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective a
    obtain ⟨x, rfl⟩ := S.mkQ_surjective b
    rw [toSuperNearVOA_smul_mkQ, CorrelatorSystem.vacValQ_mkQ, S.vacVal_ope_of_neg u x hk,
      show S.vacVal u = 0 from ha, zero_mul, ite_self]

@[simp]
theorem toVacuumFunctional_mkQ (x : 𝒱) : S.toVacuumFunctional (S.mkQ x) = S.vacVal x := rfl

/-- If the expectation values of the states `ω₍₂₎ x = L₁ x` vanish, the vacuum functional is Möbius
invariant. -/
noncomputable def toMobiusVacuumFunctional
    (hL : ∀ x : 𝒱, S.vacVal (S.ope S.conformalVector 2 x) = 0) :
    MobiusVacuumFunctional S.toSuperNearVOA where
  toVacuumFunctional := S.toVacuumFunctional
  map_L1 a := by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective a
    exact (congrArg S.vacValQ (S.toSuperNearVOA_smul_mkQ _ 2 x)).trans (hL x)

/-- **The correlation functions of the reconstructed algebra are the given ones.** -/
theorem sphereCorr_toVacuumFunctional (n : ℕ) (v : Fin n → 𝒱) :
    sphereCorr S.toVacuumFunctional n (S.mkQ ∘ v) = S.corr n v := by
  induction n with
  | zero => rw [sphereCorr_zero, S.corr_zero]
  | succ n ih =>
    suffices h : (sphereCorr S.toVacuumFunctional (n + 1)).compLinearMap (fun _ => S.mkQ) =
        S.corr (n + 1) from DFunLike.congr_fun h v
    -- For homogeneous states both functions satisfy the same recursion.
    refine S.toParityGrading.multilinearMap_ext fun q v hv => ?_
    obtain ⟨u, w, rfl⟩ : ∃ u w, v = Fin.cons u w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have hu : u ∈ S.parity (q 0) := hv 0
    have hw (i : Fin n) : w i ∈ S.parity (q i.succ) := hv i.succ
    obtain ⟨N, hN⟩ := S.exists_forall_ope_eq_zero u w
    refine (sphereCorr_eq_polarSum S.toVacuumFunctional (v := S.mkQ ∘ Fin.cons u w) (p := q 0)
      (Submodule.mem_map_of_mem hu) (N := N) fun j m hm =>
        (S.toSuperNearVOA_smul_mkQ u m (w j)).trans (by rw [hN j m hm, map_zero])).trans ?_
    rw [S.corr_eq_polarSum hu hw hN]
    refine congrArg₂ (polarSum N) (congrArg _ (ih w)) (funext fun j => funext fun m => ?_)
    refine (map_modeAt_homog S.toSuperNearVOA _ (q 0) (S.mkQ u) j m
      (r := fun i => q i.succ) (w := S.mkQ ∘ w) fun i => Submodule.mem_map_of_mem (hw i)).trans ?_
    rw [S.toParityGrading.map_actAt_homog _ _ _ j hw, ← ih]
    refine congrArg (_ • sphereCorr S.toVacuumFunctional n ·) ?_
    rw [Function.comp_update]
    exact congrArg (Function.update _ j) (S.toSuperNearVOA_smul_mkQ u m (w j))

/-- **The radical of the reconstructed algebra vanishes.** -/
theorem correlatorRadical_toVacuumFunctional : correlatorRadical S.toVacuumFunctional = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun a ha => ?_
  obtain ⟨u, rfl⟩ := S.mkQ_surjective a
  refine S.mkQ_eq_zero_iff.mpr fun n w => ?_
  rw [← S.sphereCorr_toVacuumFunctional, Fin.comp_cons]
  exact ha n (S.mkQ ∘ w)

end ConformalCorrelatorSystem

/-! ## Uniqueness -/

namespace CorrelatorSystem

/-- **Uniqueness of the reconstruction.**  Let `V` be a conformal vertex superalgebra with a vacuum
functional whose radical vanishes, and let `f` be a surjective map onto `V` such that the
correlation functions of the states `f v` are those of the system `S`.  Then `f` induces an
isomorphism from the vertex superalgebra of `S` to `V`. -/
theorem exists_linearEquiv (S : CorrelatorSystem 𝒱) {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℂ 𝒲]
    {V : SuperNearVOA 𝒲} {ω : VacuumFunctional V} (hω : correlatorRadical ω = ⊥) {f : 𝒱 → 𝒲}
    (hf : Function.Surjective f)
    (h : ∀ (n : ℕ) (v : Fin n → 𝒱), sphereCorr ω n (f ∘ v) = S.corr n v) :
    ∃ e : S.StateSpace ≃ₗ[ℂ] 𝒲, (∀ x, e (S.mkQ x) = f x) ∧
      e S.toSuperVertexAlgebra.vacuum = V.vacuum ∧
      ∀ a m b, e (S.toSuperVertexAlgebra.smul a m b) = V.smul (e a) m (e b) := by
  have hcons (x : 𝒱) (n : ℕ) (w : Fin n → 𝒱) :
      sphereCorr ω (n + 1) (Fin.cons (f x) (f ∘ w)) = S.corr (n + 1) (Fin.cons x w) := by
    rw [← Fin.comp_cons, h]
  have heq {y z : 𝒲} (hyz : ∀ (n : ℕ) (w : Fin n → 𝒱),
      sphereCorr ω (n + 1) (Fin.cons y (f ∘ w)) = sphereCorr ω (n + 1) (Fin.cons z (f ∘ w))) :
      y = z :=
    eq_of_sphereCorr_cons_eq hω fun n w => by
      obtain ⟨w, rfl⟩ := hf.comp_left w
      exact hyz n w
  let g : 𝒱 →ₗ[ℂ] 𝒲 :=
    { toFun := f
      map_add' x y := heq fun n w => by
        rw [hcons, MultilinearMap.cons_add, MultilinearMap.cons_add, hcons, hcons]
      map_smul' c x := heq fun n w => by
        rw [hcons, MultilinearMap.cons_smul, RingHom.id_apply, MultilinearMap.cons_smul, hcons] }
  have hg (u : 𝒱) (m : ℤ) (x : 𝒱) : g (S.ope u m x) = V.smul (g u) m (g x) :=
    heq fun n w => (hcons _ n w).trans <| by
      rw [← S.ope_corr, ← sphereCorr_laurentSlot_zero, ← h, Fin.comp_cons, Fin.comp_cons]
      rfl
  have hvac : g S.vacuum = V.vacuum := heq fun n w => (hcons _ n w).trans <| by
    rw [S.corr_cons_vacuum, sphereCorr_cons_vacuum, h]
  have hker : S.radical = LinearMap.ker g := by
    ext x
    refine ⟨fun hx => heq fun n w => ?_, fun hx n w => ?_⟩
    · exact ((hcons x n w).trans (hx n w)).trans ((sphereCorr ω (n + 1)).map_coord_zero 0 rfl).symm
    · rw [← hcons]
      exact (sphereCorr ω (n + 1)).map_coord_zero 0 hx
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hf), fun x => rfl,
    hvac, fun a m b => ?_⟩
  obtain ⟨u, rfl⟩ := S.mkQ_surjective a
  obtain ⟨x, rfl⟩ := S.mkQ_surjective b
  rw [S.toSuperVertexAlgebra_smul_mkQ]
  exact hg u m x

/-- **A conformal vertex superalgebra with a vacuum functional whose radical vanishes is determined
by its correlation functions**: it is isomorphic to the vertex superalgebra that is reconstructed
from them. -/
theorem exists_linearEquiv_ofSuperNearVOA {V : SuperNearVOA 𝒱} {ω : VacuumFunctional V}
    (hω : ∀ h ≠ 0, ∀ u ∈ V.grading h, ω u = 0) (hrad : correlatorRadical ω = ⊥) :
    ∃ e : (ofSuperNearVOA ω hω).StateSpace ≃ₗ[ℂ] 𝒱, (∀ x, e ((ofSuperNearVOA ω hω).mkQ x) = x) ∧
      e (ofSuperNearVOA ω hω).toSuperVertexAlgebra.vacuum = V.vacuum ∧
      ∀ a m b, e ((ofSuperNearVOA ω hω).toSuperVertexAlgebra.smul a m b) = V.smul (e a) m (e b) :=
  exists_linearEquiv _ hrad (f := id) Function.surjective_id fun _ _ => rfl

end CorrelatorSystem

end SphereCorrelators

end VOA
