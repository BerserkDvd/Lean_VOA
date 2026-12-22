/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.Permutation
import VOA.SphereCorrelators.WardIdentities

/-!
# Conformal Ward identities

The mode `L₋₁` of the conformal vector acts on an insertion as the derivative with respect to its
position.  With the Ward identities of the modes `L₋₁`, `L₀` and `L₁`, this gives the invariance of
correlation functions under infinitesimal Möbius transformations:

  `∑_i ∂_i ⟨w₀(z₀) ⋯⟩ = 0`,
  `∑_i (z_i ∂_i + h_i) ⟨w₀(z₀) ⋯⟩ = 0`,
  `∑_i (z_i² ∂_i + 2 h_i z_i) ⟨w₀(z₀) ⋯⟩ = 0`

for insertions `w_i` of weights `h_i`, annihilated by `L₁` in the last case.  The first identity
holds for every vacuum functional.  The second one needs a functional that vanishes on the states of
nonzero weight, and the third one a Möbius-invariant functional.  An insertion of the conformal
vector itself gives the conformal Ward identity

  `⟨T(z) w₀(z₀) ⋯⟩ = ∑_j (h_j (z - z_j)^(-2) + (z - z_j)^(-1) ∂_j) ⟨w₀(z₀) ⋯⟩`

for Virasoro primary states `w_j`, if the conformal vector has no expectation value.

## Main declarations

* `sphereCorr_L_neg_one` — **translation covariance**: `L₋₁` acts as a derivative.
* `sphereCorr_sum_pderiv` — translation invariance.
* `sphereCorr_dilation`, `sphereCorr_dilation_homog` — the Ward identity of `L₀`, for arbitrary and
  for homogeneous insertions.
* `sphereCorr_specialConformal`, `sphereCorr_specialConformal_quasiPrimary` — the Ward identity of
  `L₁`, for arbitrary and for quasi-primary insertions.
* `sphereCorr_conformalVector`, `sphereCorr_conformalVector_primary` — **insertion of the conformal
  vector**, for arbitrary and for Virasoro primary states.

## References

* A. Belavin, A. Polyakov, A. Zamolodchikov, *Infinite conformal symmetry in two-dimensional
  quantum field theory*, Nucl. Phys. B241 (1984).
-/

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱} {n : ℕ}

/-! ## Translation covariance -/

private theorem L_mem_parity (m : ℤ) (p : ZMod 2) (x : 𝒱) (hx : x ∈ V.parity p) :
    V.L m x ∈ V.parity (0 + p) :=
  V.smul_mem_parity V.conformal_parity hx (m + 1)

/-- Translation covariance for the first insertion. -/
private theorem sphereCorr_cons_L_neg_one (ω : VacuumFunctional V) {p : ZMod 2} {u : 𝒱}
    (hu : u ∈ V.parity p) (w : Fin n → 𝒱) :
    sphereCorr ω (n + 1) (Fin.cons (V.L (-1) u) w) =
      pderivRat 0 (sphereCorr ω (n + 1) (Fin.cons u w)) := by
  obtain ⟨N, hN⟩ := exists_forall_smul_eq_zero V u w
  -- `(L₋₁ u)₍ₘ₊₁₎ = -(m + 1) u₍ₘ₎`
  have hmode : ∀ (m : ℕ) (x : 𝒱), V.smul (V.L (-1) u) ((m + 1 : ℕ) : ℤ) x =
      (-((m + 1 : ℕ) : ℂ)) • V.smul u (m : ℤ) x := fun m x => by
    rw [V.smul_T_applyε, ← Int.cast_smul_eq_zsmul ℂ, Nat.cast_succ, add_sub_cancel_right]
    push_cast
    rfl
  have hu' : V.L (-1) u ∈ V.parity p := by simpa using L_mem_parity (-1) p u hu
  have hzero : ∀ j, ∀ m : ℕ, N + 1 ≤ m → V.smul (V.L (-1) u) (m : ℤ) (w j) = 0 := by
    intro j m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_eq_add_one, hmode, hN j m (by omega), smul_zero]
  rw [sphereCorr_succ_range ω (v := Fin.cons (V.L (-1) u) w) hu' hzero,
    sphereCorr_succ_range ω (v := Fin.cons u w) hu hN]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [ω.map_Lneg1, zero_smul, zero_add, map_add, (pderivRat _).map_smul, pderivRat_shift0_zero,
    smul_zero, zero_add, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_succ', map_sum, Nat.cast_zero,
    map_modeAt_eq_zero _ p (V.smul_L_neg_one_zero u _), map_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, pderivRat_shift0_zero, smul_zero, zero_add,
    pderivRat_zPole_left (Fin.succ_ne_zero j).symm m, modeAt_eq_update V p _ u j _ m, hmode,
    MultilinearMap.map_update_smul, ← modeAt_eq_update, algHom_rat_smul, smul_eq_mul,
    mul_smul_comm, mul_smul_comm, mul_comm]

/-- **Translation covariance**: the mode `L₋₁` acts on an insertion as the derivative with respect
to its position. -/
theorem sphereCorr_L_neg_one (ω : VacuumFunctional V) (v : Fin n → 𝒱) (i : Fin n) :
    sphereCorr ω n (Function.update v i (V.L (-1) (v i))) = pderivRat i (sphereCorr ω n v) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
  -- Both sides are multilinear, so that the insertions can be taken homogeneous.
  let f : Fin (n + 1) → Module.End ℂ 𝒱 := Function.update (fun _ => LinearMap.id) i (V.L (-1))
  have hf (v) : (fun t => f t (v t)) = Function.update v i (V.L (-1) (v i)) := by
    funext t
    rcases eq_or_ne t i with rfl | ht
    · simp [f]
    · simp [f, Function.update_of_ne ht]
  suffices h : (sphereCorr ω (n + 1)).compLinearMap f =
      (pderivRat i).toLinearMap.compMultilinearMap (sphereCorr ω (n + 1)) by
    have := DFunLike.congr_fun h v
    rwa [MultilinearMap.compLinearMap_apply, hf] at this
  refine V.toParityGrading.multilinearMap_ext fun q v hv => ?_
  rw [MultilinearMap.compLinearMap_apply, hf]
  -- For homogeneous insertions, move the `i`-th one to the front.
  let σ := Equiv.swap 0 i
  have h := V.toParityGrading.map_actAt_perm
    (F := (permAct σ).toLinearMap.compMultilinearMap (sphereCorr ω (n + 1)))
    (G := sphereCorr ω (n + 1)) (σ := σ) (fun q w hw => sphereCorr_perm ω σ hw)
    (L_mem_parity (-1)) 0 hv
  have hσ : σ 0 = i := Equiv.swap_apply_left 0 i
  have h0 : V.toParityGrading.actAt 0 (V.L (-1)) 0 (v ∘ σ) =
      Fin.cons (V.L (-1) (v i)) (Fin.tail (v ∘ σ)) := by
    conv_lhs => rw [← Fin.cons_self_tail (v ∘ σ)]
    rw [ParityGrading.actAt_cons_zero, Function.comp_apply, hσ]
  have h1 : Fin.cons (v i) (Fin.tail (v ∘ σ)) = v ∘ σ := by
    rw [← hσ]
    exact Fin.cons_self_tail (v ∘ σ)
  rw [hσ, h0, ParityGrading.actAt_zero] at h
  refine smul_right_injective _ (koszulPerm_ne_zero σ q) (h.symm.trans ?_)
  change permAct σ (sphereCorr ω (n + 1) _) = koszulPerm σ q • pderivRat i (sphereCorr ω (n + 1) v)
  rw [sphereCorr_cons_L_neg_one ω (hv i), h1, ← pderivRat_permAct, hσ, sphereCorr_perm ω σ hv,
    (pderivRat i).map_smul]

/-! ## The infinitesimal Möbius transformations -/

/-- The Ward identity of the mode `L_{k-1}`, `k ≥ 0`, of the conformal vector. -/
private theorem sphereCorr_ward_conformalVector (ω : VacuumFunctional V) (k : ℕ)
    (hω : ∀ x, ω (V.smul V.conformalVector k x) = 0) (w : Fin n → 𝒱) :
    ∑ j : Fin n, ∑ m ∈ Finset.range (k + 1), (k.choose m : ℂ) • (zVar n j ^ (k - m) *
      sphereCorr ω n (Function.update w j (V.smul V.conformalVector m (w j)))) = 0 := by
  rw [← sphereCorr_ward ω V.conformal_parity k hω w]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by
    rw [modeAt, ParityGrading.actAt_zero]

/-- **Translation invariance** of correlation functions. -/
theorem sphereCorr_sum_pderiv (ω : VacuumFunctional V) (w : Fin n → 𝒱) :
    ∑ i : Fin n, pderivRat i (sphereCorr ω n w) = 0 := by
  have h := sphereCorr_ward_conformalVector ω 0 (fun x => ω.map_Lneg1 x) w
  simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul,
    Nat.sub_self, pow_zero, one_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => (sphereCorr_L_neg_one ω w i).symm

/-- **The Ward identity of `L₀`** (dilations), for arbitrary insertions and a functional that
vanishes on the states of nonzero weight. -/
theorem sphereCorr_dilation (ω : VacuumFunctional V)
    (hω : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0) (w : Fin n → 𝒱) :
    ∑ i : Fin n, (zVar n i * pderivRat i (sphereCorr ω n w) +
      sphereCorr ω n (Function.update w i (V.L 0 (w i)))) = 0 := by
  have h := sphereCorr_ward_conformalVector ω 1 (fun x => ω.map_L0 hω x) w
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sphereCorr_L_neg_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero, pow_one,
    Nat.sub_self, pow_zero, one_mul, Nat.cast_zero]
  rfl

/-- **The Ward identity of `L₁`** (special conformal transformations), for arbitrary insertions. -/
theorem sphereCorr_specialConformal (ω : MobiusVacuumFunctional V) (w : Fin n → 𝒱) :
    ∑ i : Fin n, (zVar n i ^ 2 * pderivRat i (sphereCorr ω.toVacuumFunctional n w) +
      (2 : ℂ) • (zVar n i * sphereCorr ω.toVacuumFunctional n (Function.update w i (V.L 0 (w i)))) +
      sphereCorr ω.toVacuumFunctional n (Function.update w i (V.L 1 (w i)))) = 0 := by
  have h := sphereCorr_ward_conformalVector ω.toVacuumFunctional 2 (fun x => ω.map_L1 x) w
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sphereCorr_L_neg_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, one_smul,
    Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, Nat.cast_zero, Nat.cast_ofNat,
    show 2 - 1 = 1 from rfl, pow_one]
  rfl

/-- The Ward identity of `L₀` for insertions of weights `h_i`: the correlation function is
homogeneous of degree `-∑ h_i`. -/
theorem sphereCorr_dilation_homog (ω : VacuumFunctional V)
    (hω : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0) {h : Fin n → ℂ} {w : Fin n → 𝒱}
    (hw : ∀ i, w i ∈ V.grading (h i)) :
    ∑ i : Fin n, (zVar n i * pderivRat i (sphereCorr ω n w) + h i • sphereCorr ω n w) = 0 := by
  rw [← sphereCorr_dilation ω hω w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [V.L0_eigenvalue (hw i), MultilinearMap.map_update_smul, Function.update_eq_self]

/-- The Ward identity of `L₁` for quasi-primary insertions of weights `h_i`. -/
theorem sphereCorr_specialConformal_quasiPrimary (ω : MobiusVacuumFunctional V) {h : Fin n → ℂ}
    {w : Fin n → 𝒱} (hw : ∀ i, w i ∈ V.grading (h i)) (hqp : ∀ i, V.L 1 (w i) = 0) :
    ∑ i : Fin n, (zVar n i ^ 2 * pderivRat i (sphereCorr ω.toVacuumFunctional n w) +
      (2 * h i) • (zVar n i * sphereCorr ω.toVacuumFunctional n w)) = 0 := by
  rw [← sphereCorr_specialConformal ω w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [V.L0_eigenvalue (hw i), MultilinearMap.map_update_smul, Function.update_eq_self, hqp,
    MultilinearMap.map_update_zero, add_zero, mul_smul_comm, smul_smul]

/-! ## Insertion of the conformal vector -/

/-- **Insertion of the conformal vector**, for arbitrary states `w_j`. -/
theorem sphereCorr_conformalVector (ω : VacuumFunctional V) (hω : ω V.conformalVector = 0)
    (w : Fin n → 𝒱) :
    sphereCorr ω (n + 1) (Fin.cons V.conformalVector w) =
      ∑ j : Fin n,
        (zPole (n + 1) 0 j.succ 0 * shift0 n (pderivRat j (sphereCorr ω n w)) +
          ∑ᶠ m : ℕ, zPole (n + 1) 0 j.succ (m + 1) *
            shift0 n (sphereCorr ω n (Function.update w j (V.L m (w j))))) := by
  obtain ⟨N, hN⟩ := exists_forall_smul_eq_zero V V.conformalVector w
  rw [sphereCorr_succ_range ω (v := Fin.cons V.conformalVector w) V.conformal_parity (N := N + 1)
      fun j m hm => hN j m (by omega), Fin.cons_zero, hω, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_succ']
  refine (add_comm _ _).trans ?_
  congr 1
  · rw [← sphereCorr_L_neg_one, modeAt, ParityGrading.actAt_zero]
    rfl
  · rw [finsum_eq_sum_of_support_subset (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [modeAt, ParityGrading.actAt_zero, Nat.cast_succ]
      rfl
    · intro m hm
      by_contra hm'
      refine hm ?_
      have h0 : V.L m (w j) = 0 := hN j (m + 1) ((not_lt.mp (hm' ∘ Finset.mem_range.mpr)).trans
        m.le_succ)
      dsimp only
      rw [h0, MultilinearMap.map_update_zero, map_zero, mul_zero]

/-- **The conformal Ward identity**: insertion of the conformal vector with Virasoro primary states
of weights `h_j`. -/
theorem sphereCorr_conformalVector_primary (ω : VacuumFunctional V)
    (hω : ω V.conformalVector = 0) {h : Fin n → ℂ} {w : Fin n → 𝒱}
    (hw : ∀ j, w j ∈ V.grading (h j)) (hprim : ∀ j, ∀ m : ℕ, 1 ≤ m → V.L (m : ℤ) (w j) = 0) :
    sphereCorr ω (n + 1) (Fin.cons V.conformalVector w) =
      ∑ j : Fin n,
        (zPole (n + 1) 0 j.succ 0 * shift0 n (pderivRat j (sphereCorr ω n w)) +
          h j • (zPole (n + 1) 0 j.succ 1 * shift0 n (sphereCorr ω n w))) := by
  rw [sphereCorr_conformalVector ω hω]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [finsum_eq_single _ 0 fun m hm => ?_]
  · rw [zero_add, Nat.cast_zero, V.L0_eigenvalue (hw j), MultilinearMap.map_update_smul,
      Function.update_eq_self, algHom_rat_smul, mul_smul_comm]
  · rw [hprim j m (Nat.one_le_iff_ne_zero.mpr hm), MultilinearMap.map_update_zero, map_zero,
      mul_zero]

end VOA.SphereCorrelators
