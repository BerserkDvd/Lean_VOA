/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MatrixEnergyOperator
import VOA.Examples.MatrixWeightClasses
import VOA.Examples.WeylModuleSln

/-!
# Complete reducibility at irrational level, for modules of the affine Lie algebra of type A

Let the level `k` be irrational, and let `X` be a module of level `k` of the affine Lie algebra of
`𝔰𝔩_n`, graded by the natural numbers with finite-dimensional pieces, such that the mode `x₍ₘ₎` of a
current lowers the degree by `m`, and spanned by vectors of integral weights
(`MatrixCurrent.IntegralGrading`).

**Theorem** (`weylDecomposition`).  `X` is the direct sum of Weyl modules with multiplicities,

  `X ≅ ⨁_μ V^k(F_μ) ⊗ (highest weight vectors of weight μ in X)`,

for the dominant weights `μ` of `𝔰𝔩_n`, and `F_μ` the irreducible representation of highest weight
`μ`.  Only the weights with highest weight vectors in `X` are needed (`CompleteFamily`).  The
isomorphism intertwines the currents (`weylDecomposition_op`), and every operator that commutes with
the currents acts on the multiplicity spaces (`weylDecomposition_commutant`).

## The proof

* The Weyl modules are irreducible (`weyl_irreducible`); only the scalars are homomorphisms from
  `V^k(F)` to itself (`weyl_hom_scalar`), and there are none between different ones
  (`weyl_hom_eq_zero`), because the vectors killed by the positive modes are the bottom.  So the map
  from the direct sum to `X` is injective (`Modules.IsotypicSum`).
* It is surjective, because a subspace `P` of `X` that is stable under the currents and contains all
  highest weight vectors is everything (`IntegralGrading.eq_top`).  The weights may be taken in one
  class modulo the root lattice (`Examples.MatrixWeightClasses`).  Otherwise take a piece of the
  lowest degree that is not in `P`, and in the quotient by `P` a highest weight vector for the zero
  modes, of weight `w`.  A representative `v` of weight `w` satisfies `L₀ v = e v` modulo `P`, for
  the scalar `e` of `w` and the Sugawara energy `L₀` (`IntegralGrading.energyOp`).  So there is a
  generalized eigenvector of `L₀` for `e` outside of `P` (`exists_generalized`).  Since the level
  is irrational and `2(k + n)e` is rational, it is killed by the positive modes (`EnergyOp.kills`);
  and then it is a highest weight vector, by its Casimir scalar (`Action.isHighest_of_cas`): a
  contradiction.

## Main declarations

* `exists_generalized`, `IntegralGrading.energyOp`, **`IntegralGrading.eq_top`**.
* `IsHighestVector.dominant`, `weyl_hom_value`, `weyl_hom_eq_zero`, `weyl_hom_scalar`.
* `CompleteFamily`, `familyHoms`, **`evalFamily_bijective`**.
* **`weylDecomposition`**, `weylDecomposition_bottom`, `weylDecomposition_op`,
  `weylDecomposition_commutant`.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open Module (End)
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## §1  Generalized eigenvectors outside of a stable subspace -/

/-- Let `T` be an operator on a finite-dimensional space that preserves a subspace `K`.  If
`T v ∈ K` for some `v ∉ K`, there is a vector outside of `K` that is killed by a power of `T`. -/
theorem exists_generalized {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : End ℂ V) {K : Submodule ℂ V} (hK : ∀ x ∈ K, T x ∈ K) {v : V} (hv : v ∉ K) (hT : T v ∈ K) :
    ∃ v₀, v₀ ∉ K ∧ ∃ N : ℕ, (T ^ N) v₀ = 0 := by
  by_contra hno
  push Not at hno
  have hker : ∀ (N : ℕ) x, (T ^ N) x = 0 → x ∈ K := fun N x hx => by
    by_contra hxK
    exact hno x hxK N hx
  obtain ⟨N, hN, hN1⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow T).and
    (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨a, ha, r, hr, har⟩ := Submodule.mem_sup.mp (hN.sup_eq_top ▸ Submodule.mem_top :
    v ∈ LinearMap.ker (T ^ N) ⊔ LinearMap.range (T ^ N))
  have haK := hker N a (LinearMap.mem_ker.mp ha)
  -- `T` is injective on the range of the power
  have hR : ∀ x ∈ LinearMap.range (T ^ N), T x ∈ LinearMap.range (T ^ N) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨T y, by rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']⟩
  have hinj : ∀ x ∈ LinearMap.range (T ^ N), T x = 0 → x = 0 := fun x hx h0 => by
    refine (Submodule.disjoint_def.mp hN.disjoint) x (LinearMap.mem_ker.mpr ?_) hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN1
    rw [pow_succ, Module.End.mul_apply, h0, map_zero]
  let R := K ⊓ LinearMap.range (T ^ N)
  have hRs : ∀ x ∈ R, T x ∈ R := fun x hx => ⟨hK x hx.1, hR x hx.2⟩
  have hTr : T r ∈ R := by
    refine ⟨?_, hR r hr⟩
    have h1 : T r = T v - T a := by rw [← har, map_add, add_sub_cancel_left]
    rw [h1]
    exact K.sub_mem hT (hK a haK)
  have hsurj : Function.Surjective (T.restrict hRs) := by
    refine LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp
      (LinearMap.ker_eq_bot'.mpr ?_))
    exact fun x hx => Subtype.ext (hinj x.1 x.2.2 (congrArg Subtype.val hx))
  obtain ⟨r', hr'⟩ := hsurj ⟨T r, hTr⟩
  have h2 : r = r'.1 := by
    refine sub_eq_zero.mp (hinj _ (Submodule.sub_mem _ hr r'.2.2) ?_)
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hr').symm
  refine hv ?_
  rw [← har]
  exact K.add_mem haK (h2 ▸ r'.2.1)

/-! ## §2  The Sugawara energy of a graded module -/

variable {n : ℕ} [NeZero n] {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X] {v₀ : X}
  {A : VacuumCurrents (form (Fin n)) k v₀} {G : ℕ → Submodule ℂ X}

/-- A lowering mode followed by the raising mode of the opposite index preserves the homogeneous
pieces. -/
theorem IntegralGrading.pair_mem (h : IntegralGrading A G) {d : ℕ} {u : X} (hu : u ∈ G d) (m : ℤ)
    (x y : sl (Fin n) ℂ) : A.op (-m) x (A.op m y u) ∈ G d := by
  by_cases hd : (d : ℤ) < m
  · rw [h.below d m hd y u hu, map_zero]
    exact Submodule.zero_mem _
  · have h1 := h.lower d (d - m).toNat m (by omega) y u hu
    exact h.lower _ d (-m) (by omega) x _ h1

section Sugawara

variable [Nontrivial (Fin n)]

omit [NeZero n] in
theorem level_ne (hirr : ∀ q : ℚ, k ≠ q) : k + (data (Fin n)).h ≠ 0 := fun h => by
  rw [data_h] at h
  refine hirr (-(n : ℚ)) ?_
  push_cast
  linear_combination h

/-- **The Sugawara energy of a graded module is an energy operator**, at a level that is not
critical. -/
theorem IntegralGrading.energyOp (h : IntegralGrading A G) (hk : k + (data (Fin n)).h ≠ 0) :
    EnergyOp A ((A.smooth h.smooth).energy (data (Fin n)) hk) G where
  toIntegralGrading := h
  stable d u hu := by
    obtain ⟨I, hI⟩ := (A.smooth h.smooth).energy_eq (data (Fin n)) hk u
    rw [hI]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.add_mem _ ?_ ?_)
    · rw [show (-1 : ℤ) - j = -(1 + j) by ring]
      exact h.pair_mem hu _ _ _
    · exact h.pair_mem hu _ _ _
  comm m x u := (A.smooth h.smooth).energy_op (data (Fin n)) hk m x u
  primary u hu := by
    have h1 := (A.smooth h.smooth).energy_primary (data (Fin n)) hk hu
    rw [currents_casimir] at h1
    have h2 : (2 * (k + (n : ℂ))) ≠ 0 := by
      rw [← data_h (n := n)]
      exact mul_ne_zero two_ne_zero hk
    rw [h1, data_h, smul_inv_smul₀ h2]
    rfl

/-! ## §3  A submodule with all highest weight vectors is everything -/

/-- A subspace that is stable under the currents and contains all highest weight vectors is the
whole space, at an irrational level, if the weights lie in one class modulo the root lattice. -/
theorem IntegralGrading.eq_top_of_integral (h : IntegralGrading A G) {c : ℚ}
    (hc : ((matrixAction A).shift c).Integral) (hirr : ∀ q : ℚ, k ≠ q)
    {P : Submodule ℂ X} (hP : ∀ (m : ℤ) x, ∀ u ∈ P, A.op m x u ∈ P)
    (hhw : ∀ μ : Fin n → ℤ, (∀ i j : Fin n, i < j → μ j ≤ μ i) → mean μ = c → highest A μ ≤ P) :
    P = ⊤ := by
  classical
  have hk := level_ne (n := n) hirr
  set S := A.smooth h.smooth with hS
  set T := S.energy (data (Fin n)) hk with hT
  have hE : EnergyOp A T G := h.energyOp hk
  by_contra hne
  have hex : ∃ d, ¬ G d ≤ P := by
    by_contra hno
    push Not at hno
    exact hne (eq_top_iff.mpr (h.top.ge.trans (iSup_le hno)))
  obtain ⟨hd, hmin⟩ := Nat.find_spec hex, fun e => Nat.find_min (m := e) hex
  set d := Nat.find hex
  -- the positive modes map the piece of degree `d` into `P`
  have hpos : ∀ u ∈ G d, ∀ m : ℤ, 0 < m → ∀ x, A.op m x u ∈ P := fun u hu m hm x => by
    by_cases hdm : (d : ℤ) < m
    · rw [h.below d m hdm x u hu]
      exact P.zero_mem
    · exact not_not.mp (hmin (d - m).toNat (by omega)) (h.lower d (d - m).toNat m (by omega) x u hu)
  let B := (matrixAction A).shift (c : ℂ)
  have hBE : ∀ i j u, B.E i j u = A.op 0 (matrixRoot i j) u + (if i = j then (c : ℂ) else 0) • u :=
    fun i j u => Action.shift_E _ _ i j u
  have hBi : B.Integral := hc
  have hBG : B.Stable (G d) := fun i j u hu => by
    rw [hBE]
    exact Submodule.add_mem _ (h.lower d d 0 (by simp) _ u hu) (Submodule.smul_mem _ _ hu)
  have hBP : B.Stable P := fun i j u hu => by
    rw [hBE]
    exact P.add_mem (hP 0 _ u hu) (P.smul_mem _ hu)
  -- a highest weight vector in the quotient
  have := h.finite d
  obtain ⟨w, y, hy, hy0, hyw⟩ := Action.exists_isHighest (hBi.quotient hBP) (hBG.map_mkQ hBP)
    (fun h0 => hd fun u hu => by
      have h1 : P.mkQ u ∈ (G d).map P.mkQ := ⟨u, hu, rfl⟩
      rw [h0, Submodule.mem_bot] at h1
      exact (Submodule.Quotient.mk_eq_zero P).mp h1)
  have hdom : ∀ i j : Fin n, i < j → w j ≤ w i := fun i j hij =>
    hyw.dominant (hBG.map_mkQ hBP) hy hy0 hij
  -- a representative of weight `w`
  obtain ⟨v, hv, hvy⟩ : ∃ v ∈ B.space (G d) w, P.mkQ v = y := by
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨f, hf, hfu⟩ := hBi.decompose hBG hu
    refine ⟨f w, hf w, ?_⟩
    have h1 := Action.eq_component (A := Action.quotient hBP) (w := w) (y := P.mkQ u)
      ⟨Submodule.mem_top, hyw.diag⟩ (f.mapRange P.mkQ (map_zero _))
      (fun a => ⟨Submodule.mem_top, fun i => by
        rw [Finsupp.mapRange_apply, Action.quotient_E, (hf a).2 i, map_smul]⟩) (by
        rw [← hfu, map_sum]
        refine Finset.sum_subset Finsupp.support_mapRange fun a _ ha => ?_
        exact Finsupp.notMem_support_iff.mp ha)
    rwa [Finsupp.mapRange_apply] at h1
  have hvP : v ∉ P := fun h0 => hy0 (by
    rw [← hvy]
    exact (Submodule.Quotient.mk_eq_zero P).mpr h0)
  -- the energy of `v` modulo `P`
  have h2k : (2 * (k + (n : ℂ))) ≠ 0 := by
    rw [← data_h (n := n)]
    exact mul_ne_zero two_ne_zero hk
  set e : ℂ := (2 * (k + n))⁻¹ * ((Action.highCas w : ℂ) - n * (c : ℂ) ^ 2) with he
  have hcasB : ∀ u, B.cas u = (matrixAction A).cas u + (n * (c : ℂ) ^ 2) • u := fun u =>
    shift_cas_matrixAction (A := A) (c : ℂ) u
  have hcasv : B.cas v - (Action.highCas w : ℂ) • v ∈ P := by
    refine (Submodule.Quotient.mk_eq_zero P).mp ?_
    have h1 := Action.cas_of_highest hyw.diag hyw.upper
    have h2 : (Action.quotient hBP).cas (P.mkQ v) = P.mkQ (B.cas v) := by
      rw [Action.cas_apply, Action.cas_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => rfl
    rw [← hvy, h2, ← map_smul, ← sub_eq_zero, ← map_sub] at h1
    exact h1
  have hTv : T v - e • v ∈ P := by
    have h1 := S.energy_congr (data (Fin n)) hk hP (hpos v hv.1)
    rw [currents_casimir, data_h] at h1
    have h2 : (matrixAction S.currents).cas v = (matrixAction A).cas v := rfl
    have h3 : T v - e • v = (T v - (2 * (k + (n : ℂ)))⁻¹ • (matrixAction A).cas v) +
        (2 * (k + (n : ℂ)))⁻¹ • (B.cas v - (Action.highCas w : ℂ) • v) := by
      rw [hcasB, he]
      module
    rw [h3]
    exact P.add_mem (h2 ▸ h1) (P.smul_mem _ hcasv)
  -- a generalized eigenvector of the energy
  have hTV : ∀ u ∈ B.space (G d) w, (T - e • 1) u ∈ B.space (G d) w := fun u hu => by
    refine Submodule.sub_mem _ ⟨hE.stable d u hu.1, fun i => ?_⟩ (Submodule.smul_mem _ _ hu)
    have h1 := hE.comm 0 (matrixRoot i i) u
    have h2 := hu.2 i
    rw [hBE, ite_eq_left rfl] at h2 ⊢
    rw [Int.cast_zero, zero_smul, sub_zero] at h1
    rw [← h1, ← map_smul T (c : ℂ) u, ← map_add, h2, map_smul]
  have hTP : ∀ u ∈ P, T u ∈ P := fun u hu => S.energy_mem (data (Fin n)) hk hP hu
  obtain ⟨u₀, hu₀, N, hN⟩ := exists_generalized ((T - e • 1).restrict hTV)
    (K := P.comap (B.space (G d) w).subtype)
    (fun x hx => P.sub_mem (hTP _ hx) (P.smul_mem _ hx)) (v := ⟨v, hv⟩) hvP hTv
  have hN' : ((T - e • 1) ^ N) u₀.1 = 0 := by
    rw [Module.End.pow_restrict] at hN
    exact congrArg Subtype.val hN
  -- it is killed by the positive modes
  have hrat : 2 * (k + (n : ℂ)) * e = (((Action.highCas w : ℚ) - n * c ^ 2 : ℚ) : ℂ) := by
    rw [he, mul_inv_cancel_left₀ h2k]
    push_cast
    ring
  have hprim : ∀ m : ℤ, 0 < m → ∀ x, A.op m x u₀.1 = 0 := fun m hm x =>
    hE.kills hc hirr hrat u₀.2.1 hN' hm x
  -- it is a generalized eigenvector of the Casimir operator
  have hcasN : ∀ (r : ℕ) (u : X), (∀ m : ℤ, 0 < m → ∀ x, A.op m x u = 0) →
      ((B.cas - (Action.highCas w : ℂ) • 1) ^ r) u =
        ((2 * (k + (n : ℂ))) ^ r) • ((T - e • 1) ^ r) u := fun r => by
    induction r with
    | zero => intro u _; rw [pow_zero, pow_zero, pow_zero, one_smul]
    | succ r ih =>
      intro u hu
      have h1 : (B.cas - (Action.highCas w : ℂ) • 1) u = (2 * (k + (n : ℂ))) • (T - e • 1) u := by
        rw [LinearMap.sub_apply, LinearMap.sub_apply, hcasB, hE.primary u hu, smul_sub,
          LinearMap.smul_apply, LinearMap.smul_apply, End.one_apply, smul_smul _ e, he,
          mul_inv_cancel_left₀ h2k]
        module
      have h2 : ∀ m : ℤ, 0 < m → ∀ x, A.op m x ((T - e • 1) u) = 0 := fun m hm x => by
        have h3 := hE.comm m x u
        rw [hu m hm x, map_zero, smul_zero, sub_zero] at h3
        rw [LinearMap.sub_apply, map_sub, ← h3, LinearMap.smul_apply, End.one_apply, map_smul,
          hu m hm x, smul_zero, sub_zero]
      rw [pow_succ, End.mul_apply, h1, map_smul, ih _ h2, smul_smul, ← pow_succ',
        pow_succ (T - e • 1),
        End.mul_apply]
  have hhigh := Action.isHighest_of_cas hBG u₀.2 hdom (N := N) (by
    rw [hcasN N _ hprim, hN', smul_zero])
  -- so it lies in `P`
  have hu0 : u₀.1 ≠ 0 := fun h0 => hu₀ (by
    rw [Submodule.mem_comap, Submodule.subtype_apply, h0]
    exact P.zero_mem)
  have hdiag : ∀ t, A.op 0 (axis t) u₀.1 = ((w t : ℂ) - c) • u₀.1 := fun t => by
    have h1 := hhigh.diag t
    rw [hBE, ite_eq_left rfl] at h1
    rw [sub_smul]
    exact eq_sub_of_add_eq h1
  have hmean : mean w = c := by
    have h1 := sum_axis_op (A := A) u₀.1
    rw [Finset.sum_congr rfl fun t _ => hdiag t, ← Finset.sum_smul] at h1
    have h2 := (smul_eq_zero.mp h1).resolve_right hu0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_eq_zero] at h2
    rw [mean, h2, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  refine hu₀ (hhw w hdom hmean ⟨hprim, fun r s hrs m hm => ?_, fun t => ?_⟩)
  · rcases hm.eq_or_lt with rfl | hm
    · have h1 := hhigh.upper r s hrs
      rwa [hBE, ite_eq_right hrs.ne, zero_smul, add_zero] at h1
    · exact hprim m hm _
  · rw [hmean]
    exact hdiag t

/-- **A subspace that is stable under the currents and contains all highest weight vectors is the
whole space**, at an irrational level. -/
theorem IntegralGrading.eq_top (h : IntegralGrading A G) (hirr : ∀ q : ℚ, k ≠ q)
    {P : Submodule ℂ X} (hP : ∀ (m : ℤ) x, ∀ u ∈ P, A.op m x u ∈ P)
    (hhw : ∀ μ : Fin n → ℤ, (∀ i j : Fin n, i < j → μ j ≤ μ i) → highest A μ ≤ P) : P = ⊤ := by
  have key : ∀ c : ℚ, weightClass A c ≤ P := fun c u hu => by
    have h1 := (h.restrict c).eq_top_of_integral (integral_weightClass h.integral c) hirr
      (P := P.comap (weightClass A c).subtype) (fun m x u hu => hP m x u.1 hu)
      fun μ hμ _ u hu => hhw μ hμ (map_mem_highest (T := (weightClass A c).subtype)
        (fun _ _ _ => rfl) hu)
    exact h1.ge (Submodule.mem_top (x := (⟨u, hu⟩ : weightClass A c)))
  refine eq_top_iff.mpr (h.integral.ge.trans (iSup_le fun μ => ?_))
  refine (weightVec_le_weightClass (c := (n : ℚ)⁻¹ * ∑ i, (μ i : ℚ)) ⟨μ 0, ?_⟩).trans (key _)
  rw [mean]
  push_cast
  rfl

/-! ## §4  Homomorphisms between Weyl modules -/

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  {ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ E} {ρ' : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ E'}

omit [Nontrivial (Fin n)] in
/-- The weight of a highest weight vector of a finite-dimensional representation is dominant. -/
theorem IsHighestVector.dominant [FiniteDimensional ℂ E] {μ : Fin n → ℤ} {e : E}
    (he : IsHighestVector ρ μ e) (i j : Fin n) (hij : i < j) : μ j ≤ μ i :=
  he.isHighest.dominant (G := ⊤) (fun _ _ _ _ => Submodule.mem_top) Submodule.mem_top he.ne_zero hij

/-- **The image of the highest weight vector under a homomorphism of Weyl modules** is a highest
weight vector of the bottom, or zero. -/
theorem weyl_hom_value [FiniteDimensional ℂ E'] (hirr : ∀ q : ℚ, k ≠ q)
    (hE' : (repAction ρ').Irreducible) {μ : Fin n → ℤ} {e : E} (he : IsHighestVector ρ μ e)
    {f : WeylModule (data (Fin n)).invariant k ρ →ₗ[ℂ] WeylModule (data (Fin n)).invariant k ρ'}
    (hf : f ∈ (weylSmooth (data (Fin n)).invariant ρ).homs
      (weylSmooth (data (Fin n)).invariant ρ')) :
    ∃ e₁ : E', weylBottom (data (Fin n)).invariant ρ' e₁ =
      f (weylBottom (data (Fin n)).invariant ρ e) ∧
      ((repAction ρ').shift (mean μ)).IsHighest μ e₁ := by
  have hj := weylBottom_isBottomMap (data (Fin n)).invariant (k := k) ρ
  have hj' := weylBottom_isBottomMap (data (Fin n)).invariant (k := k) ρ'
  obtain ⟨e₁, he₁⟩ := mem_range_bottom_of_primary (level_ne hirr) hirr hE'
    (u := f (weylBottom (data (Fin n)).invariant ρ e)) fun m hm x => by
      rw [← hf, hj.positive m x e hm, map_zero]
  have hinj := weylBottom_injective (data (Fin n)).invariant (k := k) ρ'
  have h0 : ∀ x, weylBottom (data (Fin n)).invariant (k := k) ρ' (ρ' x e₁) =
      f (weylBottom (data (Fin n)).invariant ρ (ρ x e)) := fun x => by
    rw [← hj'.zero_mode, he₁, ← hf, hj.zero_mode]
  refine ⟨e₁, he₁, ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · have h1 : ρ' (matrixRoot i i) e₁ = ((μ i : ℂ) - mean μ) • e₁ := hinj (by
      rw [h0, map_smul, he₁]
      exact (congrArg (fun y => f (weylBottom (data (Fin n)).invariant ρ y)) (he.weight i)).trans
        (by rw [map_smul, map_smul]))
    rw [Action.shift_E, ite_eq_left rfl, repAction_E, h1]
    module
  · rw [Action.shift_E, ite_eq_right hij.ne, zero_smul, add_zero, repAction_E]
    exact hinj (by rw [h0, he.upper i j hij, map_zero, map_zero, map_zero])

/-- **There are no homomorphisms between the Weyl modules of different irreducible
representations.** -/
theorem weyl_hom_eq_zero [FiniteDimensional ℂ E'] (hirr : ∀ q : ℚ, k ≠ q)
    (hE : (repAction ρ).Irreducible) (hE' : (repAction ρ').Irreducible) {μ μ' : Fin n → ℤ} {e : E}
    {e' : E'} (he : IsHighestVector ρ μ e) (he' : IsHighestVector ρ' μ' e')
    (hμ : ¬ SameWeight μ μ')
    {f : WeylModule (data (Fin n)).invariant k ρ →ₗ[ℂ] WeylModule (data (Fin n)).invariant k ρ'}
    (hf : f ∈ (weylSmooth (data (Fin n)).invariant ρ).homs
      (weylSmooth (data (Fin n)).invariant ρ')) :
    f = 0 := by
  obtain ⟨e₁, he₁, hhigh⟩ := weyl_hom_value hirr hE' he hf
  refine weyl_hom_ext (data (Fin n)).invariant hE hf (Submodule.zero_mem _) he.ne_zero ?_
  rw [LinearMap.zero_apply, ← he₁]
  by_cases h0 : e₁ = 0
  · rw [h0, map_zero]
  refine absurd ?_ hμ
  -- the weight of `e₁`, for the constant that makes the weights of `E'` integral
  have hint := (irreducible_shift hE' (mean μ')).integral he'.isHighest he'.ne_zero
  have hd : ∀ t, ((repAction ρ').shift (mean μ')).E t t e₁ =
      ((μ t : ℂ) - mean μ + mean μ') • e₁ := fun t => by
    have h1 := hhigh.diag t
    rw [Action.shift_E, ite_eq_left rfl] at h1 ⊢
    rw [eq_sub_of_add_eq h1]
    module
  choose w hw using fun t => hint.exists_int h0 (hd t)
  have h1 : ((repAction ρ').shift (mean μ')).IsHighest w e₁ :=
    ⟨fun t => by rw [hd, hw], fun i j hij => by
      have h2 := hhigh.upper i j hij
      rw [Action.shift_E, ite_eq_right hij.ne] at h2 ⊢
      exact h2⟩
  have h2 := ((irreducible_shift hE' _).highest_unique he'.isHighest h1 he'.ne_zero h0).1
  intro s t
  have h3 : ((μ s - μ t : ℤ) : ℂ) = ((w s - w t : ℤ) : ℂ) := by
    push_cast
    linear_combination hw s - hw t
  rw [← h2]
  exact_mod_cast h3

/-- **Schur's lemma for Weyl modules.** -/
theorem weyl_hom_scalar [FiniteDimensional ℂ E] (hirr : ∀ q : ℚ, k ≠ q)
    (hE : (repAction ρ).Irreducible) {μ : Fin n → ℤ} {e : E} (he : IsHighestVector ρ μ e)
    {f : WeylModule (data (Fin n)).invariant k ρ →ₗ[ℂ] WeylModule (data (Fin n)).invariant k ρ}
    (hf : f ∈ (weylSmooth (data (Fin n)).invariant ρ).homs
      (weylSmooth (data (Fin n)).invariant ρ)) :
    ∃ z : ℂ, ∀ x, f x = z • x := by
  obtain ⟨e₁, he₁, hhigh⟩ := weyl_hom_value hirr hE he hf
  obtain ⟨z, hz⟩ : ∃ z : ℂ, e₁ = z • e := by
    by_cases h0 : e₁ = 0
    · exact ⟨0, by rw [h0, zero_smul]⟩
    · exact ((irreducible_shift hE _).highest_unique he.isHighest hhigh he.ne_zero h0).2
  have h1 : (z • LinearMap.id : WeylModule (data (Fin n)).invariant k ρ →ₗ[ℂ] _) ∈
      (weylSmooth (data (Fin n)).invariant ρ).homs (weylSmooth (data (Fin n)).invariant ρ) :=
    Submodule.smul_mem _ z fun _ _ _ => rfl
  have h2 := weyl_hom_ext (data (Fin n)).invariant hE hf h1 he.ne_zero (by
    rw [← he₁, hz, map_smul]
    rfl)
  exact ⟨z, fun x => LinearMap.congr_fun h2 x⟩

/-! ## §5  The decomposition -/

open scoped TensorProduct DirectSum
open WeakModule

section Decomposition

variable {I : Type*} {F : I → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
  [∀ i, FiniteDimensional ℂ (F i)] (σ : ∀ i, sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ (F i)) (μ : I → Fin n → ℤ)
  (e : ∀ i, F i)

variable (A) in
/-- **A complete family of irreducible representations** of `𝔰𝔩_n` for a module of the affine Lie
algebra: representations with different highest weights, such that every dominant weight that has a
highest weight vector in the module is the highest weight of one of them. -/
structure CompleteFamily : Prop where
  irreducible : ∀ i, (repAction (σ i)).Irreducible
  highest : ∀ i, IsHighestVector (σ i) (μ i) (e i)
  injective : ∀ i j, SameWeight (μ i) (μ j) → i = j
  surjective : ∀ ν : Fin n → ℤ, (∀ i j : Fin n, i < j → ν j ≤ ν i) →
    MatrixCurrent.highest A ν ≠ ⊥ → ∃ i, SameWeight (μ i) ν

variable {σ μ e} (hF : CompleteFamily A σ μ e) (h : IntegralGrading A G) (hirr : ∀ q : ℚ, k ≠ q)

variable (σ) in
/-- The Weyl modules of the family, as modules of the affine vertex algebra. -/
abbrev weylFamily (hirr : ∀ q : ℚ, k ≠ q) (i : I) :
    WeakModule (affineVOA (data (Fin n)) k (level_ne hirr))
      (WeylModule (data (Fin n)).invariant k (σ i)) :=
  (weylSmooth (data (Fin n)).invariant (k := k) (σ i)).toWeakModule (data (Fin n)) (level_ne hirr)

/-- The module of the currents. -/
abbrev currentModule (h : IntegralGrading A G) (hirr : ∀ q : ℚ, k ≠ q) :
    WeakModule (affineVOA (data (Fin n)) k (level_ne hirr)) X :=
  (A.smooth h.smooth).toWeakModule (data (Fin n)) (level_ne hirr)

/-- The homomorphisms from a Weyl module of the family are the highest weight vectors. -/
def familyHoms (i : I) :
    homs (weylFamily σ hirr i) (currentModule h hirr) ≃ₗ[ℂ] highest A (μ i) :=
  (LinearEquiv.ofEq _ _ (SmoothModule.homs_toWeakModule (data (Fin n)) (level_ne hirr) _ _)).trans
    (weylHomEquiv (data (Fin n)).invariant (hF.irreducible i) h.smooth h.locallyFinite
      (hF.highest i))

theorem familyHoms_apply (i : I) (f : homs (weylFamily σ hirr i) (currentModule h hirr)) :
    (familyHoms hF h hirr i f : X) =
      f.1 (weylBottom (data (Fin n)).invariant (σ i) (e i)) := rfl

include hF in
/-- **Complete reducibility**: the sum of the Weyl modules of the family with their multiplicity
spaces is the whole module. -/
theorem evalFamily_bijective [DecidableEq I] :
    Function.Bijective (evalFamily (weylFamily σ hirr) (currentModule h hirr)) := by
  have hk := level_ne (n := n) hirr
  constructor
  · refine evalFamily_injective (fun i => weyl_irreducible (σ i) hk hirr (hF.irreducible i))
      (fun i j hij => ?_) fun i f hf => ?_
    · refine (Submodule.eq_bot_iff _).mpr fun f hf => ?_
      rw [SmoothModule.homs_toWeakModule] at hf
      exact weyl_hom_eq_zero hirr (hF.irreducible i) (hF.irreducible j) (hF.highest i)
        (hF.highest j) (fun h => hij (hF.injective i j h)) hf
    · have hf' : f ∈ homs (weylFamily σ hirr i) (weylFamily σ hirr i) := hf
      rw [SmoothModule.homs_toWeakModule] at hf'
      exact weyl_hom_scalar hirr (hF.irreducible i) (hF.highest i) hf'
  · rw [← LinearMap.range_eq_top]
    refine h.eq_top hirr (fun m x u hu => ?_) fun ν hν u hu => ?_
    · have h1 := mode_mem_range_evalFamily (currentState (data (Fin n)) k x) m hu
      rwa [SmoothModule.toWeakModule_current] at h1
    · by_cases h0 : u = 0
      · rw [h0]
        exact Submodule.zero_mem _
      obtain ⟨i, hi⟩ := hF.surjective ν hν fun hb => h0 ((Submodule.mem_bot ℂ).mp (hb ▸ hu))
      rw [← hi.highest_eq A] at hu
      refine ⟨DirectSum.lof ℂ I _ i (weylBottom (data (Fin n)).invariant (σ i) (e i) ⊗ₜ
        (familyHoms hF h hirr i).symm ⟨u, hu⟩), ?_⟩
      rw [evalFamily_lof, evalHoms_tmul]
      exact congrArg Subtype.val ((familyHoms hF h hirr i).apply_symm_apply ⟨u, hu⟩)

/-- The value of the homomorphism of a highest weight vector on the highest weight vector of the
Weyl module. -/
theorem familyHoms_symm_value (i : I) (u : highest A (μ i)) :
    ((familyHoms hF h hirr i).symm u).1 (weylBottom (data (Fin n)).invariant
      (σ i) (e i)) = u :=
  congrArg Subtype.val ((familyHoms hF h hirr i).apply_symm_apply u)

/-- The homomorphism of a highest weight vector intertwines the currents. -/
theorem familyHoms_symm_mem (i : I) (u : highest A (μ i)) :
    ((familyHoms hF h hirr i).symm u).1 ∈
      (weylSmooth (data (Fin n)).invariant (k := k) (σ i)).homs (A.smooth h.smooth) :=
  (SmoothModule.homs_toWeakModule (data (Fin n)) (level_ne hirr) _ _).le
    ((familyHoms hF h hirr i).symm u).2

variable [DecidableEq I] {H : I → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (φ : ∀ i, H i ≃ₗ[ℂ] highest A (μ i))

/-- **The decomposition of a module of the affine Lie algebra at irrational level**: the module is
the direct sum of the Weyl modules `V^k(F i)`, each tensored with the space of the highest weight
vectors of its weight, or with a space `H i` that is identified with it. -/
def weylDecomposition : (⨁ i, WeylModule (data (Fin n)).invariant k (σ i) ⊗[ℂ] H i) ≃ₗ[ℂ] X :=
  decomposition (fun i => (φ i).trans (familyHoms hF h hirr i).symm)
    (evalFamily_bijective hF h hirr)

variable (σ) in
/-- The pure tensors of the summand of index `i` of the decomposition. -/
def weylSummand (i : I) (v : WeylModule (data (Fin n)).invariant k (σ i)) (t : H i) :
    ⨁ i, WeylModule (data (Fin n)).invariant k (σ i) ⊗[ℂ] H i :=
  DirectSum.lof ℂ I (fun i => WeylModule (data (Fin n)).invariant k (σ i) ⊗[ℂ] H i) i (v ⊗ₜ t)

theorem weylDecomposition_summand (i : I) (v : WeylModule (data (Fin n)).invariant k
    (σ i)) (t : H i) :
    weylDecomposition hF h hirr φ (weylSummand σ i v t) =
      ((familyHoms hF h hirr i).symm (φ i t)).1 v :=
  decomposition_lof (fun i => (φ i).trans (familyHoms hF h hirr i).symm)
    (evalFamily_bijective hF h hirr) i v t

/-- The highest weight vector of a Weyl module, tensored with `t`, goes to the highest weight vector
of `t`. -/
theorem weylDecomposition_bottom (i : I) (t : H i) :
    weylDecomposition hF h hirr φ
      (weylSummand σ i (weylBottom (data (Fin n)).invariant (σ i) (e i)) t) = φ i t := by
  rw [weylDecomposition_summand, familyHoms_symm_value]

/-- **The decomposition intertwines the currents**, which act on the Weyl modules. -/
theorem weylDecomposition_op (i : I) (m : ℤ) (x : sl (Fin n) ℂ)
    (v : WeylModule (data (Fin n)).invariant k (σ i)) (t : H i) :
    weylDecomposition hF h hirr φ
      (weylSummand σ i ((weylSmooth (data (Fin n)).invariant (σ i)).op m x v) t) =
      A.op m x (weylDecomposition hF h hirr φ (weylSummand σ i v t)) := by
  rw [weylDecomposition_summand, weylDecomposition_summand]
  exact familyHoms_symm_mem hF h hirr i (φ i t) m x v

/-- **An operator that commutes with the currents acts on the spaces of the highest weight
vectors.** -/
theorem weylDecomposition_commutant {Z : End ℂ X}
    (hZ : ∀ (m : ℤ) x u, A.op m x (Z u) = Z (A.op m x u)) (i : I)
    (v : WeylModule (data (Fin n)).invariant k (σ i)) {t t' : H i} (ht : (φ i t' : X) = Z (φ i t)) :
    weylDecomposition hF h hirr φ (weylSummand σ i v t') =
      Z (weylDecomposition hF h hirr φ (weylSummand σ i v t)) := by
  rw [weylDecomposition_summand, weylDecomposition_summand]
  have h1 := familyHoms_symm_mem hF h hirr i (φ i t)
  have h2 := familyHoms_symm_mem hF h hirr i (φ i t')
  refine LinearMap.congr_fun (weyl_hom_ext (data (Fin n)).invariant (hF.irreducible i) h2
    (g := Z ∘ₗ ((familyHoms hF h hirr i).symm (φ i t)).1) (fun m x v => ?_)
      (hF.highest i).ne_zero ?_) v
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, h1]
    exact (hZ m x _).symm
  · exact (familyHoms_symm_value hF h hirr i _).trans
      (ht.trans (congrArg Z (familyHoms_symm_value hF h hirr i (φ i t))).symm)

end Decomposition

end Sugawara

end

end VOA.AffineGeneral.MatrixCurrent
