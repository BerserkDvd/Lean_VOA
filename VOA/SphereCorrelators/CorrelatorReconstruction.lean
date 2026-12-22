/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.QuotientVOA
import VOA.SphereCorrelators.CorrelatorSystem

/-!
# The vertex superalgebra of a system of correlation functions

Let `S` be a system of correlation functions on a graded vector space `𝒱`.  The states with
vanishing correlation functions form a graded subspace, the radical.  On the quotient `𝒱 / rad` the
products `u₍ₘ₎ x` are bilinear, and they satisfy the axioms of a vertex superalgebra:

* the vacuum and creation axioms express that the vacuum can be omitted from the correlation
  functions;
* the commutator formula follows from the two ways to expand a correlation function at
  `z₀ = z₂`, `z₁ = z₂`, and it implies locality.

The translation operator `T u = u₍₋₂₎ 𝟙` acts on the correlation functions by the derivative, so
that the vertex superalgebra is translation covariant.

`Core.SuperReconstruction` starts from local fields on a given space.  Here neither the fields nor
their locality are given; both come from the correlation functions.

## Main declarations

* `CorrelatorSystem.StateSpace` — the quotient by the radical.
* `CorrelatorSystem.modeQ m` — the bilinear product `a₍ₘ₎ b` on the quotient.
* `CorrelatorSystem.modeQ_commutator` — **the commutator formula.**
* `CorrelatorSystem.toSuperVertexAlgebra` — **the vertex superalgebra of a system of correlation
  functions.**
* `CorrelatorSystem.toSuperVertexAlgebra_Y_T` — translation covariance.

## References

* M. R. Gaberdiel, P. Goddard, *Axiomatic conformal field theory*, Commun. Math. Phys. 209 (2000),
  549–594.
-/

open Module (End)

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {n : ℕ}

namespace CorrelatorSystem

variable (S : CorrelatorSystem 𝒱)

/-! ## The space of states -/

/-- **The space of states** of a system of correlation functions: the quotient by the radical. -/
abbrev StateSpace : Type u := 𝒱 ⧸ S.radical

/-- The quotient map onto the space of states. -/
noncomputable abbrev mkQ : 𝒱 →ₗ[ℂ] S.StateSpace := S.radical.mkQ

theorem mkQ_surjective : Function.Surjective S.mkQ := S.radical.mkQ_surjective

theorem mkQ_eq_zero_iff {x : 𝒱} : S.mkQ x = 0 ↔ x ∈ S.radical := Submodule.Quotient.mk_eq_zero _

/-- The correlation functions with fixed states `w` at the last points, as linear functions of the
state at the first point. -/
noncomputable def corrQ (w : Fin n → 𝒱) : S.StateSpace →ₗ[ℂ] MvRat (n + 1) :=
  S.radical.liftQ
    { toFun x := S.corr (n + 1) (Fin.cons x w)
      map_add' := (S.corr (n + 1)).cons_add w
      map_smul' := (S.corr (n + 1)).cons_smul w }
    fun _ hx => hx n w

@[simp]
theorem corrQ_mkQ (w : Fin n → 𝒱) (x : 𝒱) :
    S.corrQ w (S.mkQ x) = S.corr (n + 1) (Fin.cons x w) := rfl

variable {S}

/-- States with the same correlation functions are equal.  It suffices to consider homogeneous
states at the other points. -/
theorem ext_corrQ {a b : S.StateSpace} (h : ∀ (n : ℕ) (q : Fin n → ZMod 2) (w : Fin n → 𝒱),
    (∀ i, w i ∈ S.parity (q i)) → S.corrQ w a = S.corrQ w b) : a = b := by
  obtain ⟨x, rfl⟩ := S.mkQ_surjective a
  obtain ⟨y, rfl⟩ := S.mkQ_surjective b
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff]
  intro n w
  have hxy : (S.corr (n + 1)).curryLeft x = (S.corr (n + 1)).curryLeft y :=
    S.toParityGrading.multilinearMap_ext fun q w hw => h n q w hw
  rw [← MultilinearMap.curryLeft_apply, map_sub, hxy, sub_self]
  rfl

variable (S)

/-- The expectation value of a state. -/
noncomputable def vacValQ : S.StateSpace →ₗ[ℂ] ℂ :=
  S.radical.liftQ S.vacVal fun _ hx => vacVal_eq_zero_of_mem_radical hx

@[simp]
theorem vacValQ_mkQ (x : 𝒱) : S.vacValQ (S.mkQ x) = S.vacVal x := rfl

/-! ## The products -/

/-- The products `u₍ₘ₎ x` are bilinear as elements of the space of states. -/
noncomputable def opeQ (m : ℤ) : 𝒱 →ₗ[ℂ] 𝒱 →ₗ[ℂ] S.StateSpace :=
  LinearMap.mk₂ ℂ (fun u x => S.mkQ (S.ope u m x))
    (fun u u' x => ext_corrQ fun n _ w _ => by
      rw [map_add, corrQ_mkQ, corrQ_mkQ, corrQ_mkQ, ← S.ope_corr, ← S.ope_corr, ← S.ope_corr,
        MultilinearMap.cons_add, map_add, HahnSeries.coeff_add])
    (fun c u x => ext_corrQ fun n _ w _ => by
      rw [map_smul, corrQ_mkQ, corrQ_mkQ, ← S.ope_corr, ← S.ope_corr, MultilinearMap.cons_smul,
        algHom_laurent_smul, HahnSeries.coeff_smul])
    (fun u x x' => ext_corrQ fun n _ w _ => by
      rw [map_add, corrQ_mkQ, corrQ_mkQ, corrQ_mkQ, ← S.ope_corr, ← S.ope_corr, ← S.ope_corr]
      simp only [← MultilinearMap.curryLeft_apply (S.corr (n + 2)) u]
      rw [MultilinearMap.cons_add, map_add, HahnSeries.coeff_add])
    (fun c u x => ext_corrQ fun n _ w _ => by
      rw [map_smul, corrQ_mkQ, corrQ_mkQ, ← S.ope_corr, ← S.ope_corr]
      simp only [← MultilinearMap.curryLeft_apply (S.corr (n + 2)) u]
      rw [MultilinearMap.cons_smul, algHom_laurent_smul, HahnSeries.coeff_smul])

/-- **The products** `a₍ₘ₎ b` on the space of states. -/
noncomputable def modeQ (m : ℤ) : S.StateSpace →ₗ[ℂ] End ℂ S.StateSpace :=
  (S.radical.liftQ
    (S.radical.liftQ (S.opeQ m) fun _ hu => LinearMap.ext fun x =>
      S.mkQ_eq_zero_iff.mpr (ope_mem_radical_left hu m x)).flip
    fun _ hx => LinearMap.ext fun a => by
      obtain ⟨u, rfl⟩ := S.mkQ_surjective a
      exact S.mkQ_eq_zero_iff.mpr (ope_mem_radical_right u m hx)).flip

@[simp]
theorem modeQ_mkQ (m : ℤ) (u x : 𝒱) : S.modeQ m (S.mkQ u) (S.mkQ x) = S.mkQ (S.ope u m x) := rfl

theorem exists_forall_modeQ_eq_zero (a b : S.StateSpace) :
    ∃ N : ℤ, ∀ m : ℤ, N ≤ m → S.modeQ m a b = 0 := by
  obtain ⟨u, rfl⟩ := S.mkQ_surjective a
  obtain ⟨x, rfl⟩ := S.mkQ_surjective b
  obtain ⟨N, hN⟩ := S.ope_regularity u x
  exact ⟨N, fun m hm => by rw [modeQ_mkQ, hN m hm, map_zero]⟩

/-! ## The gradings -/

/-- The radical is graded with respect to any grading of `𝒱` such that, for homogeneous `y`, only
one homogeneous component of `x` contributes to the expectation value of `y₍ₘ₎ x`. -/
private theorem radical_le_iSup_inf {ι : Type*} [DecidableEq ι] {A : ι → Submodule ℂ 𝒱}
    (hA : DirectSum.IsInternal A)
    (h : ∀ i, ∀ y ∈ A i, ∀ m : ℤ, ∃ k, ∀ j ≠ k, ∀ x ∈ A j, S.vacVal (S.ope y m x) = 0) :
    S.radical ≤ ⨆ i, S.radical ⊓ A i := by
  classical
  intro x hx
  let _ : DirectSum.Decomposition A := hA.chooseDecomposition
  have hsum : ∑ j ∈ (DirectSum.decompose A x).support, (DirectSum.decompose A x j : 𝒱) = x :=
    DirectSum.sum_support_decompose A x
  suffices hj : ∀ j, (DirectSum.decompose A x j : 𝒱) ∈ S.radical by
    rw [← hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨hj j, SetLike.coe_mem _⟩
  refine fun j => S.mem_radical_iff.mpr fun y m => ?_
  -- By linearity, `y` can be taken homogeneous.
  let L : 𝒱 →ₗ[ℂ] ℂ := S.vacValQ ∘ₗ (S.opeQ m).flip (DirectSum.decompose A x j : 𝒱)
  suffices hL : ⨆ i, A i ≤ LinearMap.ker L from
    hL (hA.submodule_iSup_eq_top ▸ Submodule.mem_top : y ∈ ⨆ i, A i)
  refine iSup_le fun i y hy => ?_
  change S.vacVal (S.ope y m (DirectSum.decompose A x j : 𝒱)) = 0
  obtain ⟨k, hk⟩ := h i y hy m
  by_cases hjk : j = k
  · -- Only this component contributes to the expectation value of `y₍ₘ₎ x`, which vanishes.
    subst hjk
    have h0 : S.vacValQ (S.opeQ m y x) = 0 := S.mem_radical_iff.mp hx y m
    rw [← hsum, map_sum, map_sum] at h0
    refine (Finset.sum_eq_single j (fun l _ hl => ?_) fun hj => ?_).symm.trans h0
    · exact hk l hl _ (SetLike.coe_mem _)
    · rw [DFinsupp.notMem_support_iff.mp hj, Submodule.coe_zero, map_zero, map_zero]
  · exact hk j hjk _ (SetLike.coe_mem _)

/-- A grading for which the radical is graded induces a grading of the space of states. -/
private theorem isInternal_map_mkQ {ι : Type*} [DecidableEq ι] {A : ι → Submodule ℂ 𝒱}
    (hA : DirectSum.IsInternal A) (h : S.radical ≤ ⨆ i, S.radical ⊓ A i) :
    DirectSum.IsInternal fun i => (A i).map S.mkQ :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (QuotVOA.iSupIndep_map_mkQ A hA.submodule_iSupIndep _ h) <| by
      rw [← Submodule.map_iSup, hA.submodule_iSup_eq_top, Submodule.map_top,
        Submodule.range_mkQ]

/-- The grading of the space of states by conformal weight. -/
noncomputable def gradingQ (h : ℂ) : Submodule ℂ S.StateSpace := (S.grading h).map S.mkQ

/-- The grading of the space of states by parity. -/
noncomputable def parityQ (p : ZMod 2) : Submodule ℂ S.StateSpace := (S.parity p).map S.mkQ

theorem gradingQ_isInternal : DirectSum.IsInternal S.gradingQ :=
  S.isInternal_map_mkQ S.isInternal <| S.radical_le_iSup_inf S.isInternal fun h y hy m =>
    ⟨m + 1 - h, fun j hj _ hx => S.vacVal_grading_ne_zero _
      (fun h0 => hj (by linear_combination h0)) _ (S.ope_grading hy hx m)⟩

theorem parityQ_isInternal : DirectSum.IsInternal S.parityQ := by
  have hadd : ∀ p q : ZMod 2, q ≠ p → p + q = 1 := by decide
  exact S.isInternal_map_mkQ S.parity_isInternal <|
    S.radical_le_iSup_inf S.parity_isInternal fun p y hy m =>
      ⟨p, fun q hq _ hx => S.vacVal_odd _ (hadd p q hq ▸ S.ope_parity hy hx m)⟩

theorem finiteDimensional_gradingQ (h : ℂ) : FiniteDimensional ℂ (S.gradingQ h) := by
  have := S.finrank h
  exact Module.Finite.map (S.grading h) S.mkQ

/-! ## The commutator formula -/

/-- The expansion of a correlation function first at `z₀ = z₂` and then at `z₁ = z₂`. -/
private theorem iterCoeff_corr {p q : ZMod 2} {u v : 𝒱} (hu : u ∈ S.parity p)
    (hv : v ∈ S.parity q) {r : Fin (n + 1) → ZMod 2} {c : 𝒱} {w : Fin n → 𝒱}
    (hw : ∀ i, (Fin.cons c w : Fin (n + 1) → 𝒱) i ∈ S.parity (r i)) (m k : ℤ) :
    iterCoeff n (-m - 1) (-k - 1) (S.corr (n + 3) (Fin.cons u (Fin.cons v (Fin.cons c w)))) =
      koszul p q • S.corr (n + 1) (Fin.cons (S.ope v k (S.ope u m c)) w) := by
  have hhom : ∀ i, (Fin.cons v (Fin.cons c w) : Fin (n + 2) → 𝒱) i ∈
      S.parity ((Fin.cons q r : Fin (n + 2) → ZMod 2) i) := Fin.cases hv hw
  rw [iterCoeff_apply, S.corr_laurentSlot hu hhom 1 m, show (1 : Fin (n + 2)) = Fin.succ 0 from rfl,
    ParityGrading.actAt_cons_succ, ParityGrading.actAt_cons_zero,
    S.toParityGrading.koszulOp_homog p hv, MultilinearMap.cons_smul, algHom_laurent_smul,
    HahnSeries.coeff_smul, S.ope_corr]

/-- The expansion of a correlation function first at `z₁ = z₂` and then at `z₀ = z₂`. -/
private theorem iterCoeff_swap_corr {p q : ZMod 2} {u v : 𝒱} (hu : u ∈ S.parity p)
    (hv : v ∈ S.parity q) {r : Fin (n + 1) → ZMod 2} {c : 𝒱} {w : Fin n → 𝒱}
    (hw : ∀ i, (Fin.cons c w : Fin (n + 1) → 𝒱) i ∈ S.parity (r i)) (m k : ℤ) :
    iterCoeff n (-k - 1) (-m - 1) (permAct (Equiv.swap 0 1)
        (S.corr (n + 3) (Fin.cons u (Fin.cons v (Fin.cons c w))))) =
      S.corr (n + 1) (Fin.cons (S.ope u m (S.ope v k c)) w) := by
  have hhom : ∀ i, (Fin.cons v (Fin.cons u (Fin.cons c w)) : Fin (n + 3) → 𝒱) i ∈
      S.parity ((Fin.cons q (Fin.cons p r) : Fin (n + 3) → ZMod 2) i) :=
    Fin.cases hv (Fin.cases hu hw)
  have hcomp : (Fin.cons v (Fin.cons u (Fin.cons c w)) : Fin (n + 3) → 𝒱) ∘ Equiv.swap 0 1 =
      Fin.cons u (Fin.cons v (Fin.cons c w)) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Function.comp_apply, Equiv.swap_apply_left]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => exact congrArg _ (Equiv.swap_apply_right (0 : Fin (n + 3)) 1)
      | succ i =>
        exact congrArg _ (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))
  have h := S.corr_symm (n + 3) (Equiv.swap 0 1) _ _ hhom
  rw [hcomp] at h
  rw [h, show Equiv.swap (0 : Fin (n + 3)) 1 = Equiv.swap (0 : Fin (n + 2)).castSucc
    (0 : Fin (n + 2)).succ from rfl, koszulPerm_swap_adj, map_smul, S.iterCoeff_corr hv hu hw,
    smul_smul]
  change (koszul q p * koszul q p) • _ = _
  rw [koszul_mul_self, one_smul]

/-- **The commutator formula**
`[a₍ₘ₎, b₍ₖ₎] = ∑_{i < N} (m choose i) (a₍ᵢ₎b)₍ₘ₊ₖ₋ᵢ₎`, with the bracket of vector superspaces.
Here `N` is a bound such that `a₍ᵢ₎b = 0` for `i ≥ N`. -/
theorem modeQ_commutator {p q : ZMod 2} {a b : S.StateSpace} (ha : a ∈ S.parityQ p)
    (hb : b ∈ S.parityQ q) {N : ℕ} (hN : ∀ i : ℕ, N ≤ i → S.modeQ i a b = 0) (m k : ℤ) :
    S.modeQ m a * S.modeQ k b - koszul p q • (S.modeQ k b * S.modeQ m a) =
      ∑ i ∈ Finset.range N, gBinom m i • S.modeQ (m + k - i) (S.modeQ i a b) := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  -- It suffices to consider homogeneous states.
  refine Submodule.linearMap_qext _ (S.toParityGrading.linearMap_ext fun r c hc =>
    ext_corrQ fun n s w hw => ?_)
  have hcw : ∀ i, (Fin.cons c w : Fin (n + 1) → 𝒱) i ∈
      S.parity ((Fin.cons r s : Fin (n + 1) → ZMod 2) i) := Fin.cases hc hw
  have hvw : ∀ i, (Fin.cons v (Fin.cons c w) : Fin (n + 2) → 𝒱) i ∈
      S.parity ((Fin.cons q (Fin.cons r s) : Fin (n + 2) → ZMod 2) i) := Fin.cases hv hcw
  obtain ⟨M, hM⟩ := S.exists_forall_ope_eq_zero u (Fin.cons v (Fin.cons c w))
  -- The commutator formula for the expansions of the correlation function.
  have h := iterCoeff_swap_sub M (S.vacVal u • S.corr (n + 2) (Fin.cons v (Fin.cons c w)))
    (fun j m => S.corr (n + 2) (S.toParityGrading.actAt p (S.ope u m) j
      (Fin.cons v (Fin.cons c w)))) m k
  rw [← S.corr_eq_polarSum hu hvw hM, S.iterCoeff_corr hu hv hcw,
    S.iterCoeff_swap_corr hu hv hcw] at h
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, map_sub, map_smul, map_sum]
  refine h.trans ?_
  -- The two bounds `M` and `N` give the same sum.
  have hterm (i : ℕ) : gBinom m i • (laurentSlot (n + 1) 0 (S.corr (n + 2)
      (S.toParityGrading.actAt p (S.ope u i) 0 (Fin.cons v (Fin.cons c w))))).coeff
        (-(m + k - i) - 1) =
      gBinom m i • S.corrQ w (S.modeQ (m + k - i) (S.modeQ i (S.mkQ u) (S.mkQ v)) (S.mkQ c)) := by
    rw [ParityGrading.actAt_cons_zero, S.ope_corr]
    rfl
  have hzero (i : ℕ) (hi : S.modeQ i (S.mkQ u) (S.mkQ v) = 0) : gBinom m i •
      S.corrQ w (S.modeQ (m + k - i) (S.modeQ i (S.mkQ u) (S.mkQ v)) (S.mkQ c)) = 0 := by
    rw [hi, map_zero, LinearMap.zero_apply, map_zero, smul_zero]
  rw [Finset.sum_congr rfl fun i _ => hterm i,
    ← Finset.eventually_constant_sum (fun i hi => hzero i ?_) (le_max_left M N),
    Finset.eventually_constant_sum (fun i hi => hzero i (hN i hi)) (le_max_right M N)]
  exact S.mkQ_eq_zero_iff.mpr (hM 0 i hi ▸ Submodule.zero_mem _)

/-! ## Products with the vacuum -/

theorem modeQ_vacuum (m : ℤ) : S.modeQ m (S.mkQ S.vacuum) = if m = -1 then 1 else 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := S.mkQ_surjective x
  refine ext_corrQ fun n _ w _ => (S.corr_cons_vacuum_ope m x w).trans ?_
  split_ifs
  · rfl
  · exact (map_zero (S.corrQ w)).symm

/-- The creation axiom: `a₍₋₁₎ 𝟙 = a`. -/
theorem modeQ_neg_one_vacuum (a : S.StateSpace) : S.modeQ (-1) a (S.mkQ S.vacuum) = a := by
  obtain ⟨u, rfl⟩ := S.mkQ_surjective a
  exact ext_corrQ fun n _ w _ => S.corr_cons_ope_vacuum u w

/-- The creation axiom: `a₍ₘ₎ 𝟙 = 0` for `m ≥ 0`. -/
theorem modeQ_vacuum_of_nonneg (a : S.StateSpace) {m : ℤ} (hm : 0 ≤ m) :
    S.modeQ m a (S.mkQ S.vacuum) = 0 := by
  obtain ⟨u, rfl⟩ := S.mkQ_surjective a
  exact ext_corrQ fun n _ w _ =>
    (S.corr_cons_ope_vacuum_of_nonneg u hm w).trans (map_zero (S.corrQ w)).symm

/-- The modes of the translate `T a = a₍₋₂₎ 𝟙`: `(T a)₍ₘ₎ = -m a₍ₘ₋₁₎`. -/
theorem modeQ_translation (m : ℤ) (a : S.StateSpace) :
    S.modeQ m (S.modeQ (-2) a (S.mkQ S.vacuum)) = -(m : ℂ) • S.modeQ (m - 1) a := by
  obtain ⟨u, rfl⟩ := S.mkQ_surjective a
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := S.mkQ_surjective x
  refine ext_corrQ fun n _ w _ => ?_
  rw [LinearMap.smul_apply, map_smul]
  simp only [modeQ_mkQ, corrQ_mkQ]
  rw [← S.ope_corr (S.ope u (-2) S.vacuum), ← S.ope_corr u x, S.corr_cons_ope_vacuum_neg_two,
    laurentSlot_pderivRat_zero, laurent_deriv_coeff, show -m - 1 + 1 = -(m - 1) - 1 by ring]
  push_cast
  congr 1
  ring

/-! ## The vertex superalgebra -/

/-- The state–field correspondence on the space of states. -/
noncomputable def YQ : S.StateSpace →ₗ[ℂ] (End ℂ S.StateSpace)⟦z^±⟧ where
  toFun a r := S.modeQ (-r - 1) a
  map_add' a b := funext fun _ => map_add _ a b
  map_smul' c a := funext fun _ => map_smul _ c a

theorem mode_YQ (a : S.StateSpace) (m : ℤ) : mode (S.YQ a) m = S.modeQ m a :=
  congrArg (fun k => S.modeQ k a) (by ring)

/-- Locality is a consequence of the commutator formula. -/
private theorem locality_YQ {p q : ZMod 2} {a b : S.StateSpace} (ha : a ∈ S.parityQ p)
    (hb : b ∈ S.parityQ q) : Localε (koszul p q) (S.YQ a) (S.YQ b) := by
  obtain ⟨M, hM⟩ := S.exists_forall_modeQ_eq_zero a b
  refine ⟨M.toNat, (local_iff_deltaSum _ _).mpr
    ⟨fun j => ((j : ℕ).factorial : ℂ)⁻¹ • S.YQ (S.modeQ j a b), ?_⟩⟩
  funext r s
  have h := S.modeQ_commutator ha hb (N := M.toNat) (fun i hi => hM i (by omega)) (-r - 1) (-s - 1)
  refine h.trans ?_
  rw [formalDist₂_sum_apply, ← Fin.sum_univ_eq_sum_range fun i : ℕ =>
    gBinom (-r - 1) i • S.modeQ (-r - 1 + (-s - 1) - i) (S.modeQ i a b)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deltaDeriv_apply, ← Int.cast_smul_eq_zsmul ℂ]
  change _ = _ • ((j : ℕ).factorial : ℂ)⁻¹ • S.modeQ (-(r + s + 1 + j) - 1) (S.modeQ j a b)
  rw [smul_smul, gBinom, div_eq_mul_inv, show -r - 1 + (-s - 1) - (j : ℤ) = -(r + s + 1 + j) - 1 by
    ring]
  push_cast
  rfl

/-- **The vertex superalgebra of a system of correlation functions.** -/
noncomputable def toSuperVertexAlgebra : SuperVertexAlgebra S.StateSpace where
  grading := S.gradingQ
  isInternal := S.gradingQ_isInternal
  finrank := S.finiteDimensional_gradingQ
  parity := S.parityQ
  parity_isInternal := S.parityQ_isInternal
  Y := S.YQ
  vacuum := S.mkQ S.vacuum
  vacuum_mem := Submodule.mem_map_of_mem S.vacuum_mem
  vacuum_parity := Submodule.mem_map_of_mem S.vacuum_parity
  grading_mode := by
    rintro h k _ ⟨u, hu, rfl⟩ _ ⟨x, hx, rfl⟩ m
    rw [mode_YQ]
    exact Submodule.mem_map_of_mem (S.ope_grading hu hx m)
  parity_mode := by
    rintro p q _ ⟨u, hu, rfl⟩ _ ⟨x, hx, rfl⟩ m
    rw [mode_YQ]
    exact Submodule.mem_map_of_mem (S.ope_parity hu hx m)
  vacuum_Y := by
    funext r
    refine (S.modeQ_vacuum (-r - 1)).trans ?_
    rw [FormalDist.one_apply]
    exact if_congr (by omega) rfl rfl
  creation a := by
    simp only [mode_YQ]
    exact ⟨S.modeQ_neg_one_vacuum a, fun m hm => S.modeQ_vacuum_of_nonneg a hm⟩
  locality _ ha _ hb := S.locality_YQ ha hb
  regularity a b := by
    simp only [mode_YQ]
    exact S.exists_forall_modeQ_eq_zero a b

theorem toSuperVertexAlgebra_smul (a : S.StateSpace) (m : ℤ) (b : S.StateSpace) :
    S.toSuperVertexAlgebra.smul a m b = S.modeQ m a b :=
  DFunLike.congr_fun (S.mode_YQ a m) b

@[simp]
theorem toSuperVertexAlgebra_smul_mkQ (u : 𝒱) (m : ℤ) (x : 𝒱) :
    S.toSuperVertexAlgebra.smul (S.mkQ u) m (S.mkQ x) = S.mkQ (S.ope u m x) :=
  S.toSuperVertexAlgebra_smul _ m _

/-- **Translation covariance**: `Y(T a, z) = ∂_z Y(a, z)`. -/
theorem toSuperVertexAlgebra_Y_T (a : S.StateSpace) :
    S.toSuperVertexAlgebra.Y (S.toSuperVertexAlgebra.T a) = deriv (S.toSuperVertexAlgebra.Y a) := by
  funext r
  rw [SuperVertexAlgebra.T, toSuperVertexAlgebra_smul, deriv_apply, ← Int.cast_smul_eq_zsmul ℂ]
  refine (S.modeQ_translation (-r - 1) a).trans ?_
  change _ = _ • S.modeQ (-(r + 1) - 1) a
  rw [show -r - 1 - 1 = -(r + 1) - 1 by ring]
  push_cast
  congr 1
  ring

end CorrelatorSystem

end VOA.SphereCorrelators
