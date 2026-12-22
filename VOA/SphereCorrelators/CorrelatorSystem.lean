/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.IteratedExpansion
import VOA.SphereCorrelators.OperatorProduct

/-!
# Systems of correlation functions

A system of correlation functions on a graded vector space `𝒱` assigns to `n` states a rational
function of `n` points, with the properties of the correlation functions of a vertex algebra:

* the functions are regular except where two points collide, and symmetric under permutations of the
  insertions, up to Koszul signs;
* the vacuum can be omitted;
* they are regular at infinity, and factorize there into an expectation value and a correlation
  function of the other insertions;
* the coefficients of the expansion at `z₀ = z₁` are correlation functions in which a state
  `u₍ₘ₎ x` replaces the first two states `u` and `x`.

The products `u₍ₘ₎ x` are part of the data.  Since the correlation functions determine them only up
to states with vanishing correlation functions, they need not be bilinear or satisfy any identities
on `𝒱` itself.  The states with vanishing correlation functions form a graded subspace, the
radical, and the vertex algebra is constructed on the quotient in
`SphereCorrelators.CorrelatorReconstruction`.

## Main declarations

* `CorrelatorSystem 𝒱` — systems of correlation functions.
* `CorrelatorSystem.ofSuperNearVOA`, `CorrelatorSystem.ofMobius` — the correlation functions of a
  vertex algebra.
* `CorrelatorSystem.corr_eq_polarSum` — the recursion for the correlation functions.
* `CorrelatorSystem.corr_sum_pderiv`, `CorrelatorSystem.corr_dilation` — **translation invariance,
  and covariance under dilations.**
* `CorrelatorSystem.radical` — the states with vanishing correlation functions; `mem_radical_iff`
  is the characterization by the numbers `⟨y₍ₘ₎ x⟩`.
* `CorrelatorSystem.vacVal_ope_of_neg` — the expectation values of the creation modes.
* `CorrelatorSystem.corr_cons_ope_vacuum`, `CorrelatorSystem.corr_cons_ope_vacuum_neg_two` — the
  products with the vacuum: `u₍₋₁₎ 𝟙` has the correlation functions of `u`, and `u₍₋₂₎ 𝟙` has
  their derivatives.

## References

* M. R. Gaberdiel, P. Goddard, *Axiomatic conformal field theory*, Commun. Math. Phys. 209 (2000),
  549–594.
* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras and
  modules*, Mem. Amer. Math. Soc. 494 (1993).
-/

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {n : ℕ}

/-- **A system of correlation functions** on a vector space with a weight grading and a parity
grading. -/
structure CorrelatorSystem (𝒱 : Type u) [AddCommGroup 𝒱] [Module ℂ 𝒱] where
  /-- The grading by conformal weight. -/
  grading : ℂ → Submodule ℂ 𝒱
  isInternal : DirectSum.IsInternal grading
  finrank : ∀ h, FiniteDimensional ℂ (grading h)
  /-- The grading by parity. -/
  parity : ZMod 2 → Submodule ℂ 𝒱
  parity_isInternal : DirectSum.IsInternal parity
  /-- The vacuum. -/
  vacuum : 𝒱
  vacuum_mem : vacuum ∈ grading 0
  vacuum_parity : vacuum ∈ parity 0
  /-- The correlation functions of `n` insertions. -/
  corr : (n : ℕ) → MultilinearMap ℂ (fun _ : Fin n => 𝒱) (MvRat n)
  corr_zero : ∀ v : Fin 0 → 𝒱, corr 0 v = 1
  /-- The correlation functions are regular except where two points collide. -/
  corr_mem_confRing : ∀ (n : ℕ) (v : Fin n → 𝒱), corr n v ∈ ConfRing n
  /-- The correlation functions are symmetric under permutations of the insertions. -/
  corr_symm : ∀ n : ℕ, IsKoszulSymmetric ⟨parity, parity_isInternal⟩ (corr n)
  /-- The vacuum can be omitted. -/
  corr_cons_vacuum : ∀ {n : ℕ} (v : Fin n → 𝒱),
    corr (n + 1) (Fin.cons vacuum v) = shift0 n (corr n v)
  /-- The vacuum expectation value, which describes the limit `z₀ → ∞`. -/
  vacVal : 𝒱 →ₗ[ℂ] ℂ
  vacVal_odd : ∀ u ∈ parity 1, vacVal u = 0
  vacVal_grading_ne_zero : ∀ h ≠ 0, ∀ u ∈ grading h, vacVal u = 0
  /-- The correlation functions are regular at `z₀ = ∞`. -/
  corr_laurentInf_neg : ∀ {n : ℕ} (v : Fin (n + 1) → 𝒱) {r : ℤ}, r < 0 →
    (laurentInf n (corr (n + 1) v)).coeff r = 0
  /-- The correlation functions factorize at `z₀ = ∞`. -/
  corr_laurentInf_zero : ∀ {n : ℕ} (v : Fin (n + 1) → 𝒱),
    (laurentInf n (corr (n + 1) v)).coeff 0 = vacVal (v 0) • corr n (fun k => v k.succ)
  /-- The products `u₍ₘ₎ x`. -/
  ope : 𝒱 → ℤ → 𝒱 → 𝒱
  /-- The operator product expansion at `z₀ = z₁`. -/
  ope_corr : ∀ {n : ℕ} (u x : 𝒱) (w : Fin n → 𝒱) (m : ℤ),
    (laurentSlot (n + 1) 0 (corr (n + 2) (Fin.cons u (Fin.cons x w)))).coeff (-m - 1) =
      corr (n + 1) (Fin.cons (ope u m x) w)
  ope_regularity : ∀ u x : 𝒱, ∃ N : ℤ, ∀ m : ℤ, N ≤ m → ope u m x = 0
  ope_grading : ∀ {h k : ℂ} {u x : 𝒱}, u ∈ grading h → x ∈ grading k → ∀ m : ℤ,
    ope u m x ∈ grading (h + k - m - 1)
  ope_parity : ∀ {p q : ZMod 2} {u x : 𝒱}, u ∈ parity p → x ∈ parity q → ∀ m : ℤ,
    ope u m x ∈ parity (p + q)

namespace CorrelatorSystem

/-! ## The correlation functions of a vertex algebra -/

/-- **The correlation functions of a vertex superalgebra** with a vacuum functional that vanishes on
the states of nonzero weight. -/
noncomputable def ofSuperNearVOA {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V)
    (hω : ∀ h ≠ 0, ∀ u ∈ V.grading h, ω u = 0) : CorrelatorSystem 𝒱 where
  grading := V.grading
  isInternal := V.isInternal
  finrank := V.finrank
  parity := V.parity
  parity_isInternal := V.parity_isInternal
  vacuum := V.vacuum
  vacuum_mem := V.vacuum_mem
  vacuum_parity := V.vacuum_parity
  corr := sphereCorr ω
  corr_zero := sphereCorr_zero ω
  corr_mem_confRing := sphereCorr_mem_confRing ω
  corr_symm := sphereCorr_isKoszulSymmetric ω
  corr_cons_vacuum := sphereCorr_cons_vacuum ω
  vacVal := ω.toLinearMap
  vacVal_odd := ω.map_odd
  vacVal_grading_ne_zero := hω
  corr_laurentInf_neg := sphereCorr_laurentInf_neg ω
  corr_laurentInf_zero := sphereCorr_laurentInf_zero ω
  ope := V.smul
  ope_corr := sphereCorr_laurentSlot_zero ω
  ope_regularity := V.regularity
  ope_grading := V.smul_mem_grading
  ope_parity := V.smul_mem_parity

/-- The correlation functions of a vertex superalgebra with a Möbius invariant vacuum functional.
Such a functional vanishes on the states of nonzero weight. -/
noncomputable def ofMobius {V : SuperNearVOA 𝒱} (ω : MobiusVacuumFunctional V) :
    CorrelatorSystem 𝒱 :=
  ofSuperNearVOA ω.toVacuumFunctional ω.map_of_mem_ne

variable (S : CorrelatorSystem 𝒱)

/-- The parity grading of the space of states. -/
def toParityGrading : ParityGrading 𝒱 := ⟨S.parity, S.parity_isInternal⟩

/-! ## The recursion -/

/-- The operator product expansion at any insertion, for homogeneous states. -/
theorem corr_laurentSlot {p : ZMod 2} {u : 𝒱} (hu : u ∈ S.parity p) {q : Fin n → ZMod 2}
    {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ S.parity (q i)) (j : Fin n) (m : ℤ) :
    (laurentSlot n j (S.corr (n + 1) (Fin.cons u v))).coeff (-m - 1) =
      S.corr n (S.toParityGrading.actAt p (S.ope u m) j v) := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    refine (S.corr_symm (n + 2)).laurentSlot_coeff (S.corr_symm (n + 1)) hu
      (fun q x hx => S.ope_parity hu hx m) (fun q v _ => ?_) j hv
    obtain ⟨x, w, rfl⟩ : ∃ x w', v = Fin.cons x w' :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    rw [ParityGrading.actAt_cons_zero]
    exact S.ope_corr u x w m

/-- **The recursion for the correlation functions.**  For homogeneous states, the `(n + 1)`-point
function is the partial fraction expansion whose polar parts are given by the products `u₍ₘ₎ v_j`;
`N` is a bound on the order of the poles. -/
theorem corr_eq_polarSum {p : ZMod 2} {u : 𝒱} (hu : u ∈ S.parity p) {q : Fin n → ZMod 2}
    {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ S.parity (q i)) {N : ℕ}
    (hN : ∀ j, ∀ m : ℕ, N ≤ m → S.ope u m (v j) = 0) :
    S.corr (n + 1) (Fin.cons u v) = polarSum N (S.vacVal u • S.corr n v)
      fun j m => S.corr n (S.toParityGrading.actAt p (S.ope u m) j v) :=
  eq_polarSum (S.corr_mem_confRing _ _) (Subalgebra.smul_mem _ (S.corr_mem_confRing _ _) _)
    (fun _ _ => S.corr_mem_confRing _ _) (fun _ hr => S.corr_laurentInf_neg _ hr)
    (S.corr_laurentInf_zero _) (fun j m => S.corr_laurentSlot hu hv j m)
    fun j m hm => (S.corr n).map_coord_zero j (by rw [ParityGrading.actAt_self, hN j m hm])

/-- A bound on the order of the poles exists. -/
theorem exists_forall_ope_eq_zero (u : 𝒱) (v : Fin n → 𝒱) :
    ∃ N : ℕ, ∀ j, ∀ m : ℕ, N ≤ m → S.ope u m (v j) = 0 := by
  choose N hN using fun j => S.ope_regularity u (v j)
  obtain ⟨M, hM⟩ := (Set.finite_range fun j => (N j).toNat).bddAbove
  refine ⟨M, fun j m hm => hN j m ?_⟩
  have h : (N j).toNat ≤ M := hM ⟨j, rfl⟩
  omega

/-- The one-point functions are constant. -/
theorem corr_one (v : Fin 1 → 𝒱) : S.corr 1 v = S.vacVal (v 0) • 1 := by
  have h := eq_polarSum (N := 0) (G := fun _ _ => 0) (S.corr_mem_confRing 1 v)
    (Subalgebra.smul_mem _ (S.corr_mem_confRing 0 _) _) (fun j => j.elim0)
    (fun _ hr => S.corr_laurentInf_neg v hr) (S.corr_laurentInf_zero v) (fun j => j.elim0)
    fun j => j.elim0
  rw [h, S.corr_zero, polarSum]
  simp [algHom_rat_smul]

/-- A state is determined up to the kernel of `vacVal` by its one-point function. -/
private theorem vacVal_eq_of_corr_one {x y : 𝒱} {w : Fin 0 → 𝒱}
    (h : S.corr 1 (Fin.cons x w) = S.corr 1 (Fin.cons y w)) : S.vacVal x = S.vacVal y := by
  rw [S.corr_one, S.corr_one, Fin.cons_zero, Fin.cons_zero] at h
  exact smul_left_injective ℂ (one_ne_zero (α := MvRat 1)) h

theorem vacVal_vacuum : S.vacVal S.vacuum = 1 := by
  have h := S.corr_cons_vacuum (n := 0) ![]
  rw [S.corr_one, S.corr_zero, map_one, Fin.cons_zero] at h
  exact smul_left_injective ℂ (one_ne_zero (α := MvRat 1)) (h.trans (one_smul ℂ _).symm)

/-- A correlation function vanishes if all functions vanish that are obtained by the operator
product expansion of its first two states. -/
theorem corr_cons_cons_eq_zero {u x : 𝒱} {w : Fin n → 𝒱}
    (h : ∀ m : ℤ, S.corr (n + 1) (Fin.cons (S.ope u m x) w) = 0) :
    S.corr (n + 2) (Fin.cons u (Fin.cons x w)) = 0 := by
  refine laurentSlot_injective (n + 1) 0 ?_
  rw [map_zero]
  ext r
  rw [show r = -(-r - 1) - 1 by ring, S.ope_corr, h, HahnSeries.coeff_zero]

private theorem exists_eq_cons_cons {α : Type*} (v : Fin (n + 2) → α) :
    ∃ u x w, v = Fin.cons u (Fin.cons x w) :=
  ⟨v 0, v 1, Fin.tail (Fin.tail v), by
    rw [show v 1 = Fin.tail v 0 from rfl, Fin.cons_self_tail, Fin.cons_self_tail]⟩

/-- The correlation functions of an odd number of odd states vanish. -/
theorem corr_eq_zero_of_odd_sum {q : Fin n → ZMod 2} {v : Fin n → 𝒱}
    (hv : ∀ i, v i ∈ S.parity (q i)) (hodd : ∑ i, q i = 1) : S.corr n v = 0 := by
  induction n with
  | zero => simp at hodd
  | succ n ih =>
    cases n with
    | zero =>
      rw [S.corr_one, S.vacVal_odd, zero_smul]
      have h := hv 0
      rwa [show q 0 = 1 by simpa using hodd] at h
    | succ n =>
      obtain ⟨u, x, w, rfl⟩ := exists_eq_cons_cons v
      have hq : ∑ i, (Fin.cons (q 0 + q 1) fun i => q i.succ.succ : Fin (n + 1) → ZMod 2) i =
          1 := by
        rw [← hodd, Fin.sum_univ_succ, Fin.sum_univ_succ (f := q), Fin.sum_univ_succ, ← add_assoc]
        rfl
      refine S.corr_cons_cons_eq_zero fun m => ih (Fin.cases ?_ fun i => ?_) hq
      · exact S.ope_parity (hv 0) (hv 1) m
      · exact hv i.succ.succ

/-! ## Translations and dilations -/

/-- **The correlation functions are invariant under translations.** -/
theorem corr_sum_pderiv (v : Fin n → 𝒱) : ∑ i, pderivRat i (S.corr n v) = 0 := by
  induction n with
  | zero => exact Fin.sum_univ_zero _
  | succ n ih =>
    cases n with
    | zero => simp [S.corr_one]
    | succ n =>
      obtain ⟨u, x, w, rfl⟩ := exists_eq_cons_cons v
      refine laurentSlot_injective (n + 1) 0 ?_
      ext r
      rw [laurentSlot_sum_pderivRat_coeff, show r = -(-r - 1) - 1 by ring, S.ope_corr, ih, map_zero,
        HahnSeries.coeff_zero]

/-- **The correlation functions are covariant under dilations**: for states of weights `h_i` they
are homogeneous of degree `-∑ h_i`. -/
theorem corr_dilation {h : Fin n → ℂ} {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ S.grading (h i)) :
    ∑ i, (zVar n i * pderivRat i (S.corr n v) + h i • S.corr n v) = 0 := by
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← eq_neg_iff_add_eq_zero, ← neg_smul]
  induction n with
  | zero => simp [S.corr_zero]
  | succ n ih =>
    cases n with
    | zero =>
      by_cases h0 : h 0 = 0
      · simp [S.corr_one, h0]
      · simp [S.corr_one, S.vacVal_grading_ne_zero _ h0 _ (hv 0)]
    | succ n =>
      obtain ⟨u, x, w, rfl⟩ := exists_eq_cons_cons v
      refine laurentSlot_injective (n + 1) 0 ?_
      ext r
      rw [algHom_laurent_smul, HahnSeries.coeff_smul, laurentSlot_euler_coeff,
        show r = -(-r - 1) - 1 by ring, S.ope_corr,
        ih (h := Fin.cons (h 0 + h 1 - (-r - 1 : ℤ) - 1) fun i => h i.succ.succ)
          (Fin.cases (S.ope_grading (hv 0) (hv 1) _) fun i => hv i.succ.succ), ← add_smul]
      congr 1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := h), Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
      push_cast
      ring

/-! ## The radical -/

/-- The states `x` such that all correlation functions `⟨x(z₀) v₀(z₁) ⋯⟩` vanish. -/
def radical : Submodule ℂ 𝒱 where
  carrier := {x | ∀ (n : ℕ) (w : Fin n → 𝒱), S.corr (n + 1) (Fin.cons x w) = 0}
  zero_mem' n w := (S.corr (n + 1)).map_coord_zero 0 rfl
  add_mem' hx hy n w := by rw [MultilinearMap.cons_add, hx, hy, add_zero]
  smul_mem' c x hx n w := by rw [MultilinearMap.cons_smul, hx, smul_zero]

variable {S}

theorem mem_radical {x : 𝒱} :
    x ∈ S.radical ↔ ∀ (n : ℕ) (w : Fin n → 𝒱), S.corr (n + 1) (Fin.cons x w) = 0 := Iff.rfl

/-- **A correlation function vanishes if any of its states lies in the radical.** -/
theorem corr_eq_zero_of_mem_radical {v : Fin n → 𝒱} (i : Fin n) (hi : v i ∈ S.radical) :
    S.corr n v = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h := (S.corr_symm (n + 1)).apply_insertNth_eq_zero
      (fun q v hv hq => S.corr_eq_zero_of_odd_sum hv hq) (i := 0) (x := v i)
      (fun w => by rw [Fin.insertNth_zero']; exact hi n w) i (i.removeNth v)
    rwa [Fin.insertNth_self_removeNth] at h

/-- The products `x₍ₘ₎ y` with `x` in the radical lie in the radical. -/
theorem ope_mem_radical_left {x : 𝒱} (hx : x ∈ S.radical) (m : ℤ) (y : 𝒱) :
    S.ope x m y ∈ S.radical := fun n w => by
  rw [← S.ope_corr, hx, map_zero, HahnSeries.coeff_zero]

/-- The products `y₍ₘ₎ x` with `x` in the radical lie in the radical. -/
theorem ope_mem_radical_right (y : 𝒱) (m : ℤ) {x : 𝒱} (hx : x ∈ S.radical) :
    S.ope y m x ∈ S.radical := fun n w => by
  rw [← S.ope_corr, corr_eq_zero_of_mem_radical (v := Fin.cons y (Fin.cons x w)) 1 hx, map_zero,
    HahnSeries.coeff_zero]

theorem vacVal_eq_zero_of_mem_radical {x : 𝒱} (hx : x ∈ S.radical) : S.vacVal x = 0 := by
  have h := hx 0 ![]
  rw [S.corr_one, Fin.cons_zero] at h
  exact (smul_eq_zero.mp h).resolve_right one_ne_zero

/-- The radical does not contain the vacuum. -/
theorem vacuum_notMem_radical : S.vacuum ∉ S.radical := fun h =>
  one_ne_zero (S.vacVal_vacuum.symm.trans (vacVal_eq_zero_of_mem_radical h))

variable (S)

/-- The products of the vacuum with a state. -/
theorem corr_cons_vacuum_ope (m : ℤ) (x : 𝒱) (w : Fin n → 𝒱) :
    S.corr (n + 1) (Fin.cons (S.ope S.vacuum m x) w) =
      if m = -1 then S.corr (n + 1) (Fin.cons x w) else 0 := by
  rw [← S.ope_corr, S.corr_cons_vacuum, laurentSlot_shift0, laurent_coeff_C]
  exact if_congr (by omega) rfl rfl

/-- **The radical is determined by the expectation values of the products `y₍ₘ₎ x`.** -/
theorem mem_radical_iff {x : 𝒱} :
    x ∈ S.radical ↔ ∀ (y : 𝒱) (m : ℤ), S.vacVal (S.ope y m x) = 0 := by
  refine ⟨fun hx y m => vacVal_eq_zero_of_mem_radical (ope_mem_radical_right y m hx), fun h => ?_⟩
  -- The correlation functions with `x` in the last position vanish.
  have hlast (n : ℕ) (w : Fin n → 𝒱) : S.corr (n + 1) (Fin.snoc w x) = 0 := by
    induction n with
    | zero =>
      have hx : S.vacVal x = 0 := by
        rw [← h S.vacuum (-1)]
        exact (S.vacVal_eq_of_corr_one ((S.corr_cons_vacuum_ope (-1) x ![]).trans
          (ite_eq_left rfl))).symm
      rw [S.corr_one, show (Fin.snoc w x : Fin 1 → 𝒱) 0 = x from Fin.snoc_last _ _, hx, zero_smul]
    | succ n ih =>
      cases n with
      | zero =>
        obtain ⟨y, w, rfl⟩ : ∃ y w', w = Fin.cons y w' :=
          ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
        have hw : (Fin.snoc w x : Fin 1 → 𝒱) = Fin.cons x w := by
          funext i
          rw [Fin.fin_one_eq_zero i]
          exact Fin.snoc_last _ _
        rw [← Fin.cons_snoc_eq_snoc_cons, hw]
        refine S.corr_cons_cons_eq_zero fun m => ?_
        rw [S.corr_one, Fin.cons_zero, h, zero_smul]
      | succ n =>
        obtain ⟨u, y, w, rfl⟩ := exists_eq_cons_cons w
        rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
        refine S.corr_cons_cons_eq_zero fun m => ?_
        rw [Fin.cons_snoc_eq_snoc_cons]
        exact ih _
  intro n w
  have h' := (S.corr_symm (n + 1)).apply_insertNth_eq_zero
    (fun q v hv hq => S.corr_eq_zero_of_odd_sum hv hq) (i := Fin.last n) (x := x)
    (fun w => by rw [Fin.insertNth_last']; exact hlast n w) 0 w
  rwa [Fin.insertNth_zero'] at h'

/-! ## Expectation values of creation modes, and products with the vacuum -/

/-- **The expectation values of the creation modes**: `⟨u₍₋₁₎ x⟩ = ⟨u⟩ ⟨x⟩`, and `⟨u₍ₘ₎ x⟩ = 0`
for `m ≤ -2`. -/
theorem vacVal_ope_of_neg (u x : 𝒱) {m : ℤ} (hm : m < 0) :
    S.vacVal (S.ope u m x) = if m = -1 then S.vacVal u * S.vacVal x else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
  obtain ⟨N, hN⟩ := S.exists_forall_ope_eq_zero u ![x]
  -- The two-point function has poles only at `z₀ = z₁`.
  have htwo : S.corr 2 (Fin.cons u (Fin.cons x ![])) =
      polarSum N (S.vacVal u • S.corr 1 (Fin.cons x ![]))
        fun _ m => S.corr 1 (Fin.cons (S.ope u m x) ![]) := by
    refine eq_polarSum (S.corr_mem_confRing _ _)
      (Subalgebra.smul_mem _ (S.corr_mem_confRing _ _) _) (fun _ _ => S.corr_mem_confRing _ _)
      (fun _ hr => S.corr_laurentInf_neg _ hr) (S.corr_laurentInf_zero _) (fun j m => ?_)
      fun j m hm => (S.corr 1).map_coord_zero 0 (hN 0 m hm)
    rw [Subsingleton.elim j 0]
    exact S.ope_corr u x ![] m
  have h := S.ope_corr u x ![] (-(k : ℤ) - 1)
  rw [htwo, show -(-(k : ℤ) - 1) - 1 = k by ring, laurentSlot_polarSum_coeff_natCast,
    Fin.sum_univ_zero, add_zero, S.corr_one, S.corr_one, Fin.cons_zero, Fin.cons_zero,
    smul_smul] at h
  refine smul_left_injective ℂ (one_ne_zero (α := MvRat 1)) (h.symm.trans ?_)
  dsimp only
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right hk, ite_eq_right (by omega), zero_smul]

/-- Correlation functions with the vacuum in the second position. -/
private theorem corr_cons_ope_vacuum_eq (u : 𝒱) (m : ℤ) (w : Fin n → 𝒱) :
    S.corr (n + 1) (Fin.cons (S.ope u m S.vacuum) w) =
      (laurentSlot (n + 1) 0 (renameRat (Fin.succAboveEmb 1)
        (S.corr (n + 1) (Fin.cons u w)))).coeff (-m - 1) := by
  rw [← S.ope_corr, ← (S.corr_symm (n + 2)).apply_insertNth_of_cons S.vacuum_parity
    (fun w => S.corr_cons_vacuum w) 1 (Fin.cons u w)]
  have h : (1 : Fin (n + 2)).insertNth S.vacuum (Fin.cons u w : Fin (n + 1) → 𝒱) =
      (Fin.cons u (Fin.cons S.vacuum w : Fin (n + 1) → 𝒱) : Fin (n + 2) → 𝒱) :=
    (Fin.insertNth_succ_cons 0 _ _ _).trans (by rw [Fin.insertNth_zero'])
  rw [h]

/-- The products `u₍ₘ₎ 𝟙`, `m ≥ 0`, have vanishing correlation functions. -/
theorem corr_cons_ope_vacuum_of_nonneg (u : 𝒱) {m : ℤ} (hm : 0 ≤ m) (w : Fin n → 𝒱) :
    S.corr (n + 1) (Fin.cons (S.ope u m S.vacuum) w) = 0 := by
  rw [corr_cons_ope_vacuum_eq, laurentSlot_renameRat_one_coeff_neg _ (by omega)]

/-- The product `u₍₋₁₎ 𝟙` has the same correlation functions as `u`. -/
theorem corr_cons_ope_vacuum (u : 𝒱) (w : Fin n → 𝒱) :
    S.corr (n + 1) (Fin.cons (S.ope u (-1) S.vacuum) w) = S.corr (n + 1) (Fin.cons u w) := by
  rw [corr_cons_ope_vacuum_eq, show -(-1 : ℤ) - 1 = 0 by norm_num,
    laurentSlot_renameRat_one_coeff_zero]

/-- The correlation functions of `u₍₋₂₎ 𝟙` are the derivatives of those of `u`. -/
theorem corr_cons_ope_vacuum_neg_two (u : 𝒱) (w : Fin n → 𝒱) :
    S.corr (n + 1) (Fin.cons (S.ope u (-2) S.vacuum) w) =
      pderivRat 0 (S.corr (n + 1) (Fin.cons u w)) := by
  rw [corr_cons_ope_vacuum_eq, show -(-2 : ℤ) - 1 = 1 by norm_num,
    laurentSlot_renameRat_one_coeff_one]

end CorrelatorSystem

end VOA.SphereCorrelators
