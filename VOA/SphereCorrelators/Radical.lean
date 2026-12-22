/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.InvariantFormRadical
import VOA.SphereCorrelators.OperatorProduct

/-!
# States with vanishing correlation functions

The radical of a vacuum functional `ω` consists of the states `x` all of whose correlation
functions vanish.  It is already determined by the two-point functions, that is by the numbers
`ω(x₍ₖ₎ y)`, and it is the largest ideal annihilated by `ω`.  For a vertex operator algebra it is
the maximal ideal, so that the algebra is simple exactly when the two-point functions are
nondegenerate.  Unlike the corresponding statement for the invariant bilinear form, this needs no
assumption on `L₁ 𝒱₁`.  If a family of states generates the algebra, their modes and the vacuum
suffice to test whether a state belongs to the maximal ideal; see
`VacuumMoments.ker_probe_eq_maxGradedIdeal` in `Core.MomentQuotient`.

## Main declarations

* `correlatorRadical ω` — the states whose insertion makes all correlation functions vanish.
* `mem_correlatorRadical_iff`, `mem_correlatorRadical_iff_sphereCorr_two` — it is determined by the
  numbers `ω(x₍ₖ₎ y)`, and by the two-point functions.
* `smul_mem_correlatorRadical_left`, `smul_mem_correlatorRadical_right` — it is a two-sided ideal.
* `le_correlatorRadical` — it is the largest ideal annihilated by `ω`.
* `isSimple_iff_correlatorRadical_eq_bot`, `isSimple_iff_sphereCorr_two` — **a vertex operator
  algebra is simple if and only if its two-point functions are nondegenerate.**
* `exists_linearMap_of_sphereCorr_map` — **a surjective map that preserves correlation functions is
  a homomorphism, if the radical of the target vanishes.**

## References

* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras and
  modules*, Mem. Amer. Math. Soc. 494 (1993).
* H. Li, *Symmetric invariant bilinear forms on vertex operator algebras*, J. Pure Appl. Algebra 96
  (1994), 279–297.
-/

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V)
  {n : ℕ}

/-! ## The radical -/

/-- The states `x` such that all correlation functions `⟨x(z₀) v₀(z₁) ⋯⟩` vanish. -/
noncomputable def correlatorRadical : Submodule ℂ 𝒱 where
  carrier := {x | ∀ (n : ℕ) (v : Fin n → 𝒱), sphereCorr ω (n + 1) (Fin.cons x v) = 0}
  zero_mem' n v := (sphereCorr ω (n + 1)).map_coord_zero 0 rfl
  add_mem' hx hy n v := by rw [MultilinearMap.cons_add, hx, hy, add_zero]
  smul_mem' c x hx n v := by rw [MultilinearMap.cons_smul, hx, smul_zero]

variable {ω}

theorem mem_correlatorRadical {x : 𝒱} : x ∈ correlatorRadical ω ↔
    ∀ (n : ℕ) (v : Fin n → 𝒱), sphereCorr ω (n + 1) (Fin.cons x v) = 0 := Iff.rfl

/-- **The radical is determined by the two-point functions.** -/
theorem mem_correlatorRadical_iff_sphereCorr_two {x : 𝒱} :
    x ∈ correlatorRadical ω ↔ ∀ y : 𝒱, sphereCorr ω 2 ![x, y] = 0 := by
  refine ⟨fun h y => h 1 ![y], fun h n v => sphereCorr_eq_zero_iff.mpr fun k => ?_⟩
  rw [modeWord_cons, ← modeWord_pair]
  exact sphereCorr_eq_zero_iff.mp (h _) _

/-- The radical is determined by the numbers `ω(x₍ₖ₎ y)`. -/
theorem mem_correlatorRadical_iff {x : 𝒱} :
    x ∈ correlatorRadical ω ↔ ∀ (k : ℤ) (y : 𝒱), ω (V.smul x k y) = 0 := by
  refine ⟨fun h k y => ?_, fun h n v => sphereCorr_eq_zero_iff.mpr fun k => ?_⟩
  · rw [← modeWord_pair]
    exact sphereCorr_eq_zero_iff.mp (mem_correlatorRadical_iff_sphereCorr_two.mp h y) _
  · rw [modeWord_cons]
    exact h _ _

/-- The radical does not contain the vacuum. -/
theorem vacuum_notMem_correlatorRadical : V.vacuum ∉ correlatorRadical ω := fun h => by
  have h1 := mem_correlatorRadical_iff.mp h (-1) V.vacuum
  rw [ω.map_smul_neg_one, ω.apply_vacuum, mul_one] at h1
  exact one_ne_zero h1

/-! ## The radical is an ideal -/

/-- **A correlation function vanishes if any of its states lies in the radical.** -/
theorem sphereCorr_eq_zero_of_mem_correlatorRadical {v : Fin n → 𝒱} (i : Fin n)
    (hi : v i ∈ correlatorRadical ω) : sphereCorr ω n v = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h := (sphereCorr_isKoszulSymmetric ω (n + 1)).apply_insertNth_eq_zero
      (fun q v hv hq => sphereCorr_eq_zero_of_odd_sum ω hv hq) (i := 0) (x := v i)
      (fun w => by rw [Fin.insertNth_zero']; exact hi n w) i (i.removeNth v)
    rwa [Fin.insertNth_self_removeNth] at h

/-- The products `x₍ₘ₎ y` with `x` in the radical lie in the radical. -/
theorem smul_mem_correlatorRadical_left {x : 𝒱} (hx : x ∈ correlatorRadical ω) (m : ℤ) (y : 𝒱) :
    V.smul x m y ∈ correlatorRadical ω := fun n v => by
  rw [← sphereCorr_laurentSlot_zero, hx, map_zero, HahnSeries.coeff_zero]

/-- The products `y₍ₘ₎ x` with `x` in the radical lie in the radical. -/
theorem smul_mem_correlatorRadical_right (y : 𝒱) (m : ℤ) {x : 𝒱} (hx : x ∈ correlatorRadical ω) :
    V.smul y m x ∈ correlatorRadical ω := fun n v => by
  rw [← sphereCorr_laurentSlot_zero,
    sphereCorr_eq_zero_of_mem_correlatorRadical (v := Fin.cons y (Fin.cons x v)) 1 hx, map_zero,
    HahnSeries.coeff_zero]

/-- The radical is determined by the numbers `ω(y₍ₖ₎ x)`. -/
theorem mem_correlatorRadical_iff_right {x : 𝒱} :
    x ∈ correlatorRadical ω ↔ ∀ (y : 𝒱) (k : ℤ), ω (V.smul y k x) = 0 := by
  refine ⟨fun h y k => ?_, fun h => mem_correlatorRadical_iff.mpr fun k y => ?_⟩
  · have h1 := mem_correlatorRadical_iff.mp (smul_mem_correlatorRadical_right y k h) (-1) V.vacuum
    rwa [ω.map_smul_neg_one, ω.apply_vacuum, mul_one] at h1
  · rw [ω.map_smul_symm' x y k, h, mul_zero]

/-- **The radical is the largest ideal annihilated by `ω`.** -/
theorem le_correlatorRadical {I : Submodule ℂ 𝒱} (hω : ∀ x ∈ I, ω x = 0)
    (hI : ∀ (u : 𝒱) (m : ℤ), ∀ x ∈ I, V.smul u m x ∈ I) : I ≤ correlatorRadical ω :=
  fun x hx => mem_correlatorRadical_iff_right.mpr fun y k => hω _ (hI y k x hx)

/-! ## Simple vertex operator algebras -/

section Simple

variable (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)

/-- **For a vertex operator algebra, the radical is the maximal ideal.** -/
theorem correlatorRadical_ofVOA :
    correlatorRadical (VacuumFunctional.ofVOA W hne) = QuotVOA.maxGradedIdeal W := by
  refine le_antisymm (QuotVOA.le_maxGradedIdeal'
      (fun u _ m hx => smul_mem_correlatorRadical_right (V := W.toSuper.toSuperNearVOA) u m hx)
      vacuum_notMem_correlatorRadical)
    (le_correlatorRadical (fun x hx => ?_) fun u m x hx =>
      QuotVOA.maxGradedIdeal_isIdeal W u x m hx)
  -- A proper graded ideal has no component of weight zero.
  have hker : (⨆ (n : ℤ) (_ : n ≠ 0), W.grading n) ≤ LinearMap.ker (vacCoord W hne) :=
    iSup₂_le fun n hn y hy => vacCoord_of_mem_ne W hne hn hy
  exact hker (QuotVOA.le_iSup_ne_zero (QuotVOA.maxGradedIdeal_isGradedIdeal W)
    (QuotVOA.vacuum_not_mem_maxGradedIdeal W hne) hx)

/-- **A vertex operator algebra is simple if and only if its radical vanishes.** -/
theorem isSimple_iff_correlatorRadical_eq_bot :
    W.IsSimple ↔ correlatorRadical (VacuumFunctional.ofVOA W hne) = ⊥ := by
  rw [correlatorRadical_ofVOA W hne]
  refine ⟨fun h => ?_, fun h => ⟨fun ht => ?_, fun I hI => ?_⟩⟩
  · refine (h.2 _ (QuotVOA.maxGradedIdeal_isIdeal W)).resolve_right fun ht => ?_
    exact QuotVOA.vacuum_not_mem_maxGradedIdeal W hne (ht ▸ Submodule.mem_top)
  · exact hne ((Submodule.eq_bot_iff _).mp ht _ Submodule.mem_top)
  · by_cases hv : W.vacuum ∈ I
    · refine .inr (eq_top_iff.mpr fun x _ => ?_)
      have hx := hI x W.vacuum (-1) hv
      rwa [show W.smul x (-1) W.vacuum = x from (W.creation x).1] at hx
    · exact .inl (le_bot_iff.mp (h ▸ QuotVOA.le_maxGradedIdeal' hI hv))

/-- **A vertex operator algebra is simple if and only if its two-point functions are
nondegenerate.** -/
theorem isSimple_iff_sphereCorr_two : W.IsSimple ↔
    ∀ x : 𝒱, (∀ y : 𝒱, sphereCorr (VacuumFunctional.ofVOA W hne) 2 ![x, y] = 0) → x = 0 := by
  rw [isSimple_iff_correlatorRadical_eq_bot W hne, Submodule.eq_bot_iff]
  exact forall_congr' fun x => imp_congr_left mem_correlatorRadical_iff_sphereCorr_two

/-- If `L₁ 𝒱₁ = 0`, the radical is also the radical of the canonical invariant bilinear form. -/
theorem correlatorRadical_ofVOA_eq_leftRadical (hqp : ∀ v ∈ W.grading 1, W.L 1 v = 0) :
    correlatorRadical (VacuumFunctional.ofVOA W hne) =
      VertexOperatorAlgebra.InvariantForm.leftRadical (canonicalInvariantForm hne hqp) := by
  rw [correlatorRadical_ofVOA W hne, LiRadical.leftRadical_canonical_eq_maxGradedIdeal hne hqp]

end Simple

/-! ## Correlation functions determine the products -/

/-- If the radical vanishes, a state is determined by its correlation functions. -/
theorem eq_of_sphereCorr_cons_eq (hω : correlatorRadical ω = ⊥) {x y : 𝒱}
    (h : ∀ (n : ℕ) (v : Fin n → 𝒱),
      sphereCorr ω (n + 1) (Fin.cons x v) = sphereCorr ω (n + 1) (Fin.cons y v)) : x = y := by
  rw [← sub_eq_zero, ← Submodule.mem_bot ℂ, ← hω]
  intro n v
  have hsub := DFunLike.congr_fun ((sphereCorr ω (n + 1)).curryLeft.map_sub x y) v
  rw [sub_apply, MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply,
    MultilinearMap.curryLeft_apply, h, sub_self] at hsub
  exact hsub

/-- **A surjective map that preserves the correlation functions is a homomorphism, if the radical of
the target vanishes.**  This is a converse of `sphereCorr_map`. -/
theorem exists_linearMap_of_sphereCorr_map {𝒱₁ 𝒱₂ : Type*} [AddCommGroup 𝒱₁] [Module ℂ 𝒱₁]
    [AddCommGroup 𝒱₂] [Module ℂ 𝒱₂] {V₁ : SuperNearVOA 𝒱₁} {V₂ : SuperNearVOA 𝒱₂}
    {ω₁ : VacuumFunctional V₁} {ω₂ : VacuumFunctional V₂} (hω₂ : correlatorRadical ω₂ = ⊥)
    {f : 𝒱₁ → 𝒱₂} (hf : Function.Surjective f)
    (h : ∀ (n : ℕ) (v : Fin n → 𝒱₁), sphereCorr ω₂ n (f ∘ v) = sphereCorr ω₁ n v) :
    ∃ g : 𝒱₁ →ₗ[ℂ] 𝒱₂, ⇑g = f ∧ g V₁.vacuum = V₂.vacuum ∧
      ∀ (u : 𝒱₁) (m : ℤ) (x : 𝒱₁), g (V₁.smul u m x) = V₂.smul (g u) m (g x) := by
  have hcons (x : 𝒱₁) (n : ℕ) (v : Fin n → 𝒱₁) :
      sphereCorr ω₂ (n + 1) (Fin.cons (f x) (f ∘ v)) = sphereCorr ω₁ (n + 1) (Fin.cons x v) := by
    rw [← Fin.comp_cons, h]
  have heq {y z : 𝒱₂} (hyz : ∀ (n : ℕ) (v : Fin n → 𝒱₁),
      sphereCorr ω₂ (n + 1) (Fin.cons y (f ∘ v)) = sphereCorr ω₂ (n + 1) (Fin.cons z (f ∘ v))) :
      y = z :=
    eq_of_sphereCorr_cons_eq hω₂ fun n v => by
      obtain ⟨v, rfl⟩ := hf.comp_left v
      exact hyz n v
  have hadd (x y : 𝒱₁) : f (x + y) = f x + f y := heq fun n v => by
    rw [hcons, MultilinearMap.cons_add, MultilinearMap.cons_add, hcons, hcons]
  have hsmul (c : ℂ) (x : 𝒱₁) : f (c • x) = c • f x := heq fun n v => by
    rw [hcons, MultilinearMap.cons_smul, MultilinearMap.cons_smul, hcons]
  have hvac : f V₁.vacuum = V₂.vacuum := heq fun n v => by
    rw [hcons, sphereCorr_cons_vacuum, sphereCorr_cons_vacuum, h]
  have hmode (u : 𝒱₁) (m : ℤ) (x : 𝒱₁) : f (V₁.smul u m x) = V₂.smul (f u) m (f x) :=
    heq fun n v => by
      rw [hcons, ← sphereCorr_laurentSlot_zero, ← sphereCorr_laurentSlot_zero, ← Fin.comp_cons,
        ← Fin.comp_cons, h]
  exact ⟨⟨⟨f, hadd⟩, hsmul⟩, rfl, hvac, hmode⟩

end VOA.SphereCorrelators
