/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixEndpointPair
import VOA.Examples.SimpleCurrentProjection

/-!
# Graded endpoint coefficients and their vacuum projections

Both tensor factors may carry additional fields. No grading bound
on the diagonal invariants is assumed.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear
open scoped TensorProduct
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "tr" => Matrix.trace

open VacuumCurrents DiagonalProjection VacuumMoments
variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {k l : ℂ} (Z : VertexOperatorAlgebra V) (W : VertexOperatorAlgebra U)
  (J : VacuumCurrents (form ι) k Z.vacuum) (B : VacuumCurrents (form ι) l W.vacuum)
local notation "G" => Z.toPreVertexAlgebra.toSuper.grading
local notation "H" => W.toPreVertexAlgebra.toSuper.grading

def Homogeneous (F : ℕ → M →ₗ[ℂ] V) : Prop :=
  ∀ d : ℕ, ∀ X, F d X ∈ G (d : ℂ)

def Raises : Prop :=
  ∀ (r : ℕ) (a : S) (n : ℕ) (y : V), y ∈ G n → J.op (-(r : ℤ)) a y ∈ G ((n:ℂ)+r)

theorem raises_of_current (hr : Realized Z.toPreVertexAlgebra.toSuper J) (h1 : WeightOne Z J) :
    Raises Z J := by
  intro r a n y hy
  simpa using current_shift Z J hr h1 (-(r : ℤ)) a n y hy

section
variable [Nonempty ι]

theorem lift_grade (h : Raises Z J) : Homogeneous Z (lift J) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro X
    cases d with
    | zero =>
      rw [lift_zero, Nat.cast_zero]
      exact Submodule.smul_mem _ _ Z.toPreVertexAlgebra.toSuper.vacuum_mem
    | succ d =>
      rw [lift, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sum_apply]
      apply Submodule.neg_mem
      refine Submodule.sum_mem _ fun r hr => ?_
      rw [step_apply]
      refine Submodule.sum_mem _ fun p _ => ?_
      have hr' := Finset.mem_range.mp hr
      have e : ((d+1 : ℕ) : ℂ) = ((d-r : ℕ) : ℂ) + ((r+1 : ℕ) : ℂ) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [e]
      exact h _ _ _ _ (ih (d-r) (by omega) _)

theorem companion_grade (h : Raises Z J) : Homogeneous Z (companion J) := by
  have ht : Raises Z (twist J) := fun r a n y hy => h r (outer a) n y hy
  exact fun d X => lift_grade Z _ ht d _

theorem coefficient_grade (h : Raises Z J) (F : ℕ → M →ₗ[ℂ] U)
    (hg : Homogeneous W F) (d : ℕ) :
    coefficient J F d ∈ (ambient Z W).grading (d : ℂ) := by
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun r hr => ?_
  rw [pair]
  refine Submodule.sum_mem _ fun p _ => ?_
  have le : r ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have hy := hg (d-r) (unit p.swap)
  rw [Nat.cast_sub le] at hy
  exact TensorVA.tmul_mem_tenGrading Z.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
    (lift_grade Z J h r (unit p)) hy

theorem graded_bra (hv : Z.vacuum ≠ 0) (n : ℕ) (hn : n ≠ 0)
    (y : V) (hy : y ∈ G n) : bra Z hv y = 0 := by
  refine bra_vanish Z hv (n := n) (by exact_mod_cast hn) ?_
  rw [← Z.toPreVertexAlgebra.gradingC_intCast, Int.cast_natCast]
  exact hy

/-- The leading fermionic term is the exact first vacuum coefficient
of the contracted series at every level. -/
theorem coefficient_project (h : Raises Z J) (hv : Z.vacuum ≠ 0)
    (F : ℕ → M →ₗ[ℂ] U) (d : ℕ) :
    project (bra Z hv) (coefficient J F d) = N⁻¹ • F d 1 := by
  rw [coefficient, map_smul, map_sum, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.zero_lt_succ d))]
  · simp only [pair, map_sum, project_tmul, lift_zero, map_smul, bra_vacuum,
      smul_eq_mul, mul_one, Nat.sub_zero]
    have e := congrArg (F d) (expand_dual (1 : M))
    simp only [map_sum, map_smul, one_mul] at e
    rw [e]
  · intro r _ hr
    simp only [pair, map_sum, project_tmul, graded_bra Z hv r hr _ (lift_grade Z J h r _),
      zero_smul, Finset.sum_const_zero]

end

/-- A concrete construction with no endpoint family supplied as input. -/
theorem paired_piece [Nontrivial ι] (h : Raises Z J) (g : Raises W B)
    (hk : Regular ι k) (hl : Regular ι l) (d : ℕ) :
    coefficient J (companion B) d ∈ piece (ambient Z W) (J.tensor B) d :=
  ⟨coefficient_grade Z W J h _ (companion_grade W B g) d,
    coefficient_mem J B _ hk (companion_moving B hl) d⟩

omit [DecidableEq ι] in
theorem regular_exceptions : {k : ℂ | ¬ Regular ι k}.Countable := by
  have t := (Set.countable_range fun d : ℕ => N / (d : ℂ) - N).insert (-N)
  apply t.mono
  intro k hk
  change ¬ Regular ι k at hk
  unfold Regular at hk
  push Not at hk
  obtain ⟨d,hd,h⟩ := hk
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hz : k + N = 0
  · exact Or.inl (eq_neg_of_add_eq_zero_left hz)
  refine Or.inr ⟨d, ?_⟩
  have e : d * (k+N) - N = 0 := h (mul_ne_zero hn hz)
  field_simp
  linear_combination -e

/-- In a separated module the homogeneous moving endpoint is unique.
Agreement through degree d makes the next difference a primary. -/
theorem moving_unique [Nontrivial ι] (hv : Z.vacuum ≠ 0)
    (hs : Separates (fun p : S × ℕ => J.op p.2 p.1) (bra Z hv))
    (F T : ℕ → M →ₗ[ℂ] V) (hf : Moving J F) (ht : Moving J T)
    (gf : Homogeneous Z F) (gt : Homogeneous Z T) : F = T := by
  funext d
  induction d with
  | zero =>
    exact LinearMap.ext fun X => (hf.initial X).trans (ht.initial X).symm
  | succ d ih =>
    let R := F (d+1) - T (d+1)
    have bot : LinearMap.range R = ⊥ := by
      apply hs
      · rintro ⟨x,m⟩ _ ⟨X,rfl⟩
        change J.op m x (R X) ∈ LinearMap.range R
        cases m with
        | zero =>
          refine ⟨orbit x X, ?_⟩
          simp only [R, Nat.cast_zero, LinearMap.sub_apply, map_sub, hf.zero _ _ _, ht.zero _ _ _]
        | succ m =>
          have h1 (a : S) : J.op 1 a (R X) = 0 := by
            simp only [R, LinearMap.sub_apply, map_sub, hf.one, ht.one, ih, sub_self]
          rw [J.positive_of_one (data ι) card_ne h1 _ (by omega)]
          exact Submodule.zero_mem _
      · rintro _ ⟨X,rfl⟩
        exact graded_bra Z hv (d+1) (by omega) _ (Submodule.sub_mem _ (gf _ X) (gt _ X))
    exact sub_eq_zero.mp (LinearMap.range_eq_bot.mp bot)

theorem simple_companion_unique [Nontrivial ι]
    (hk : k + N ≠ 0) (hr : Regular ι k)
    (F : ℕ → M →ₗ[ℂ] (Vacuum (data ι) k ⧸ maxIdeal (data ι) k hk))
    (hf : Moving (simple (data ι) k hk) F)
    (gf : Homogeneous (simpleVOA (data ι) k hk) F) :
    F = companion (simple (data ι) k hk) :=
  moving_unique _ _ (simpleVOA_isSimple (data ι) k hk).vacuum_ne_zero
    (simple_separates (data ι) k hk) F _ hf (companion_moving _ hr) gf
    (companion_grade _ _ (raises_of_current _ _ (simple_realized (data ι) k hk)
      (simple_weightOne (data ι) k hk)))

end
end VOA.AffineGeneral.MatrixCurrent
