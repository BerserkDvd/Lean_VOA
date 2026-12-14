/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.RootTrace
import VOA.AffineGeneral.Simple
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.CartanExists

/-!
# Casimir traces from one sl₂ triple

For a finite-dimensional representation of a simple complex Lie algebra,
the trace form is proportional to any fixed nondegenerate invariant form.
Evaluating on one coroot and comparing with the adjoint representation
gives a rational nonnegative ratio, independently of the normalization
of the form. A zero ratio forces the whole representation to vanish.

The trace ratio is the Andreev–Vinberg–Elashvili index. See Panyushev,
Definition 2, and Notes/BRSTReferences.md. This argument needs neither
a table of indices nor a choice of long-root normalization.
-/

namespace VOA.AffineGeneral.SimpleTrace
open LieAlgebra LieModule Module
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsSimple ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LieData κ ι)
  {M : Type*} [AddCommGroup M] [Module ℂ M] (R : 𝔤 →ₗ⁅ℂ⁆ End ℂ M)

/-- Simplicity supplies the triple. No choice of root datum is required. -/
theorem exists_triple (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [LieAlgebra.IsSimple ℂ 𝔤] : ∃ h e f : 𝔤, IsSl2Triple h e f := by
  obtain ⟨a, ha⟩ := exists_isCartanSubalgebra_engel ℂ 𝔤
  let H := LieSubalgebra.engel ℂ a
  have : H.IsCartanSubalgebra := ha
  by_cases h : ∃ α : Weight ℂ H 𝔤, α.IsNonZero
  · obtain ⟨α, hα⟩ := h
    obtain ⟨t, e, f, ht, _⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    exact ⟨t, e, f, ht⟩
  have top : H.toLieSubmodule = ⊤ := by
    rw [eq_top_iff, ← cartan_sup_iSup_rootSpace_eq_top H, sup_le_iff]
    exact ⟨le_rfl, iSup_le fun α => iSup_le fun hα => (h ⟨α, hα⟩).elim⟩
  have mem (x : 𝔤) : x ∈ H := by
    rw [← LieSubalgebra.mem_toLieSubmodule, top]
    exact LieSubmodule.mem_top _
  exfalso
  apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := 𝔤)
  exact ⟨fun x y => congrArg Subtype.val (trivial_lie_zero H H ⟨x, mem x⟩ ⟨y, mem y⟩)⟩

omit [FiniteDimensional ℂ 𝔤] in
private theorem ideal_top {I : LieIdeal ℂ 𝔤} {x : 𝔤} (hx : x ∈ I) (hn : x ≠ 0) : I = ⊤ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with h | h
  · rw [h] at hx
    exact (hn ((LieSubmodule.mem_bot x).mp hx)).elim
  exact h

variable [FiniteDimensional ℂ M]

omit [FiniteDimensional ℂ 𝔤] in
/-- The sl₂ trace test detects the kernel of the entire representation. -/
theorem triple_trace {h e f : 𝔤} (t : IsSl2Triple h e f) :
    (∃ n : ℕ, LinearMap.trace ℂ M (R h ^ 2) = n) ∧
    (LinearMap.trace ℂ M (R h ^ 2) = 0 → ∀ a, R a = 0) := by
  have ef := R.map_lie e f
  have he := R.map_lie h e
  have hf := R.map_lie h f
  rw [t.lie_e_f] at ef
  rw [t.lie_h_e_nsmul, map_nsmul] at he
  rw [t.lie_h_f_nsmul, map_neg, map_nsmul] at hf
  obtain ⟨s, z⟩ := RootTrace.square (R e) (R f) (R h)
    (fun x => LinearMap.congr_fun ef.symm x)
    (fun x => by
      rw [neg_smul, two_smul]
      exact LinearMap.congr_fun (by simpa only [two_smul] using hf.symm :
        ⁅R h, R f⁆ = -(R f + R f)) x)
    (fun x => by
      rw [two_smul]
      exact LinearMap.congr_fun (by simpa only [two_smul] using he.symm :
        ⁅R h, R e⁆ = R e + R e) x)
  refine ⟨s, fun hz a => LieHom.mem_ker.mp ?_⟩
  rw [ideal_top (LieHom.mem_ker.mpr (z hz).2.2) t.h_ne_zero]
  exact LieSubmodule.mem_top _


omit [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ M] in
private theorem trace_invariant (x a y : 𝔤) :
    LinearMap.trace ℂ M (R ⁅x, a⁆ * R y) = LinearMap.trace ℂ M (R x * R ⁅a, y⁆) := by
  rw [R.map_lie, R.map_lie]
  change LinearMap.trace ℂ M ((R x * R a - R a * R x) * R y) =
    LinearMap.trace ℂ M (R x * (R a * R y - R y * R a))
  rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc,
    LinearMap.trace_mul_comm ℂ (R a) (R x * R y), mul_assoc]

omit [FiniteDimensional ℂ M] in
include D in
/-- Invariant trace forms on a simple algebra are scalar multiples of κ. -/
theorem proportional :
    ∃ c : ℂ, ∀ x y, LinearMap.trace ℂ M (R x * R y) = c * κ x y := by
  have := LieAlgebra.IsSimple.nontrivial ℂ 𝔤
  let T : End ℂ 𝔤 :=
    { toFun := fun x => ∑ i, LinearMap.trace ℂ M (R x * R (D.dual i)) • D.basis i
      map_add' := by intros; simp [add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_smul, Finset.smul_sum] }
  have pair (x y : 𝔤) : κ (T x) y = LinearMap.trace ℂ M (R x * R y) := by
    rw [dual_expand D.invariant D.basis D.dual D.pair y]
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_eq_pair D.basis D.dual D.pair]
    simp [T, Finsupp.single_apply]
  obtain ⟨c, hc⟩ := End.exists_eigenvalue T
  let I : LieIdeal ℂ 𝔤 :=
    { carrier := {x | ∀ y, LinearMap.trace ℂ M (R x * R y) = c * κ x y}
      zero_mem' := by intro y; simp
      add_mem' := by
        intro x z hx hz y
        rw [map_add, add_mul, map_add, hx y, hz y, map_add, LinearMap.add_apply, mul_add]
      smul_mem' := by
        intro a x hx y
        rw [map_smul, smul_mul_assoc, map_smul, hx y, map_smul, LinearMap.smul_apply]
        simp only [smul_eq_mul]
        ring
      lie_mem := by
        intro a x hx y
        rw [← lie_skew, map_neg, neg_mul, map_neg, trace_invariant, hx, map_neg,
          LinearMap.neg_apply, D.invariant.invariant, mul_neg] }
  obtain ⟨v, hv, hn⟩ := hc.exists_hasEigenvector
  have hvI : v ∈ I := by
    intro y
    rw [← pair, End.mem_eigenspace_iff.mp hv, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨c, fun x => ?_⟩
  change x ∈ I
  rw [ideal_top hvI hn]
  exact LieSubmodule.mem_top _


/-- The order of the factors agrees with the normal-ordered current formula. -/
def casimir : End ℂ M := ∑ i, R (D.dual i) * R (D.basis i)

omit [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ M] in
theorem casimir_apply (x : M) :
    casimir D R x = ∑ i, R (D.dual i) (R (D.basis i) x) := by
  simp [casimir]

omit [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ M] in
private theorem contract {c : ℂ} (hc : ∀ x y, LinearMap.trace ℂ M (R x * R y) = c * κ x y) :
    LinearMap.trace ℂ M (casimir D R) = c * finrank ℂ 𝔤 := by
  rw [casimir, map_sum, finrank_eq_card_basis D.basis]
  simp_rw [hc, fun i => D.invariant.symm (D.dual i) (D.basis i), D.pair]
  simp [mul_comm]

theorem adjoint_trace (x y : 𝔤) :
    LinearMap.trace ℂ 𝔤 (toEnd ℂ 𝔤 𝔤 x * toEnd ℂ 𝔤 𝔤 y) = 2 * D.h * κ x y := by
  have := LieAlgebra.IsSimple.nontrivial ℂ 𝔤
  obtain ⟨s, hs⟩ := proportional D (toEnd ℂ 𝔤 𝔤)
  have h : casimirOp D.basis D.dual = (2 * D.h) • LinearMap.id := by
    ext z
    rw [casimirOp_apply]
    exact D.casimir z
  have eq : s * finrank ℂ 𝔤 = 2 * D.h * finrank ℂ 𝔤 := by
    rw [← contract D _ hs]
    calc
      _ = LinearMap.trace ℂ 𝔤 (casimirOp D.basis D.dual) := by
        rw [casimir, casimirOp, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => LinearMap.trace_mul_comm ℂ _ _
      _ = _ := by rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]
  rw [hs, mul_right_cancel₀ (Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := 𝔤)).ne') eq]

private theorem adjoint_denominator {a b c : 𝔤} (t : IsSl2Triple a b c) :
    ∃ q : ℕ, q ≠ 0 ∧ 2 * D.h * κ a a = q := by
  obtain ⟨⟨q, hq⟩, hz⟩ := triple_trace (toEnd ℂ 𝔤 𝔤) t
  refine ⟨q, fun e => ?_, by rw [← adjoint_trace, ← sq, hq]⟩
  rw [e, Nat.cast_zero] at hq
  apply t.h_ne_zero
  rw [← t.lie_e_f]
  exact LinearMap.congr_fun (hz hq b) c

/-- The adjoint Casimir of a simple complex Lie algebra never vanishes. -/
theorem h_ne : D.h ≠ 0 := by
  obtain ⟨a, b, c, t⟩ := exists_triple 𝔤
  obtain ⟨q, hq, he⟩ := adjoint_denominator D t
  intro h
  exact hq (Nat.cast_eq_zero (R := ℂ) |>.mp (by simpa [h] using he.symm))

/-- Compare the Casimir trace with the adjoint trace using the same triple. -/
theorem trace_ratio :
    ∃ p q : ℕ, q ≠ 0 ∧
      (q : ℂ) * LinearMap.trace ℂ M (casimir D R) = 2 * D.h * p * finrank ℂ 𝔤 ∧
      (p = 0 → ∀ a, R a = 0) := by
  obtain ⟨a, b, c, t⟩ := exists_triple 𝔤
  obtain ⟨q, hq, eq⟩ := adjoint_denominator D t
  obtain ⟨⟨p, hp⟩, hz⟩ := triple_trace R t
  obtain ⟨s, hs⟩ := proportional D R
  refine ⟨p, q, hq, ?_, fun h => hz (by rw [hp, h, Nat.cast_zero])⟩
  rw [contract D R hs, ← eq, ← hp, sq, hs]
  ring

end
end VOA.AffineGeneral.SimpleTrace
