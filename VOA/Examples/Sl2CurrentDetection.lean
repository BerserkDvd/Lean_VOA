/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2DiagonalProjection

/-!
# Detecting states with first positive current modes

The first positive modes of sl₂ generate the positive current algebra.
For a simple affine vacuum algebra, testing only these three modes is
therefore enough to detect nonzero states of strictly positive weight.
-/

namespace VOA.Sl2DiagonalProjection

open AffineVOA Sl2SemiInfinite VacuumMoments DiagonalProjection
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {V : SuperVertexAlgebra M} {k : ℂ} (A : AffineSl2Action V k)

/-- Short notation for the actual current operator. -/
abbrev Jop (i : Fin 3) (n : ℤ) := mode (V.Y (A.current i)) n

theorem Jop_comm (a b : Fin 3) (m n : ℤ) (x : M) :
    Jop A a m (Jop A b n x) - Jop A b n (Jop A a m x) =
      (∑ c, fabc a b c • Jop A c (m+n) x) +
      if m+n = 0 then ((m : ℂ) * k * kappa a b) • x else 0 := by
  have h := congrArg (fun f : Module.End ℂ M => f x) (A.current_comm a b m n)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  unfold Jop
  rw [h]
  split <;> simp

theorem positive_of_one {x : M} (h : ∀ a, Jop A a 1 x = 0)
    (n : ℕ) (i : Fin 3) : Jop A i (n+1) x = 0 := by
  induction n generalizing i with
  | zero => simpa using h i
  | succ n ih =>
    have hc (a b : Fin 3) :
        (∑ c, fabc a b c • Jop A c ((n.succ : ℤ)+1) x) = 0 := by
      have e := Jop_comm A a b ((n : ℤ)+1) 1 x
      rw [ih, h, map_zero, map_zero, sub_zero, ite_eq_right (by omega), add_zero] at e
      simpa only [Nat.cast_succ] using e.symm
    fin_cases i
    · simpa [Fin.sum_univ_three, fabc, two_ne_zero] using hc 2 0
    · simpa [Fin.sum_univ_three, fabc, two_ne_zero] using hc 1 2
    · simpa [Fin.sum_univ_three, fabc] using hc 0 1

variable {W : VertexOperatorAlgebra M} (B : AffineSl2Action W.toPreVertexAlgebra.toSuper k)

theorem weight_one (a : Fin 3) : B.current a ∈ W.grading 1 := by
  have h : B.current a ∈ W.toPreVertexAlgebra.gradingC 1 := B.current_weight a
  simpa only [← W.toPreVertexAlgebra.gradingC_intCast 1, Int.cast_one] using h

theorem eq_zero_of_one {hv : W.vacuum ≠ 0}
    (hs : Separates (nonnegModes W B.current) (bra W hv))
    {x : M} (hx : bra W hv x = 0) (h : ∀ i, Jop B i 1 x = 0) : x = 0 := by
  let S := LinearMap.ker (bra W hv) ⊓
    ⨅ p : Fin 3 × ℕ, LinearMap.ker (Jop B p.1 (p.2+1))
  have mem (v : M) : v ∈ S ↔ bra W hv v = 0 ∧ ∀ n : ℕ, ∀ i, Jop B i (n+1) v = 0 := by
    simp only [S, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_iInf]
    exact ⟨fun e => ⟨e.1, fun n i => e.2 (i,n)⟩, fun e => ⟨e.1, fun p => e.2 _ _⟩⟩
  have e : S = ⊥ := by
    refine hs S ?_ inf_le_left
    rintro ⟨i,n⟩ v hmem
    obtain ⟨_, hp⟩ := (mem v).mp hmem
    change Jop B i (n : ℤ) v ∈ S
    cases n with
    | succ n => rw [Nat.cast_succ, hp]; exact S.zero_mem
    | zero =>
      rw [Nat.cast_zero, mem]
      refine ⟨bra_zero_mode hv (weight_one B i) v, ?_⟩
      intro n j
      have e := Jop_comm B j i ((n : ℤ)+1) 0 v
      simp only [add_zero, hp, map_zero, sub_zero, smul_zero, Finset.sum_const_zero,
        ite_eq_right (by omega : (n : ℤ)+1 ≠ 0)] at e
      exact e
  have hx' := (mem x).mpr ⟨hx, positive_of_one B h⟩
  rwa [e, Submodule.mem_bot] at hx'

/-- To prove equality at a strictly positive weight, compare the first current modes. -/
theorem eq_zero_weight {hv : W.vacuum ≠ 0}
    (hs : Separates (nonnegModes W B.current) (bra W hv))
    {x : M} {d : ℤ} (hd : 0 < d) (hx : x ∈ W.grading d)
    (h : ∀ i, Jop B i 1 x = 0) : x = 0 :=
  eq_zero_of_one B hs (bra_vanish W hv hd.ne' hx) h

end
end VOA.Sl2DiagonalProjection
