/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.BorcherdsIdentity
import VOA.Core.DeformationLiftedModes
import VOA.Core.QuotientVOA
import VOA.Modules.FiniteGenerationProof

/-!
# The commutant of a family of states

The nonnegative modes of the given states cut out the commutant. The Jacobi
commutator formula turns this test into commutation of *all* modes, so it is
symmetric. The commutant is closed under products and contains the vacuum.
Homogeneous test states give one sufficient criterion for a graded commutant.

The ambient conformal vector generally lies outside this subspace.
For one state this recovers `DMCOne.commutant`, as proved in
`VOA.Classification.COne.HeisenbergCoset`.

See Frenkel and Zhu, *Vertex operator algebras associated to representations
of affine and Virasoro algebras* (1992).
-/

namespace VOA.ModeCommutant

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (W : VertexOperatorAlgebra V) (S : Set V)

/-- States whose OPE with every member of `S` is regular. -/
def commutant : Submodule ℂ V where
  carrier := {x | ∀ a ∈ S, ∀ n : ℤ, 0 ≤ n → W.smul a n x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy a ha n hn
    rw [PreVertexAlgebra.smul_add_right, hx a ha n hn, hy a ha n hn, add_zero]
  smul_mem' := by
    intro c x hx a ha n hn
    rw [PreVertexAlgebra.smul_smul_right, hx a ha n hn, smul_zero]

variable {W S} {x y a : V}

theorem mem_iff : x ∈ commutant W S ↔ ∀ a ∈ S, ∀ n : ℤ, 0 ≤ n → W.smul a n x = 0 :=
  Iff.rfl

theorem antitone (W : VertexOperatorAlgebra V) : Antitone (commutant W) :=
  fun _ _ h _ hx a ha => hx a (h ha)

theorem vacuum_mem (W : VertexOperatorAlgebra V) (S : Set V) : W.vacuum ∈ commutant W S :=
  fun a _ _ hn => W.smul_vacuum_nonneg a hn

/-- The local test on a state detects commutation as endomorphisms of the entire VOA. -/
theorem regular_iff_commute :
    (∀ n : ℤ, 0 ≤ n → W.smul a n x = 0) ↔
      ∀ m n : ℤ, Commute (mode (W.Y a) m) (mode (W.Y x) n) := by
  constructor
  · intro h m n
    obtain ⟨N, hN⟩ := W.jacobi_commutator a x m n
    rw [Ring.lie_def] at hN
    apply sub_eq_zero.mp
    rw [hN]
    exact Finset.sum_eq_zero fun j _ => by
      rw [h _ (Int.natCast_nonneg _), map_zero, mode_zero, smul_zero]
  · intro h n hn
    have e : W.smul a n (W.smul x (-1) W.vacuum) =
        W.smul x (-1) (W.smul a n W.vacuum) :=
      DFunLike.congr_fun (h n (-1)).eq W.vacuum
    rwa [PreVertexAlgebra.smul_vacuum_neg_one, W.smul_vacuum_nonneg a hn,
      PreVertexAlgebra.smul_zero_right] at e

/-- Orthogonality for the singular OPE is symmetric. -/
theorem swap (hx : x ∈ commutant W S) (ha : a ∈ S) : a ∈ commutant W {x} := by
  rintro _ rfl n hn
  exact regular_iff_commute.mpr
    (fun i j => (regular_iff_commute.mp (hx a ha) j i).symm) n hn

/-- Taking commutants defines an antitone Galois connection on sets of states. -/
theorem subset_commutant_iff {T : Set V} :
    T ⊆ (commutant W S : Set V) ↔ S ⊆ (commutant W T : Set V) := by
  constructor <;> intro h x hx a ha <;> exact swap (h ha) hx a (Set.mem_singleton _)

theorem subset_bicommutant (W : VertexOperatorAlgebra V) (S : Set V) :
    S ⊆ (commutant W (commutant W S : Set V) : Set V) :=
  subset_commutant_iff.mpr Set.Subset.rfl

@[simp] theorem triple_commutant (W : VertexOperatorAlgebra V) (S : Set V) :
    commutant W (commutant W (commutant W S : Set V) : Set V) = commutant W S :=
  le_antisymm (antitone W (subset_bicommutant W S)) (subset_bicommutant W _)

theorem smul_mem (hx : x ∈ commutant W S) (n : ℤ) (hy : y ∈ commutant W S) :
    W.smul x n y ∈ commutant W S := by
  intro a ha m hm
  have e : W.smul a m (W.smul x n y) = W.smul x n (W.smul a m y) :=
    DFunLike.congr_fun (regular_iff_commute.mp (hx a ha) m n).eq y
  rw [e, hy a ha m hm, PreVertexAlgebra.smul_zero_right]

/-- A test on the generators suffices for every iterated product in their span. -/
theorem generator_test (hx : x ∈ commutant W S) {d : V} (hd : d ∈ iterProdSpan W S) :
    d ∈ commutant W {x} := by
  suffices iterProdSpan W S ≤ commutant W {x} from this hd
  apply Submodule.span_le.mpr
  intro v hv
  change IsIterProd W S v at hv
  induction hv with
  | vacuum => exact vacuum_mem _ _
  | step s hs _ _ _ _ ih => exact smul_mem (swap hx hs) _ ih

theorem mem_bicommutant_of_mem_iterProdSpan (ha : a ∈ iterProdSpan W S) :
    a ∈ commutant W (commutant W S : Set V) :=
  fun x hx => generator_test hx ha x (Set.mem_singleton x)

theorem commutant_iterProdSpan (W : VertexOperatorAlgebra V) (S : Set V) :
    commutant W (iterProdSpan W S : Set V) = commutant W S := by
  refine le_antisymm (antitone W fun _ h => subset_iterProdSpan W S h) ?_
  have h : (iterProdSpan W S : Set V) ⊆ (commutant W (commutant W S : Set V) : Set V) :=
    fun _ ha => mem_bicommutant_of_mem_iterProdSpan ha
  exact (triple_commutant W S).symm.le.trans (antitone W h)

/-- A homogeneous mode shifts projections by its degree. -/
theorem mode_piHom {k : ℤ} (ha : a ∈ W.grading k) (m n : ℤ) (x : V) :
    W.smul a m (piHom W n x) = piHom W (k + n - m - 1) (W.smul a m x) := by
  have hx : x ∈ Submodule.span ℂ {v | IsHomog W v} :=
    (span_homog_eq_top W).symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl⟩ := hv
    by_cases h : l = n
    · subst l
      rw [piHom_of_mem W hl, piHom_of_mem W (W.smul_mem_grading ha hl m)]
    · rw [piHom_of_mem_ne W h hl, PreVertexAlgebra.smul_zero_right,
        piHom_of_mem_ne W (by omega : k + l - m - 1 ≠ k + n - m - 1)
          (W.smul_mem_grading ha hl m)]
  | zero => simp
  | add v u _ _ hv hu => simp only [map_add, PreVertexAlgebra.smul_add_right, hv, hu]
  | smul c v _ hv => simp only [map_smul, PreVertexAlgebra.smul_smul_right, hv]

theorem graded (hS : ∀ a ∈ S, IsHomog W a) (n : ℤ) (hx : x ∈ commutant W S) :
    piHom W n x ∈ commutant W S := by
  intro a ha m hm
  obtain ⟨k, hk⟩ := hS a ha
  rw [mode_piHom hk, hx a ha m hm, map_zero]

/-- A commutant annihilated by the ambient stress tensor consists of vacuum multiples. -/
theorem commutant_eq_vacuum (hω : W.conformalVector ∈ commutant W (commutant W S : Set V)) :
    commutant W S = ℂ ∙ W.vacuum := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vacuum_mem W S)))
  intro x hx
  rw [← W.vacuum_grade, Deform.grading_eq_L_zero_eigenspace (W := W),
    Module.End.mem_eigenspace_iff, Int.cast_zero, zero_smul]
  exact swap hω hx _ (Set.mem_singleton _) 1 zero_le_one

/-- A lowest-weight vector in a proper ideal is killed by every weight-lowering
mode. Any collection of states detecting all positive weights this way suffices
for simplicity. -/
theorem simple_of_lowering_modes (hv : W.vacuum ≠ 0)
    (detect : ∀ n : ℤ, 0 < n → ∀ v ∈ W.grading n,
      (∀ a ∈ S, ∀ j : ℤ, a ∈ W.grading j → ∀ m : ℤ, j ≤ m → W.smul a m v = 0) → v = 0) :
    W.IsSimple := by
  constructor
  · intro he
    have hv' : W.vacuum ∈ (⊥ : Submodule ℂ V) := he ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hv'
    exact hv hv'
  intro I hI
  by_cases h : W.vacuum ∈ I
  · exact Or.inr (QuotVOA.eq_top_of_vacuum_mem hI h)
  left
  have vanish (k : ℕ) (n : ℤ) (hn : n ≤ k) (v : V) (hi : v ∈ I) (hw : v ∈ W.grading n) :
      v = 0 := by
    induction k using Nat.strongRecOn generalizing n v with
    | ind k ih =>
      rcases lt_trichotomy n 0 with hneg | rfl | hpos
      · rwa [W.positivity n hneg, Submodule.mem_bot] at hw
      · have hm : v ∈ I ⊓ W.grading 0 := ⟨hi, hw⟩
        rwa [QuotVOA.inf_grading_zero_eq_bot h, Submodule.mem_bot] at hm
      refine detect n hpos v hw ?_
      intro a _ j hj m hm
      exact ih (k - 1) (by omega) (j + n - m - 1) (by omega) _
        (hI a v m hi) (W.smul_mem_grading hj hw m)
  apply eq_bot_iff.mpr
  have hgr : I = ⨆ n : ℤ, I ⊓ W.grading n := QuotVOA.isGradedIdeal_of_isIdeal hI
  refine hgr.le.trans (iSup_le fun n v hv' => ?_)
  rw [Submodule.mem_bot]
  exact vanish n.toNat n (by omega) v hv'.1 hv'.2

/-- Weight-one currents with vanishing zero modes detect positive weights
when their bicommutant contains the stress tensor. -/
theorem simple_of_currents (hv : W.vacuum ≠ 0)
    (hS : ∀ a ∈ S, a ∈ W.grading 1) (hz : ∀ a ∈ S, ∀ v, W.smul a 0 v = 0)
    (hω : W.conformalVector ∈ commutant W (commutant W S : Set V)) : W.IsSimple := by
  apply simple_of_lowering_modes (S := S) hv
  intro n hn v hw h
  have hc : v ∈ commutant W S := by
    intro a ha m hm
    rcases hm.eq_or_lt with rfl | hpos
    · exact hz a ha v
    exact h a ha 1 (hS a ha) m hpos
  have hv₀ := swap hω hc _ (Set.mem_singleton _) 1 zero_le_one
  have he : (n : ℂ) • v = 0 := (W.L0_grading v hw).symm.trans hv₀
  exact (smul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr hn.ne')

end VOA.ModeCommutant
