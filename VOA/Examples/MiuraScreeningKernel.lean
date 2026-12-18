/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.MiuraScreening
import VOA.Examples.ScreeningKernelGeneric

/-!
# The Miura algebra `W_N` is the kernel of the screening operators

For `N ≥ 2` and `α ≠ −1`, let `W_N = Miura.wAlgebra α` be the commutant of the Heisenberg
current `W^(1)` in the Miura algebra of `N` free bosons, and let `β = 1/(α + 1)`.  If `β` is
not one of the countably many exceptional parameters of `Examples.ScreeningKernelGeneric`,
then in every conformal weight `d`

  `(W_N)_d = {P of weight d : P does not contain the sum of the bosons, S_i P = 0 for all i}`,

where `S_i` are the zero modes of the vertex operators of the simple roots
(`screeningKernel_eq_wSubmodule`), and this space has dimension the number of ordered monomials
of weight `d` in the creation modes of `N − 1` fields of weights `2, …, N`
(`finrank_screeningKernel_eq_card`).  This is the
characterization of `W_N` by screening operators of Feigin and Frenkel, at a generic parameter.

## The proof

`W_N` lies in the kernel for every `α ≠ −1` (`Examples.MiuraScreening`).  The ordered monomials
in the creation modes of the Miura generators of weights `2, …, N` are linearly independent
states of `W_N` (`DSSln.Data.miura_wState_independent`), and those of weight `d` are as many
as that number.  At a parameter that is not exceptional the kernel in weight `d` has at most
that dimension (`HeisenbergN.finrank_screeningKernel_le_card`): this bound comes from the
value `β = 1`, where the screening operators are the zero modes of root currents of
`L₁(𝔰𝔩_N)` and the kernel consists of singlets (`Examples.LevelOneScreening`).

## Main declarations

* `DSSln.scrCharge_eq_pairCharge` — the two descriptions of the charges.
* `DSSln.tseq_ybos_mem_gradingWN`, `state_mem_gradingWN`, `Data.miura_wState_mem_gradingWN` —
  the conformal weights of the Miura generators and of their monomials.
* `DSSln.partsExp`, `partsExp_injective`, `wordOf_partsExp_weight` — the monomial of a
  multiset of letters.
* `Miura.wSubmodule` — the states of `W_N` as polynomials.
* `DSSln.screeningKernel_eq_wSubmodule` — **`W_N` is the kernel of the screening operators**
  in each weight, at a parameter that is not exceptional.
* `DSSln.finrank_screeningKernel_eq_card` — the dimension.
-/

namespace VOA

namespace Miura

open HeisenbergN

/-- **The states of `W_N` as polynomials in the bosons.** -/
noncomputable def wSubmodule (α : ℂ) (hα : α + 1 ≠ 0) (N : ℕ) : Submodule ℂ (FockN N) :=
  (ModeCommutant.commutant (Miura.algebra α hα N) {Miura.genS α hα N 1}).map
    (Miura.subalgebra α hα N).carrier.subtype

end Miura

namespace DSSln

open Miura HeisenbergN MvPolynomial AffineGeneral.MatrixCurrent

noncomputable section

variable {N : ℕ}

/-! ## §1  The charges -/

/-- The charges of the ghost of a root under the diagonal hatted currents are the charges of
the opposite root on the bosons. -/
theorem scrCharge_eq_pairCharge (i i' : Fin N) : scrCharge i i' = pairCharge i' i := by
  funext a
  rw [scrCharge, theta, theta, pairCharge]
  ring

/-! ## §2  Conformal weights -/

theorem bpoly_zero_mul_mem_gradingWN (θ : Fin N → ℂ) {w : ℕ} {p : FockN N}
    (hp : p ∈ gradingWN N w) : bpoly θ 0 * p ∈ gradingWN N (w + 1) := by
  rw [bpoly, Finset.sum_mul]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (X_zero_mul_mem_gradingWN N a hp)

theorem ybos_mul_mem_gradingWN (a : ℕ) {w : ℕ} {p : FockN N} (hp : p ∈ gradingWN N w) :
    (ybos a : FockN N) * p ∈ gradingWN N (w + 1) := by
  rw [ybos]
  split_ifs with h
  · exact bpoly_zero_mul_mem_gradingWN _ hp
  · rw [zero_mul]
    exact Submodule.zero_mem _

/-- **The coefficient of `t^j` in the product of `L` Miura operators has weight `L − j`.** -/
theorem tseq_ybos_mem_gradingWN (α : ℂ) : ∀ L j : ℕ, j ≤ L →
    MiuraStep.tseq (dN N) α (ybos : ℕ → FockN N) L j ∈ gradingWN N (L - j) := by
  intro L
  induction L with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [MiuraStep.tseq_zero, ite_eq_left rfl]
    exact vacuumN_mem_gradingWN N
  | succ L ih =>
    intro j hj
    rw [MiuraStep.tseq_succ, MiuraStep.tstep]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · split_ifs with h0
      · exact Submodule.zero_mem _
      · have h := ih (j - 1) (by omega)
        rwa [show L - (j - 1) = L + 1 - j by omega] at h
    · rcases Nat.lt_or_ge L j with hlt | hle
      · rw [MiuraStep.tseq_eq_zero_of_lt (dN N) α ybos L j hlt, mul_zero]
        exact Submodule.zero_mem _
      · have h := ybos_mul_mem_gradingWN L (ih j hle)
        rwa [show L - j + 1 = L + 1 - j by omega] at h
    · rcases Nat.lt_or_ge L j with hlt | hle
      · rw [MiuraStep.tseq_eq_zero_of_lt (dN N) α ybos L j hlt, map_zero, smul_zero]
        exact Submodule.zero_mem _
      · have h := dN_mem_gradingWN N (ih j hle)
        rw [show L - j + 1 = L + 1 - j by omega] at h
        exact Submodule.smul_mem _ _ h

/-- **The conformal weight of a monomial in the creation modes of homogeneous states** of the
free bosons. -/
theorem state_mem_gradingWN (α : ℂ) (hα : α + 1 ≠ 0) {I : Type*} (u : I → FockN N)
    (h : I → ℕ) (hu : ∀ i, u i ∈ gradingWN N (h i)) (w : List (I × ℕ)) :
    CreationWord.state (FV α hα N) u w ∈ gradingWN N ((w.map fun a => h a.1 + a.2).sum) := by
  induction w with
  | nil => exact vacuumN_mem_gradingWN N
  | cons a w ih =>
    have e := (Miura.ambient α hα N).smul_mem_grading
      (mem_gradingZN_of_gradingWN (hu a.1)) (mem_gradingZN_of_gradingWN ih) (-(a.2 : ℤ) - 1)
    rw [show ((h a.1 : ℕ) : ℤ) + (((w.map fun a => h a.1 + a.2).sum : ℕ) : ℤ) -
      (-(a.2 : ℤ) - 1) - 1 = ((h a.1 + a.2 + (w.map fun a => h a.1 + a.2).sum : ℕ) : ℤ) by
        push_cast; ring] at e
    have e' : CreationWord.state (FV α hα N) u (a :: w) ∈
        gradingZN N ((h a.1 + a.2 + (w.map fun a => h a.1 + a.2).sum : ℕ) : ℤ) := e
    rw [gradingZN_of_nonneg (by positivity), Int.toNat_natCast] at e'
    rwa [List.map_cons, List.sum_cons]

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ) (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0)

/-- The Miura generator of index `d` has weight `d + 2`. -/
theorem uGen_mem_gradingWN (d : Fin (N - 1)) : D.uGen hF d ∈ gradingWN N (d.val + 2) := by
  rw [uGen, D.miura_Wgen hF d]
  have h := tseq_ybos_mem_gradingWN (N := N) (ℓ + N - 1) N (N - 2 - d.val) (by omega)
  rwa [show N - (N - 2 - d.val) = d.val + 2 by have := d.isLt; omega] at h

include hα in
/-- The image of a monomial in the closed generators has the weight of the monomial. -/
theorem miura_wState_mem_gradingWN (ω : Slot3 N →₀ ℕ) :
    D.miura hF (D.wState ω) ∈
      gradingWN N (((wordOf ω).map fun a => a.1.val + 2 + a.2).sum) := by
  rw [D.miura_wState hF hα ω]
  exact state_mem_gradingWN _ hα _ (fun d : Fin (N - 1) => d.val + 2)
    (D.uGen_mem_gradingWN hF) _

end Data

/-! ## §3  The monomial of a multiset of letters -/

/-- The exponents of the monomial of a multiset of letters. -/
def partsExp {n d : ℕ} (p : TraceParts n d) : Slot3 (n + 2) →₀ ℕ :=
  Multiset.toFinsupp (p.val.map toLex)

theorem partsExp_injective (n d : ℕ) :
    Function.Injective (partsExp : TraceParts n d → Slot3 (n + 2) →₀ ℕ) := by
  intro p p' h
  have h1 : p.val.map toLex = p'.val.map toLex := Multiset.toFinsupp.injective h
  exact Subtype.ext (Multiset.map_injective toLex.injective h1)

theorem wordOf_partsExp {n d : ℕ} (p : TraceParts n d) :
    (wordOf (partsExp p) : Multiset (Fin (n + 2 - 1) × ℕ)) = p.val := by
  rw [wordOf_coe, partsExp, Multiset.toFinsupp_toMultiset, Multiset.map_map]
  exact Multiset.map_id _

/-- The monomial of a multiset of letters of weight `d` has weight `d`. -/
theorem wordOf_partsExp_weight {n d : ℕ} (p : TraceParts n d) :
    ((wordOf (partsExp p)).map fun a => a.1.val + 2 + a.2).sum = d := by
  have h2 : ((wordOf (partsExp p) : Multiset (Fin (n + 2 - 1) × ℕ)).map
      fun a => a.1.val + 2 + a.2).sum = d := by
    rw [wordOf_partsExp]
    refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)) p.property
    simp only [OscillatorTowers.weight]
  rwa [Multiset.map_coe, Multiset.sum_coe] at h2

/-! ## §4  `W_N` is the kernel -/

section Level

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)

/-- The states of `W_N` are the Miura images of the cohomology classes. -/
theorem wSubmodule_eq_imS :
    wSubmodule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) =
      (dsData n ℓ hℓ).imS (dsData_free n ℓ hℓ) := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (dsData n ℓ hℓ).commutant_le_imS (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) (by omega)
      ⟨x, hx⟩
  · obtain ⟨a, rfl⟩ := (dsData n ℓ hℓ).exists_miuraCoh (dsData_free n ℓ hℓ) hy
    exact ⟨((dsData n ℓ hℓ).cohToW (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) a).1,
      ((dsData n ℓ hℓ).cohToW (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) a).2, rfl⟩

/-- `W_N` in weight `d` lies in the kernel of the screening operators, at every level. -/
theorem wSubmodule_inf_le_level (d : ℕ) :
    wSubmodule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) ⊓ gradingWN (n + 2) d ≤
      screeningKernel (n + 2) (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ d := by
  rintro P ⟨hP, hd⟩
  rw [SetLike.mem_coe, wSubmodule_eq_imS n ℓ hℓ] at hP
  have hκ : ℓ + ((n + 2 : ℕ) : ℂ) ≠ 0 := by
    have h := alpha_ne n ℓ hℓ
    rwa [sub_add_cancel] at h
  refine ⟨hd, fun m => (dsData n ℓ hℓ).sumDerivN_imS (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ)
    hP m, fun i i' hi => ?_⟩
  rw [sub_add_cancel, ← scrCharge_eq_pairCharge]
  exact (dsData n ℓ hℓ).vop_imS_eq_zero (dsData_free n ℓ hℓ) hi hκ hP

/-- In each weight `d`, `W_N` has at least as many independent states as there are ordered
monomials of weight `d` in the creation modes of `N − 1` fields of weights `2, …, N`: the
monomials in the generators, at every level. -/
theorem card_le_finrank_level (d : ℕ) :
    Nat.card (TraceParts n d) ≤ Module.finrank ℂ
      (wSubmodule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) ⊓
        gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) := by
  classical
  set A := wSubmodule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) ⊓
    gradingWN (n + 2) d with hA
  have : FiniteDimensional ℂ A :=
    have := gradingWN_finiteDimensional (n + 2) d
    Submodule.finiteDimensional_of_le (inf_le_right : A ≤ gradingWN (n + 2) d)
  let := Fintype.ofFinite (TraceParts n d)
  have hvA : ∀ p : TraceParts n d, (dsData n ℓ hℓ).miura (dsData_free n ℓ hℓ)
      ((dsData n ℓ hℓ).wState (partsExp p)) ∈ A := by
    intro p
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, wSubmodule_eq_imS n ℓ hℓ]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩)
    · have h := (dsData n ℓ hℓ).miura_wState_mem_gradingWN (dsData_free n ℓ hℓ)
        (alpha_ne n ℓ hℓ) (partsExp p)
      rwa [wordOf_partsExp_weight] at h
  let v : TraceParts n d → A := fun p => ⟨_, hvA p⟩
  have hli : LinearIndependent ℂ v := by
    refine LinearIndependent.of_comp A.subtype ?_
    exact ((dsData n ℓ hℓ).miura_wState_independent (dsData_free n ℓ hℓ)
      (alpha_ne n ℓ hℓ)).comp _ (partsExp_injective n d)
  have h1 := hli.fintype_card_le_finrank
  rwa [← Nat.card_eq_fintype_card] at h1

/-- The statement for the parameter `α = ℓ + N − 1` of the reduction at level `ℓ`, in one
weight. -/
theorem screeningKernel_eq_level_at {d : ℕ}
    (hβ : (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ ∉ exceptionalAt (n + 2) d) :
    screeningKernel (n + 2) (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ d =
        wSubmodule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) ⊓
          gradingWN (n + 2) d ∧
      Module.finrank ℂ (screeningKernel (n + 2) (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ d) =
        Nat.card (TraceParts n d) := by
  classical
  set K := screeningKernel (n + 2) (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ d with hK
  set A := wSubmodule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) ⊓
    gradingWN (n + 2) d with hA
  have hAK : A ≤ K := wSubmodule_inf_le_level n ℓ hℓ d
  have : FiniteDimensional ℂ K :=
    have := gradingWN_finiteDimensional (n + 2) d
    Submodule.finiteDimensional_of_le (fun P hP => hP.1 : K ≤ gradingWN (n + 2) d)
  let := Fintype.ofFinite (TraceParts n d)
  -- the monomials of the multisets of weight `d`
  have hvA : ∀ p : TraceParts n d, (dsData n ℓ hℓ).miura (dsData_free n ℓ hℓ)
      ((dsData n ℓ hℓ).wState (partsExp p)) ∈ A := by
    intro p
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, wSubmodule_eq_imS n ℓ hℓ]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩)
    · have h := (dsData n ℓ hℓ).miura_wState_mem_gradingWN (dsData_free n ℓ hℓ)
        (alpha_ne n ℓ hℓ) (partsExp p)
      rwa [wordOf_partsExp_weight] at h
  let v : TraceParts n d → K := fun p => ⟨_, hAK (hvA p)⟩
  have hli : LinearIndependent ℂ v := by
    refine LinearIndependent.of_comp K.subtype ?_
    exact ((dsData n ℓ hℓ).miura_wState_independent (dsData_free n ℓ hℓ)
      (alpha_ne n ℓ hℓ)).comp _ (partsExp_injective n d)
  have h1 : Fintype.card (TraceParts n d) ≤ Module.finrank ℂ K := hli.fintype_card_le_finrank
  have h2 : Module.finrank ℂ K ≤ Nat.card (TraceParts n d) :=
    finrank_screeningKernel_le_card_at hβ
  rw [Nat.card_eq_fintype_card] at h2
  have hcard : Fintype.card (TraceParts n d) = Module.finrank ℂ K := le_antisymm h1 h2
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨le_antisymm (fun P hP => ?_) hAK, ?_⟩
  · have hmem : (⟨P, hP⟩ : K) ∈ Submodule.span ℂ (Set.range v) := by
      rw [hspan]
      exact Submodule.mem_top
    have key : ∀ x : K, x ∈ Submodule.span ℂ (Set.range v) → (x : FockN (n + 2)) ∈ A := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨p, rfl⟩ := hy
        exact hvA p
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
      | smul c y _ hy => exact Submodule.smul_mem _ _ hy
    exact key _ hmem
  · rw [Nat.card_eq_fintype_card, hcard]

/-- The statement for the parameter `α = ℓ + N − 1` of the reduction at level `ℓ`. -/
theorem screeningKernel_eq_level
    (hβ : (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ ∉ exceptional (n + 2)) (d : ℕ) :
    screeningKernel (n + 2) (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ d =
        wSubmodule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) ⊓
          gradingWN (n + 2) d ∧
      Module.finrank ℂ (screeningKernel (n + 2) (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ d) =
        Nat.card (TraceParts n d) :=
  screeningKernel_eq_level_at n ℓ hℓ fun h => hβ (exceptionalAt_subset _ _ h)

end Level

/-- The level of the reduction with a given parameter `α`. -/
theorem exists_level (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) :
    ∃ ℓ : ℂ, α = ℓ + ((n + 2 : ℕ) : ℂ) - 1 ∧ ℓ + (slD n).h ≠ 0 := by
  refine ⟨α + 1 - ((n + 2 : ℕ) : ℂ), by ring, ?_⟩
  rw [slD_h]
  convert hα using 1
  push_cast
  ring

/-- **`W_N` is the kernel of the screening operators in the weight `d`**, for `β = 1/(α + 1)`
not exceptional in that weight. -/
theorem screeningKernel_eq_wSubmodule_at (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) {d : ℕ}
    (hβ : (α + 1)⁻¹ ∉ exceptionalAt (n + 2) d) :
    screeningKernel (n + 2) (α + 1)⁻¹ d =
      wSubmodule α hα (n + 2) ⊓ gradingWN (n + 2) d := by
  obtain ⟨ℓ, rfl, hℓ⟩ := exists_level α hα n
  exact (screeningKernel_eq_level_at n ℓ hℓ hβ).1

/-- The dimension of the kernel of the screening operators in the weight `d`, at a parameter
that is not exceptional in that weight. -/
theorem finrank_screeningKernel_eq_card_at (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) {d : ℕ}
    (hβ : (α + 1)⁻¹ ∉ exceptionalAt (n + 2) d) :
    Module.finrank ℂ (screeningKernel (n + 2) (α + 1)⁻¹ d) = Nat.card (TraceParts n d) := by
  obtain ⟨ℓ, rfl, hℓ⟩ := exists_level α hα n
  exact (screeningKernel_eq_level_at n ℓ hℓ hβ).2

/-- **In each weight `d`, `W_N` has at least as many independent states as there are ordered
monomials of weight `d` in the creation modes of `N − 1` fields of weights `2, …, N`**, for
every `α ≠ −1`. -/
theorem card_le_finrank_wSubmodule_inf (α : ℂ) (hα : α + 1 ≠ 0) (n d : ℕ) :
    Nat.card (TraceParts n d) ≤ Module.finrank ℂ
      (wSubmodule α hα (n + 2) ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) := by
  obtain ⟨ℓ, rfl, hℓ⟩ := exists_level α hα n
  exact card_le_finrank_level n ℓ hℓ d

/-- **`W_N` is the kernel of the screening operators**, in each conformal weight: for
`N = n + 2`, `α ≠ −1` and `β = 1/(α + 1)` not exceptional, the polynomials of weight `d`
without the sum of the bosons that are killed by the screening operators are the states of
weight `d` of `W_N`. -/
theorem screeningKernel_eq_wSubmodule (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ)
    (hβ : (α + 1)⁻¹ ∉ exceptional (n + 2)) (d : ℕ) :
    screeningKernel (n + 2) (α + 1)⁻¹ d =
      wSubmodule α hα (n + 2) ⊓ gradingWN (n + 2) d := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ℂ, α = ℓ + ((n + 2 : ℕ) : ℂ) - 1 :=
    ⟨α + 1 - ((n + 2 : ℕ) : ℂ), by ring⟩
  have hℓ : ℓ + (slD n).h ≠ 0 := by
    rw [slD_h]
    rw [sub_add_cancel] at hα
    convert hα using 1
    push_cast
    ring
  exact (screeningKernel_eq_level n ℓ hℓ hβ d).1

/-- **The dimension of the kernel of the screening operators** in the weight `d`, at a
parameter that is not exceptional: the number of ordered monomials of weight `d` in the
creation modes of `N − 1` fields of weights `2, …, N`. -/
theorem finrank_screeningKernel_eq_card (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ)
    (hβ : (α + 1)⁻¹ ∉ exceptional (n + 2)) (d : ℕ) :
    Module.finrank ℂ (screeningKernel (n + 2) (α + 1)⁻¹ d) = Nat.card (TraceParts n d) := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ℂ, α = ℓ + ((n + 2 : ℕ) : ℂ) - 1 :=
    ⟨α + 1 - ((n + 2 : ℕ) : ℂ), by ring⟩
  have hℓ : ℓ + (slD n).h ≠ 0 := by
    rw [slD_h]
    rw [sub_add_cancel] at hα
    convert hα using 1
    push_cast
    ring
  exact (screeningKernel_eq_level n ℓ hℓ hβ d).2

/-- `W_N` in weight `d` lies in the kernel of the screening operators, for every `α ≠ −1`. -/
theorem wSubmodule_inf_le (α : ℂ) (hα : α + 1 ≠ 0) (n d : ℕ) :
    wSubmodule α hα (n + 2) ⊓ gradingWN (n + 2) d ≤ screeningKernel (n + 2) (α + 1)⁻¹ d := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ℂ, α = ℓ + ((n + 2 : ℕ) : ℂ) - 1 :=
    ⟨α + 1 - ((n + 2 : ℕ) : ℂ), by ring⟩
  have hℓ : ℓ + (slD n).h ≠ 0 := by
    rw [slD_h]
    rw [sub_add_cancel] at hα
    convert hα using 1
    push_cast
    ring
  exact wSubmodule_inf_le_level n ℓ hℓ d

end

end DSSln

end VOA
