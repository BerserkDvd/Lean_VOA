/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.LevelOneScreening
import VOA.Core.RegularSpecialization

/-!
# The kernel of the screening operators at a generic parameter

The modes of the vertex operator `vop q β j` of `Examples.HeisenbergNVertexOperator` depend
polynomially on the parameter `β` (`specializes_vop`).  The rank of a family of linear maps
that depends polynomially on a parameter is lower than its value at a given parameter only at
finitely many values (`Specializes.independent`).  So, in each weight, the kernel of the
screening operators of `𝔰𝔩_N` at `β` is not larger than the kernel at `β = 1`, except for
finitely many `β` (`finite_finrank_screeningKernel_lt`): the finite set `exceptionalAt N d`.

The union of these finite sets over the weights `d ≤ D` is the finite set `exceptionalUpTo N D`,
and over all the weights the countable set `exceptional N`.  Outside it, by the count at level
one (`Examples.LevelOneScreening`), the kernel in weight `d` has dimension at most the number of
ordered monomials of weight `d` in the creation modes of `N − 1` fields of weights `2, …, N`
(`finrank_screeningKernel_le_card`); outside `exceptionalAt N d` this holds in the weight `d`
(`finrank_screeningKernel_le_card_at`).

## Main declarations

* `HeisenbergN.specializes_gam`, `specializes_vop` — the dependence on `β`.
* `HeisenbergN.centredGrading`, `screeningMap`, `screeningKernel_eq_map` — the kernel as the
  kernel of one linear map on a finite-dimensional space.
* `HeisenbergN.finite_finrank_screeningKernel_lt` — **semicontinuity.**
* `HeisenbergN.exceptional`, `exceptional_countable`, `one_notMem_exceptional`.
* `HeisenbergN.exceptionalAt`, `exceptionalAt_finite`, `exceptionalUpTo`, `exceptionalUpTo_finite`
  — the parameters exceptional in one weight, and in the weights up to `D`.
* `HeisenbergN.finrank_screeningKernel_le_card`, `finrank_screeningKernel_le_card_at` — **the
  bound at a generic parameter.**
-/

namespace VOA.HeisenbergN

open MvPolynomial

noncomputable section

variable {N : ℕ}

/-! ## §1  The dependence on the parameter -/

/-- The parameter `β`, as a function of `β − 1`. -/
theorem specializes_param : Specializes (fun β : ℂ => β - 1) (fun β => β) 1 :=
  ⟨Polynomial.X + 1, 1, by simp, by simp, fun x => by simp⟩

/-- The coefficients of the exponential depend polynomially on `β`. -/
theorem specializes_gam (q : Fin N → ℂ) (m : ℕ) (b : FockN N →ₗ[ℂ] ℂ) :
    Specializes (fun β : ℂ => β - 1) (fun β => b (gam q β m)) (b (gam q 1 m)) := by
  induction m using Nat.strong_induction_on generalizing b with
  | _ m ih =>
    cases m with
    | zero =>
      simp only [gam_zero]
      exact Specializes.const _ _
    | succ m =>
      have key : ∀ β : ℂ, b (gam q β (m + 1)) = ((m : ℂ) + 1)⁻¹ * β *
          ∑ n ∈ Finset.range (m + 1),
            (b ∘ₗ LinearMap.mulLeft ℂ (linX q n)) (gam q β (m - n)) := by
        intro β
        rw [gam, map_smul, map_sum, smul_eq_mul]
        rfl
      rw [show (fun β => b (gam q β (m + 1))) = fun β => _ from funext key, key 1]
      exact ((Specializes.const _ _).mul specializes_param).mul
        (Specializes.sum _ fun n hn =>
          ih (m - n) (by have := Finset.mem_range.mp hn; omega) _)

theorem specializes_gamZ (q : Fin N → ℂ) (i : ℤ) (b : FockN N →ₗ[ℂ] ℂ) :
    Specializes (fun β : ℂ => β - 1) (fun β => b (gamZ q β i)) (b (gamZ q 1 i)) := by
  by_cases hi : 0 ≤ i
  · have e : ∀ β : ℂ, gamZ q β i = gam q β i.toNat := fun β => by
      rw [gamZ, ite_eq_left hi]
    simp only [e]
    exact specializes_gam q _ b
  · have e : ∀ β : ℂ, gamZ q β i = 0 := fun β => gamZ_of_neg q β (by omega)
    simp only [e, map_zero]
    exact Specializes.const _ _

/-- **The modes of the vertex operator depend polynomially on `β`.** -/
theorem specializes_vop (q : Fin N → ℂ) (j : ℤ) (P : FockN N) (b : FockN N →ₗ[ℂ] ℂ) :
    Specializes (fun β : ℂ => β - 1) (fun β => b (vop q β j P)) (b (vop q 1 j P)) := by
  have key : ∀ β : ℂ, b (vop q β j P) = ∑ d ∈ (shiftHom q P).support,
      (b ∘ₗ LinearMap.mulRight ℂ ((shiftHom q P).coeff d)) (gamZ q β ((d : ℤ) - j - 1)) := by
    intro β
    rw [vop_apply, resMap, Polynomial.lsum_apply, Polynomial.sum, map_sum]
    rfl
  rw [show (fun β => b (vop q β j P)) = fun β => _ from funext key, key 1]
  exact Specializes.sum _ fun d _ => specializes_gamZ q _ _

/-! ## §2  The kernel as the kernel of one map -/

/-- The polynomials of weight `d` killed by the derivatives along the sum of the bosons. -/
def centredGrading (N d : ℕ) : Submodule ℂ (FockN N) :=
  gradingWN N d ⊓ ⨅ m, LinearMap.ker (Miura.sumDerivN N m : FockN N →ₗ[ℂ] FockN N)

theorem mem_centredGrading {d : ℕ} {P : FockN N} :
    P ∈ centredGrading N d ↔ P ∈ gradingWN N d ∧ ∀ m, Miura.sumDerivN N m P = 0 := by
  rw [centredGrading, Submodule.mem_inf, Submodule.mem_iInf]
  rfl

instance centredGrading_finiteDimensional (N d : ℕ) :
    FiniteDimensional ℂ (centredGrading N d) :=
  haveI := gradingWN_finiteDimensional N d
  Submodule.finiteDimensional_of_le (inf_le_left : centredGrading N d ≤ gradingWN N d)

/-- The screening operators of the simple roots, together. -/
def screeningMap (N : ℕ) (β : ℂ) : FockN N →ₗ[ℂ] (Fin N × Fin N → FockN N) :=
  LinearMap.pi fun p => if p.2.val = p.1.val + 1 then vop (pairCharge p.2 p.1) β 0 else 0

theorem screeningMap_apply_of_adj (β : ℂ) (P : FockN N) {p : Fin N × Fin N}
    (hp : p.2.val = p.1.val + 1) : screeningMap N β P p = vop (pairCharge p.2 p.1) β 0 P := by
  rw [screeningMap, LinearMap.pi_apply, ite_eq_left hp]

theorem screeningMap_apply_of_not_adj (β : ℂ) (P : FockN N) {p : Fin N × Fin N}
    (hp : ¬ p.2.val = p.1.val + 1) : screeningMap N β P p = 0 := by
  rw [screeningMap, LinearMap.pi_apply, ite_eq_right hp, LinearMap.zero_apply]

theorem mem_screeningKernel_iff {β : ℂ} {d : ℕ} {P : FockN N} :
    P ∈ screeningKernel N β d ↔ P ∈ centredGrading N d ∧ screeningMap N β P = 0 := by
  rw [mem_screeningKernel, mem_centredGrading, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h i i' hi => ?_⟩
  · funext p
    by_cases hp : p.2.val = p.1.val + 1
    · rw [screeningMap_apply_of_adj β P hp, h p.1 p.2 hp]
      rfl
    · rw [screeningMap_apply_of_not_adj β P hp]
      rfl
  · have h' := congrFun h (i, i')
    rwa [screeningMap_apply_of_adj β P (p := (i, i')) hi] at h'

/-- The kernel of the screening operators is the kernel of their restriction to the polynomials
of the given weight without the sum of the bosons. -/
theorem screeningKernel_eq_map (β : ℂ) (d : ℕ) :
    screeningKernel N β d = (LinearMap.ker
      (screeningMap N β ∘ₗ (centredGrading N d).subtype)).map (centredGrading N d).subtype := by
  ext P
  rw [mem_screeningKernel_iff, Submodule.mem_map]
  constructor
  · rintro ⟨hP, h⟩
    exact ⟨⟨P, hP⟩, LinearMap.mem_ker.mpr h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, LinearMap.mem_ker.mp hy⟩

theorem specializes_screeningMap (x : FockN N)
    (φ : (Fin N × Fin N → FockN N) →ₗ[ℂ] ℂ) :
    Specializes (fun β : ℂ => β - 1) (fun β => φ (screeningMap N β x))
      (φ (screeningMap N 1 x)) := by
  have key : ∀ β : ℂ, φ (screeningMap N β x) = ∑ p : Fin N × Fin N,
      (φ ∘ₗ LinearMap.single ℂ (fun _ => FockN N) p) (screeningMap N β x p) := by
    intro β
    conv_lhs => rw [← Finset.univ_sum_single (screeningMap N β x)]
    rw [map_sum]
    rfl
  rw [show (fun β => φ (screeningMap N β x)) = fun β => _ from funext key, key 1]
  refine Specializes.sum _ fun p _ => ?_
  by_cases hp : p.2.val = p.1.val + 1
  · have e : ∀ β : ℂ, screeningMap N β x p = vop (pairCharge p.2 p.1) β 0 x :=
      fun β => screeningMap_apply_of_adj β x hp
    simp only [e]
    exact specializes_vop _ _ _ _
  · have e : ∀ β : ℂ, screeningMap N β x p = 0 :=
      fun β => screeningMap_apply_of_not_adj β x hp
    simp only [e, map_zero]
    exact Specializes.const _ _

/-! ## §3  Semicontinuity -/

/-- **In each weight, the kernel of the screening operators at `β` is larger than the kernel at
`β = 1` for finitely many `β` only.** -/
theorem finite_finrank_screeningKernel_lt (N d : ℕ) :
    {β : ℂ | Module.finrank ℂ (screeningKernel N 1 d) <
      Module.finrank ℂ (screeningKernel N β d)}.Finite := by
  classical
  let f : ℂ → (centredGrading N d →ₗ[ℂ] (Fin N × Fin N → FockN N)) :=
    fun β => screeningMap N β ∘ₗ (centredGrading N d).subtype
  have hker : ∀ β : ℂ, Module.finrank ℂ (screeningKernel N β d) =
      Module.finrank ℂ (LinearMap.ker (f β)) := fun β => by
    rw [screeningKernel_eq_map, Submodule.finrank_map_subtype_eq]
  have hrn : ∀ β : ℂ, Module.finrank ℂ (LinearMap.range (f β)) +
      Module.finrank ℂ (LinearMap.ker (f β)) = Module.finrank ℂ (centredGrading N d) :=
    fun β => (f β).finrank_range_add_finrank_ker
  have b : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range (f 1)))) ℂ
      (LinearMap.range (f 1)) := Module.finBasis ℂ _
  have hex : ∀ i, ∃ y, f 1 y = ((b i : LinearMap.range (f 1)) : Fin N × Fin N → FockN N) :=
    fun i => LinearMap.mem_range.mp (b i).2
  choose c hc using hex
  have hv : LinearIndependent ℂ
      fun i => ((b i : LinearMap.range (f 1)) : Fin N × Fin N → FockN N) := by
    have h := b.linearIndependent.map' (LinearMap.range (f 1)).subtype (Submodule.ker_subtype _)
    exact h
  have hfin := Specializes.independent (t := fun β : ℂ => β - 1)
    (u := fun β i => f β (c i)) (sub_left_injective) hv (fun i φ => by
      rw [← hc i]
      exact specializes_screeningMap _ φ)
  refine hfin.subset fun β hβ hli => ?_
  have hli' : LinearIndependent ℂ fun i =>
      (⟨f β (c i), LinearMap.mem_range_self _ _⟩ : LinearMap.range (f β)) :=
    LinearIndependent.of_comp (LinearMap.range (f β)).subtype hli
  have hcard := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := hrn 1
  have h2 := hrn β
  rw [Set.mem_ofPred_eq, hker 1, hker β] at hβ
  omega

/-! ## §4  The exceptional parameters -/

/-- **The exceptional parameters**: the `β` at which, in some weight, the kernel of the
screening operators of `𝔰𝔩_N` is larger than at `β = 1`. -/
def exceptional (N : ℕ) : Set ℂ :=
  ⋃ d : ℕ, {β : ℂ | Module.finrank ℂ (screeningKernel N 1 d) <
    Module.finrank ℂ (screeningKernel N β d)}

/-- **The exceptional parameters are countably many.** -/
theorem exceptional_countable (N : ℕ) : (exceptional N).Countable :=
  Set.countable_iUnion fun d => (finite_finrank_screeningKernel_lt N d).countable

theorem one_notMem_exceptional (N : ℕ) : (1 : ℂ) ∉ exceptional N := by
  rw [exceptional, Set.mem_iUnion]
  rintro ⟨d, hd⟩
  exact lt_irrefl _ (Set.mem_ofPred_eq ▸ hd)

/-- **The parameters exceptional in the weight `d`**: the `β` at which the kernel of the
screening operators in the weight `d` is larger than at `β = 1`. -/
def exceptionalAt (N d : ℕ) : Set ℂ :=
  {β : ℂ | Module.finrank ℂ (screeningKernel N 1 d) < Module.finrank ℂ (screeningKernel N β d)}

/-- In each weight the exceptional parameters are finitely many. -/
theorem exceptionalAt_finite (N d : ℕ) : (exceptionalAt N d).Finite :=
  finite_finrank_screeningKernel_lt N d

theorem exceptionalAt_subset (N d : ℕ) : exceptionalAt N d ⊆ exceptional N :=
  Set.subset_iUnion (fun d => exceptionalAt N d) d

/-- **The parameters exceptional in some weight `d ≤ D`.** -/
def exceptionalUpTo (N D : ℕ) : Set ℂ := ⋃ d ∈ Finset.range (D + 1), exceptionalAt N d

/-- **The parameters exceptional in the weights up to `D` are finitely many.** -/
theorem exceptionalUpTo_finite (N D : ℕ) : (exceptionalUpTo N D).Finite :=
  (Finset.range (D + 1)).finite_toSet.biUnion fun d _ => exceptionalAt_finite N d

theorem exceptionalUpTo_subset (N D : ℕ) : exceptionalUpTo N D ⊆ exceptional N :=
  Set.iUnion₂_subset fun d _ => exceptionalAt_subset N d

theorem notMem_exceptionalAt {D : ℕ} {β : ℂ} (hβ : β ∉ exceptionalUpTo N D) {d : ℕ}
    (hd : d ≤ D) : β ∉ exceptionalAt N d := fun h =>
  hβ (Set.mem_iUnion₂.mpr ⟨d, Finset.mem_range.mpr (by omega), h⟩)

theorem finrank_screeningKernel_le_one_at {β : ℂ} {d : ℕ} (hβ : β ∉ exceptionalAt N d) :
    Module.finrank ℂ (screeningKernel N β d) ≤ Module.finrank ℂ (screeningKernel N 1 d) :=
  not_lt.mp hβ

/-- The bound of `finrank_screeningKernel_le_card`, for a parameter that is not exceptional in
the weight `d`. -/
theorem finrank_screeningKernel_le_card_at {r d : ℕ} {β : ℂ}
    (hβ : β ∉ exceptionalAt (r + 2) d) :
    Module.finrank ℂ (screeningKernel (r + 2) β d) ≤
      Nat.card (AffineGeneral.MatrixCurrent.TraceParts r d) :=
  (finrank_screeningKernel_le_one_at hβ).trans
    (AffineGeneral.MatrixCurrent.finrank_screeningKernel_one_le r d)

theorem finrank_screeningKernel_le_one {β : ℂ} (hβ : β ∉ exceptional N) (d : ℕ) :
    Module.finrank ℂ (screeningKernel N β d) ≤ Module.finrank ℂ (screeningKernel N 1 d) := by
  by_contra h
  exact hβ (Set.mem_iUnion.mpr ⟨d, not_le.mp h⟩)

/-- **At a parameter that is not exceptional, the kernel of the screening operators of
`𝔰𝔩_N`**, `N = r + 2`, in the weight `d`, has dimension at most the number of ordered
monomials of weight `d` in the creation modes of `N − 1` fields of weights `2, …, N`
(`TraceParts r d`). -/
theorem finrank_screeningKernel_le_card {r : ℕ} {β : ℂ} (hβ : β ∉ exceptional (r + 2))
    (d : ℕ) : Module.finrank ℂ (screeningKernel (r + 2) β d) ≤
      Nat.card (AffineGeneral.MatrixCurrent.TraceParts r d) :=
  (finrank_screeningKernel_le_one hβ d).trans
    (AffineGeneral.MatrixCurrent.finrank_screeningKernel_one_le r d)

end

end VOA.HeisenbergN
