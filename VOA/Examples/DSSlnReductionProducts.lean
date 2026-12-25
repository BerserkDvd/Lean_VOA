/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedGradings
import VOA.Examples.LiProducts

/-!
# Closed products for the reduction of an induced module with a shifted character

Let `I` be an induced module of the complex of `𝔰𝔩_N`, let `h = ∑_t μ_t Ĵ_tt` be the current of a
coweight `μ`, and let the principal character be shifted by the modes `σ_r = μ_{r+1} − μ_r`.  Let
`a` be a state of the complex of the algebra that is closed for the shifted character, and let
`∑_q g_q` be a vector of the module that is closed for the principal character, where `g_q` has the
charge `c + q` for `h`.

**Theorem** (`Induced.Qt_sum_tw`).  The twisted products `∑_q (g_q)^h₍ₙ₊q₎a` (`Examples.LiProducts`)
are closed for the shifted character, for all `n`.

The part `Q₀` of the differential commutes with the modes of `h`, so it is a derivation of the
twisted products.  The ghost `c^{r,r+1}` has the charge `σ_r` and is killed by the positive modes of
`h`, so the mode `c^{r,r+1}₍σ_r₎` of the shifted character is a derivation as well, which acts on
the factor of the module by `c^{r,r+1}₍₀₎`, with a shift of the index by the charge (`LiOp.odd_tw`).

The operator `T + h₍₋₁₎` commutes with the same modes (`LiOp.odd_S`).

## Main declarations

* `LiOp.E_zero_mode`, **`LiOp.odd_tw`**, `LiOp.odd_S`, `LiOp.odd_divS`, `LiOp.sum_tw_eq_zero`.
* `Induced.hcur_mode_mem_hatX`, `Induced.liE_mem_hatX`, `Induced.cre_mem_hatX`,
  `Induced.exists_liE_hatX` — the current on the hatted span of the module.
* `Data.Q_zero_tw`, **`Induced.Qt_sum_tw`**.
-/

/-! ## §1  An odd primary state and the twisted products -/

namespace VOA.LiOp

open Sl2SemiInfinite NPCalc
open Module (End)
open Finset (range)

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {h : M}

/-- Li's operators on the product of index zero with a state of integral charge that is killed by
the positive modes of the current. -/
theorem E_zero_mode (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) {w : M} {p : ℤ}
    (hp : mode (W.Y h) 0 w = (p : ℂ) • w) (hw : ∀ k : ℕ, E W h (k + 1) w = 0) (b : M) (k : ℕ) :
    E W h k (mode (W.Y w) 0 b) = ∑ i ∈ range (k + 1), cbz p ((k - i : ℕ) : ℤ) •
      mode (W.Y w) ((k - i : ℕ) : ℤ) (E W h i b) := by
  rw [E_mode H hh k w hp 0 b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B, LinearMap.sum_apply, Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ => ?_), zero_add,
    E_zero, Module.End.one_apply, LinearMap.smul_apply]
  · simp only [Nat.cast_zero, sub_zero, zero_add]
  · rw [hw r, map_zero, mode_zero, smul_zero, LinearMap.zero_apply]

/-- **The commutator of a mode of an odd primary state** `w` of charge `p` with a twisted product by
an even state: `[w₍ₚ₎, b^h₍ₙ₎] = (w₍₀₎b)^h₍ₙ₊ₚ₎`. -/
theorem odd_tw (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) {w : M}
    (hw1 : w ∈ W.parity 1) {p : ℤ} (hp : mode (W.Y h) 0 w = (p : ℂ) • w)
    (hw : ∀ k : ℕ, E W h (k + 1) w = 0) {b : M} (hb : b ∈ W.parity 0)
    (hnil : ∃ K, ∀ k : ℕ, K ≤ k → E W h k b = 0) (n : ℤ) (x : M) :
    mode (W.Y w) p (tw W h n b x) = tw W h (n + p) (mode (W.Y w) 0 b) x +
      tw W h n b (mode (W.Y w) p x) := by
  obtain ⟨K, hK⟩ := hnil
  choose J₀ hJ₀ using fun k : ℕ => DSSln.Data.odd_comm_apply H hw1 (E W h k b)
  set R := K + (range K).sup J₀ with hR
  -- the products of high index vanish
  have h0 : ∀ k j : ℕ, R < k + j → mode (W.Y w) j (E W h k b) = 0 := by
    intro k j hkj
    by_cases hk : K ≤ k
    · rw [hK k hk, map_zero]
    · have h1 : J₀ k ≤ (range K).sup J₀ := Finset.le_sup (Finset.mem_range.mpr (not_le.mp hk))
      exact (hJ₀ k (J₀ k) le_rfl).1 j (by omega)
  have h1 : ∀ k ∈ range (R + 1), mode (W.Y w) p (mode (W.Y (E W h k b)) (n - k) x) =
      mode (W.Y (E W h k b)) (n - k) (mode (W.Y w) p x) + ∑ j ∈ range (R + 1), cbz p j •
        mode (W.Y (mode (W.Y w) j (E W h k b))) (p + (n - k) - j) x := by
    intro k _
    have h2 := (hJ₀ k (max (J₀ k) (R + 1)) (le_max_left _ _)).2 p (n - k) x
    rw [BRST.sgn_even (E_mem_even hh.even k hb)] at h2
    rw [h2]
    congr 1
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
    have hj' := Finset.mem_range.not.mp hj
    rw [h0 k j (by omega), map_zero, mode_zero, LinearMap.zero_apply, smul_zero]
  have hE : ∀ k : ℕ, R + 1 ≤ k → E W h k (mode (W.Y w) 0 b) = 0 := by
    intro k hk
    rw [E_zero_mode H hh hp hw]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [h0 i (k - i) (by omega), smul_zero]
  rw [tw_eq_sum (K := R + 1) (fun k hk => hK k (by omega)),
    tw_eq_sum (K := R + 1) (fun k hk => hK k (by omega)), tw_eq_sum hE, map_sum,
    Finset.sum_congr rfl h1, Finset.sum_add_distrib, add_comm]
  congr 1
  rw [sum_square_eq R (fun k j => cbz p j •
    mode (W.Y (mode (W.Y w) j (E W h k b))) (p + (n - k) - j) x) (fun k j hkj => by
      rw [h0 k j hkj, map_zero, mode_zero, LinearMap.zero_apply, smul_zero])]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [E_zero_mode H hh hp hw, NPCalc.mode_Y_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show T + 1 - 1 - j = T - j by omega, Nat.sub_sub_self hj', map_smul, mode_smul,
    LinearMap.smul_apply, show p + (n - (j : ℤ)) - (T - j : ℕ) = n + p - T by
      push_cast [Nat.cast_sub hj']; ring]

/-- `[T, u₍ₙ₎] = −n u₍ₙ₋₁₎`. -/
theorem T_mode_comm (H : TranslationCovariant W) (u : M) (n : ℤ) (x : M) :
    H.T (mode (W.Y u) n x) = mode (W.Y u) n (H.T x) - (n : ℂ) • mode (W.Y u) (n - 1) x := by
  have h1 := LinearMap.congr_fun (H.comm_Ycoeff u (-n - 1)) x
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ] at h1
  rw [mode_apply, mode_apply, show -(n - 1) - 1 = -n - 1 + 1 by ring, sub_eq_iff_eq_add'.mp h1]
  push_cast
  module

/-- **A mode of an odd primary state commutes with** `T + h₍₋₁₎`, if its index is the charge. -/
theorem odd_S (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) {w : M}
    (hw1 : w ∈ W.parity 1) {p : ℤ} (hp : mode (W.Y h) 0 w = (p : ℂ) • w)
    (hw : ∀ k : ℕ, mode (W.Y h) ((k : ℤ) + 1) w = 0) (x : M) :
    mode (W.Y w) p (H.T x + mode (W.Y h) (-1) x) =
      H.T (mode (W.Y w) p x) + mode (W.Y h) (-1) (mode (W.Y w) p x) := by
  have h1 := NPCalc.comm_apply H hh.even hw1 1 (fun j hj => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact_mod_cast hw j) (-1) p x
  rw [koszul_zero_left, one_smul, Finset.sum_range_one, gBinom_zero, one_smul, Nat.cast_zero, hp,
    map_smul, mode_smul, LinearMap.smul_apply, sub_zero, show -1 + p = p - 1 by ring] at h1
  rw [map_add, T_mode_comm H w p x, h1]
  module

/-- **The same for the divided powers of** `T + h₍₋₁₎`. -/
theorem odd_divS (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) {w : M}
    (hw1 : w ∈ W.parity 1) {p : ℤ} (hp : mode (W.Y h) 0 w = (p : ℂ) • w)
    (hw : ∀ k : ℕ, mode (W.Y h) ((k : ℤ) + 1) w = 0) (i : ℕ) (x : M) :
    mode (W.Y w) p (divS H h i x) = divS H h i (mode (W.Y w) p x) := by
  rw [divS, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  congr 1
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.add_apply, odd_S H hh hw1 hp hw, ih]

theorem exists_nil_sum {ι : Type*} (S : Finset ι) {u : ι → M}
    (hu : ∀ i ∈ S, ∃ K, ∀ k : ℕ, K ≤ k → E W h k (u i) = 0) :
    ∃ K, ∀ k : ℕ, K ≤ k → E W h k (∑ i ∈ S, u i) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun k _ => by rw [Finset.sum_empty, map_zero]⟩
  | insert a S ha ih =>
    obtain ⟨K, hK⟩ := hu a (Finset.mem_insert_self _ _)
    obtain ⟨L, hL⟩ := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
    exact ⟨max K L, fun k hk => by
      rw [Finset.sum_insert ha, map_add, hK k (le_trans (le_max_left _ _) hk),
        hL k (le_trans (le_max_right _ _) hk), add_zero]⟩

/-- The twisted products by a state are linear in the second factor. -/
theorem exists_tw_linear {b : M} (hb : ∃ K, ∀ k : ℕ, K ≤ k → E W h k b = 0) (n : ℤ) :
    ∃ L : End ℂ M, ∀ x, tw W h n b x = L x := by
  obtain ⟨K, hK⟩ := hb
  exact ⟨∑ k ∈ range K, mode (W.Y (E W h k b)) (n - k), fun x => by
    rw [tw_eq_sum hK, LinearMap.sum_apply]⟩

theorem tw_sum_left {ι : Type*} (S : Finset ι) {u : ι → M}
    (hu : ∀ i ∈ S, ∃ K, ∀ k : ℕ, K ≤ k → E W h k (u i) = 0) (n : ℤ) (x : M) :
    tw W h n (∑ i ∈ S, u i) x = ∑ i ∈ S, tw W h n (u i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, tw_eq_sum (K := 0) (fun k _ => map_zero _),
      Finset.sum_range_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tw_add_left (hu a (Finset.mem_insert_self _ _))
      (exists_nil_sum S fun i hi => hu i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

/-- **A relation between states of definite charges** gives a relation between their twisted
products, with the indices shifted by the charges. -/
theorem sum_tw_eq_zero {ι : Type*} (S : Finset ι) (t : ι → ℤ) {u : ι → M} {a : ℂ}
    (hu : ∀ i ∈ S, mode (W.Y h) 0 (u i) = (a + t i) • u i)
    (hnil : ∀ i ∈ S, ∃ K, ∀ k : ℕ, K ≤ k → E W h k (u i) = 0) (h0 : ∑ i ∈ S, u i = 0) (n : ℤ)
    (x : M) : ∑ i ∈ S, tw W h (n + t i) (u i) x = 0 := by
  classical
  have hmaps : ∀ i ∈ S, t i ∈ S.image t := fun i hi => Finset.mem_image_of_mem t hi
  -- the parts of every charge vanish
  have h1 : ∀ τ ∈ S.image t, ∑ i ∈ S.filter (fun i => t i = τ), u i = 0 := by
    have h2 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero fun τ : ℤ =>
      End.eigenspace (mode (W.Y h) 0) (a + τ)).mp ((End.eigenspaces_iSupIndep
        (mode (W.Y h) 0)).comp (fun τ τ' hτ => by exact_mod_cast add_left_cancel hτ :
          Function.Injective fun τ : ℤ => a + (τ : ℂ)))
    refine h2 (S.image t) (fun τ => ∑ i ∈ S.filter (fun i => t i = τ), u i) (fun τ _ => ?_) ?_
    · refine Submodule.sum_mem _ fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      rw [End.mem_eigenspace_iff, hu i hi1, hi2]
    · rw [Finset.sum_fiberwise_of_maps_to hmaps, h0]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  have h2 : ∑ i ∈ S.filter (fun i => t i = τ), tw W h (n + t i) (u i) x =
      tw W h (n + τ) (∑ i ∈ S.filter (fun i => t i = τ), u i) x := by
    rw [tw_sum_left _ fun i hi => hnil i (Finset.mem_filter.mp hi).1]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [h2, h1 τ hτ, tw_eq_sum (K := 0) (fun k _ => map_zero _), Finset.sum_range_zero]

end

end VOA.LiOp

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)
open scoped TensorProduct
open Finset (range)

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §2  The current of a coweight on the hatted span of the module -/

section Current

variable (μ : Fin N → ℤ)

theorem ι_hcur : I.ι (D₀.hcur μ) = D.hcur μ := by
  simp only [hcur, map_sum, map_smul, I.ι_Jhat]

variable (hF : D₀.Free)

include hF

theorem hcur_mode_mem_hatX (n : ℤ) {y : M} (hy : y ∈ I.hatX) :
    mode (W.Y (D.hcur μ)) n y ∈ I.hatX := by
  rw [← I.ι_hcur]
  exact I.mode_mem_hatX hF (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (D₀.Jhat_mem_hatSpan hF le_rfl)) n hy

/-- Li's operators preserve the hatted span of the module. -/
theorem liE_mem_hatX (k : ℕ) : ∀ {y : M}, y ∈ I.hatX → D.liE μ k y ∈ I.hatX := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro y hy
  rcases k with _ | k
  · rwa [liE, LiOp.E_zero]
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← Submodule.smul_mem_iff _ hne, liE, LiOp.E_succ]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (ih (k - m) (by omega)
    (I.hcur_mode_mem_hatX μ hF _ hy))

/-- The exponential of the creation modes preserves the hatted span of the module. -/
theorem cre_mem_hatX (l : ℕ) : ∀ {y : M}, y ∈ I.hatX → LiOp.cre W (D.hcur μ) l y ∈ I.hatX := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro y hy
  rcases l with _ | l
  · rwa [LiOp.cre_zero]
  have hne : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  rw [← Submodule.smul_mem_iff _ hne, LiOp.cre_succ]
  exact Submodule.sum_mem _ fun m _ => I.hcur_mode_mem_hatX μ hF _ (ih (l - m) (by omega) hy)

omit hF in
/-- An eigenvector in a space that is spanned by eigenvectors with natural eigenvalues has a natural
eigenvalue. -/
theorem _root_.VOA.DSSln.eq_zero_of_not_nat {A : End ℂ M} {U : Submodule ℂ M}
    (hsup : U ≤ ⨆ d : ℕ, End.eigenspace A (d : ℂ)) {y : M} (hy : y ∈ U) {c : ℂ}
    (hc : A y = c • y) (hne : ∀ d : ℕ, c ≠ d) : y = 0 := by
  have h1 := (End.eigenspaces_iSupIndep A) c
  refine Submodule.disjoint_def.mp h1 y (End.mem_eigenspace_iff.mpr hc) ?_
  refine (iSup_le fun d => ?_ : (⨆ d : ℕ, End.eigenspace A (d : ℂ)) ≤ _) (hsup hy)
  exact le_iSup₂_of_le (d : ℂ) (hne d).symm le_rfl

omit hF in
/-- The energy on the hatted span of the module, up to a constant. -/
theorem energy_hatX {S₀ : M₀} (hS : D₀.Stress S₀) {e₀ : ℂ}
    (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f) :
    (∀ y ∈ I.hatX, (mode (W.Y (D.om (I.ι S₀))) 1 - e₀ • 1) y ∈ I.hatX) ∧
      I.hatX ≤ ⨆ d : ℕ, End.eigenspace (mode (W.Y (D.om (I.ι S₀))) 1 - e₀ • 1) (d : ℂ) := by
  have hR : ∀ f, ∀ v ∈ D₀.hatSpan, (mode (W.Y (D.om (I.ι S₀))) 1 - e₀ • 1) (I.R f v) =
      I.R f (mode (W₀.Y (D₀.om S₀)) 1 v) := fun f v hv => by
    rw [LinearMap.sub_apply, I.om_R hS (henergy f) hv, LinearMap.smul_apply, Module.End.one_apply,
      add_sub_cancel_right]
  refine ⟨fun y hy => ?_, iSup_le fun f => ?_⟩
  · refine Submodule.iSup_induction _ (motive := fun y =>
      (mode (W.Y (D.om (I.ι S₀))) 1 - e₀ • 1) y ∈ I.hatX) hy (fun f x hx => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb
    obtain ⟨v, hv, rfl⟩ := hx
    rw [hR f v hv]
    exact I.R_mem_hatX f (hS.om_mem_hatSpan hv)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨t, g, hg, hsum⟩ := GradedCount.exists_sum (hS.hatSpan_le_weight hv)
    have h1 := GradedCount.mem_of_sum_mem (c := fun d : ℕ => (d : ℂ)) Nat.cast_injective
      (fun x hx => hS.om_mem_hatSpan hx) t g (fun d _ => End.mem_eigenspace_iff.mp (hg d))
      (by rw [hsum]; exact hv)
    rw [← hsum, map_sum]
    refine Submodule.sum_mem _ fun d hd => Submodule.mem_iSup_of_mem d ?_
    rw [End.mem_eigenspace_iff, hR f _ (h1 d hd), End.mem_eigenspace_iff.mp (hg d), map_smul]

/-- **Li's operators act locally nilpotently** on the hatted span of the module, if the stress
tensor of the currents is a scalar on the bottom. -/
theorem exists_liE_hatX {S₀ : M₀} (hS : D₀.Stress S₀) {e₀ : ℂ}
    (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f) {y : M} (hy : y ∈ I.hatX) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → D.liE μ k y = 0 := by
  obtain ⟨hstab, hsup⟩ := I.energy_hatX hS henergy
  obtain ⟨t, g, hg, rfl⟩ := GradedCount.exists_sum (hsup hy)
  have h1 := GradedCount.mem_of_sum_mem (c := fun d : ℕ => (d : ℂ)) Nat.cast_injective
    hstab t g (fun d _ => End.mem_eigenspace_iff.mp (hg d)) hy
  refine ⟨t.sup id + 1, fun k hk => ?_⟩
  rw [map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd' : d ≤ t.sup id := Finset.le_sup (f := id) hd
  have h2 := ((I.stress hS).shift_liE μ k).apply_eigen (x := g d) (μ := e₀ + d) (by
    have h3 := End.mem_eigenspace_iff.mp (hg d)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_iff_eq_add] at h3
    rw [h3]
    module)
  refine eq_zero_of_not_nat hsup (I.liE_mem_hatX μ hF k (h1 d hd)) (c := (d : ℂ) - k) ?_
    fun m hm => ?_
  · rw [LinearMap.sub_apply, h2, LinearMap.smul_apply, Module.End.one_apply]
    module
  · have h3 : (d : ℂ) = ((m + k : ℕ) : ℂ) := by
      push_cast
      linear_combination hm
    have h4 : d = m + k := by exact_mod_cast h3
    omega

end Current

/-! ## §3  The closed products -/

theorem ι_Qt (χ : ℂ) (σ : Fin N → ℕ) (a : M₀) : I.ι (D₀.Qt χ σ a) = D.Qt χ σ (I.ι a) := by
  rw [Qt_apply, Qt_apply, map_add, I.ι_Q]
  simp only [map_sum, map_smul, I.ι_mode, I.ι_c]

/-- The differential of the zero character on a twisted product by an even state. -/
theorem _root_.VOA.DSSln.Data.Q_zero_tw (D : Data W N ℓ) (μ : Fin N → ℤ) {b : M}
    (hb : b ∈ W.parity 0) (hnil : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → D.liE μ k b = 0) (n : ℤ) (x : M) :
    D.Q 0 (LiOp.tw W (D.hcur μ) n b x) = LiOp.tw W (D.hcur μ) n (D.Q 0 b) x +
      LiOp.tw W (D.hcur μ) n b (D.Q 0 x) := by
  obtain ⟨K, hK⟩ := hnil
  have h1 : ∀ k, D.Q 0 (LiOp.E W (D.hcur μ) k b) = LiOp.E W (D.hcur μ) k (D.Q 0 b) := fun k =>
    D.liE_comm μ (A := D.Q 0) (fun t n x => D.Q_zero_comm_diag t n x) k b
  rw [LiOp.tw_eq_sum hK, LiOp.tw_eq_sum hK, LiOp.tw_eq_sum (K := K) (fun k hk => by
    rw [← h1, hK k hk, map_zero]), map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D.Q_mode_even 0 (LiOp.E_mem_even (hcur_even μ) k hb), h1]

section Closed

variable {I} {μ : Fin N → ℤ} {σ : Fin N → ℕ}
  (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r) (hF : D₀.Free) {S₀ : M₀}
  (hS : D₀.Stress S₀) {e₀ : ℂ} (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f)
  (heven : ∀ f, I.bot f ∈ W.parity 0)

include hσ hF hS henergy heven

/-- **The closed products.**  Let `a` be closed for the character shifted by `σ`, and let `∑ g_q` be
a vector of the module that is closed for the principal character, where `g_q` has the charge
`c + q` for the current of the coweight `μ`, `σ_r = μ_{r+1} − μ_r`.  Then `∑_q (g_q)^h₍ₙ₊q₎a` is
closed for the character shifted by `σ`. -/
theorem Qt_sum_tw {a : M₀} (ha : D₀.Qt 1 σ a = 0) (s : Finset ℤ) {g : ℤ → M} {c₂ : ℂ}
    (hg : ∀ q ∈ s, g q ∈ I.hatX) (hgh : ∀ q ∈ s, D.Gh (g q) = 0)
    (hch : ∀ q ∈ s, mode (W.Y (D.hcur μ)) 0 (g q) = (c₂ + q) • g q)
    (hQ : D.Qt 1 (fun _ => 0) (∑ q ∈ s, g q) = 0) (n : ℤ) :
    D.Qt 1 σ (∑ q ∈ s, LiOp.tw W (D.hcur μ) (n + q) (g q) (I.ι a)) = 0 := by
  obtain ⟨c₃, hh⟩ := hcur_isCurrent (D := D) μ
  have hnil : ∀ {y : M}, y ∈ I.hatX → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → LiOp.E W (D.hcur μ) k y = 0 :=
    fun hy => I.exists_liE_hatX μ hF hS henergy hy
  have hc : ∀ (r r' : Fin N) (m : ℤ) {y : M}, y ∈ I.hatX → mode (W.Y (D.c r r')) m y ∈ I.hatX :=
    fun r r' m y hy => by
      rw [← I.ι_c]
      exact I.mode_mem_hatX hF (D₀.c_mem_hatSpan hF r r') m hy
  have hzero : ∀ (m : ℤ) (x : M), LiOp.tw W (D.hcur μ) m 0 x = 0 := fun m x => by
    rw [LiOp.tw_eq_sum (K := 0) (fun k _ => map_zero _), Finset.sum_range_zero]
  -- the terms with the differential on the factor of the module
  let t : ℤ × Option (Fin N × Fin N) → ℤ := fun i =>
    i.1 + match i.2 with
      | none => 0
      | some p => (σ p.1 : ℤ)
  let u : ℤ × Option (Fin N × Fin N) → M := fun i =>
    match i.2 with
      | none => D.Q 0 (g i.1)
      | some p => chi 1 p.1 p.2 • mode (W.Y (D.c p.1 p.2)) 0 (g i.1)
  have hcp : ∀ (r r' : Fin N), mode (W.Y (D.hcur μ)) 0 (D.c r r') =
      (((μ r' - μ r : ℤ)) : ℂ) • D.c r r' := fun r r' => by
    have h1 := (charge_c (D := D) μ r r' (-1)).apply_eigen (x := W.vacuum) (μ := 0) (by
      rw [(W.creation _).2 0 le_rfl, zero_smul])
    rwa [(W.creation _).1, zero_add] at h1
  have hu1 : ∀ i ∈ s ×ˢ (Finset.univ : Finset (Option (Fin N × Fin N))), u i ∈ I.hatX := by
    rintro ⟨q, o⟩ hi
    have hq := (Finset.mem_product.mp hi).1
    rcases o with _ | ⟨r, r'⟩
    · exact I.Q_zero_mem_hatX hF (hg q hq)
    · exact Submodule.smul_mem _ _ (hc r r' 0 (hg q hq))
  have hu2 : ∀ i ∈ s ×ˢ (Finset.univ : Finset (Option (Fin N × Fin N))),
      mode (W.Y (D.hcur μ)) 0 (u i) = (c₂ + t i) • u i := by
    rintro ⟨q, o⟩ hi
    have hq := (Finset.mem_product.mp hi).1
    rcases o with _ | ⟨r, r'⟩
    · change mode (W.Y (D.hcur μ)) 0 (D.Q 0 (g q)) = (c₂ + ((q + 0 : ℤ) : ℂ)) • D.Q 0 (g q)
      have h1 : mode (W.Y (D.hcur μ)) 0 (D.Q 0 (g q)) =
          D.Q 0 (mode (W.Y (D.hcur μ)) 0 (g q)) := by
        simp only [hcur_mode, map_sum, map_smul, D.Q_zero_comm_diag]
      rw [h1, hch q hq, map_smul, add_zero]
    · change mode (W.Y (D.hcur μ)) 0 (chi 1 r r' • mode (W.Y (D.c r r')) 0 (g q)) =
        (c₂ + ((q + (σ r : ℤ) : ℤ) : ℂ)) • chi 1 r r' • mode (W.Y (D.c r r')) 0 (g q)
      by_cases hr : r'.val = r.val + 1
      · rw [map_smul, (charge_c (D := D) μ r r' 0).apply_eigen (hch q hq), ← hσ r r' hr, smul_comm]
        push_cast
        rw [add_assoc]
      · rw [chi, ite_eq_right hr, zero_smul, map_zero, smul_zero]
  have hu3 : ∑ i ∈ s ×ˢ (Finset.univ : Finset (Option (Fin N × Fin N))), u i = 0 := by
    rw [Finset.sum_product, ← hQ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_option, Qt_apply, Fintype.sum_prod_type]
    rfl
  have h1 := LiOp.sum_tw_eq_zero (s ×ˢ (Finset.univ : Finset (Option (Fin N × Fin N)))) t hu2
    (fun i hi => hnil (hu1 i hi)) hu3 n (I.ι a)
  -- the differential on the product
  have h2 : ∀ q ∈ s, D.Qt 1 σ (LiOp.tw W (D.hcur μ) (n + q) (g q) (I.ι a)) =
      ∑ o : Option (Fin N × Fin N), LiOp.tw W (D.hcur μ) (n + t (q, o)) (u (q, o)) (I.ι a) := by
    intro q hq
    have hev := I.even_of_Gh heven (hg q hq) (hgh q hq)
    have hn := hnil (hg q hq)
    have h3 : LiOp.tw W (D.hcur μ) (n + q) (g q) (D.Q 0 (I.ι a)) + ∑ r, ∑ r', chi 1 r r' •
        LiOp.tw W (D.hcur μ) (n + q) (g q) (mode (W.Y (D.c r r')) (σ r) (I.ι a)) = 0 := by
      have h4 : D.Q 0 (I.ι a) + ∑ r, ∑ r', chi 1 r r' • mode (W.Y (D.c r r')) (σ r)
        (I.ι a) = 0 := by
        rw [← Qt_apply, ← I.ι_Qt, ha, map_zero]
      obtain ⟨L, hL⟩ := LiOp.exists_tw_linear hn (n + q)
      have h5 := congrArg L h4
      simp only [map_add, map_sum, map_smul, map_zero] at h5
      simp only [hL]
      exact h5
    rw [Qt_apply, D.Q_zero_tw μ hev hn, Fintype.sum_option, Fintype.sum_prod_type]
    have h4 : ∀ r r' : Fin N, chi 1 r r' • mode (W.Y (D.c r r')) (σ r)
        (LiOp.tw W (D.hcur μ) (n + q) (g q) (I.ι a)) =
        LiOp.tw W (D.hcur μ) (n + t (q, some (r, r'))) (u (q, some (r, r'))) (I.ι a) +
          chi 1 r r' • LiOp.tw W (D.hcur μ) (n + q) (g q)
            (mode (W.Y (D.c r r')) (σ r) (I.ι a)) := by
      intro r r'
      change _ = LiOp.tw W (D.hcur μ) (n + (q + (σ r : ℤ)))
        (chi 1 r r' • mode (W.Y (D.c r r')) 0 (g q)) (I.ι a) + _
      by_cases hr : r'.val = r.val + 1
      · have h5 := LiOp.odd_tw D.H hh (D.c_odd r r') (hcp r r')
          (fun k => liE_c (D := D) μ r r' k) hev hn (n + q) (I.ι a)
        rw [← hσ r r' hr] at h5
        rw [h5, smul_add, LiOp.tw_smul_left _ (hnil (hc r r' 0 (hg q hq))), add_assoc n]
      · rw [chi, ite_eq_right hr, zero_smul, zero_smul, zero_smul, hzero, add_zero]
    simp only [h4, Finset.sum_add_distrib]
    have h5 : LiOp.tw W (D.hcur μ) (n + q) (D.Q 0 (g q)) (I.ι a) =
        LiOp.tw W (D.hcur μ) (n + t (q, none)) (u (q, none)) (I.ι a) := by
      change _ = LiOp.tw W (D.hcur μ) (n + (q + 0)) (D.Q 0 (g q)) (I.ι a)
      rw [add_zero]
    rw [h5]
    rw [add_add_add_comm, h3, add_zero]
  rw [map_sum, Finset.sum_congr rfl h2, ← h1, Finset.sum_product]

end Closed

end Data.Induced

end

end VOA.DSSln
