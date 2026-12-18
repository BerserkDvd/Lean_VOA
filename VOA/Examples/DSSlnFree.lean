/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnTensorFree
import VOA.Examples.DSSlnAdaptedBasis
import VOA.Examples.ComplexFermionGeneration
import VOA.Foundations.PBWTheorem.VacuumBasis

/-!
# The Drinfeld–Sokolov complex of `V^ℓ(𝔰𝔩_N)` is freely generated

For `N = n + 2 ≥ 2` and `ℓ ≠ −N`, the complex `V^ℓ(𝔰𝔩_N) ⊗ (bc)^{N(N−1)/2}` of
`Examples.DSSlnAffine` is freely generated in the sense of `DSSln.Data.Free`
(`dsData_free`).  Hence its cohomology has the basis of the monomials in the creation modes of
the `N − 1` coefficients `Wgen d` of the column determinant (`dsCohEquiv`,
`Examples.DSSlnKoszul`).

The proof applies `DSSln.ofTensor_free`.  By the theorem of Poincaré, Birkhoff and Witt for
the vacuum module (`VOA.pbwBasis_holds`) the ordered monomials in the creation modes of the
adapted basis of `𝔰𝔩_N` (`Examples.DSSlnAdaptedBasis`) are a basis of `V^ℓ(𝔰𝔩_N)`; they are
the monomials of the matter (`matState_eq_negWord`), so these are linearly independent and
the creation modes generate.  The ghosts generate their Fock space
(`Examples.ComplexFermionGeneration`).

## Main declarations

* `DSSln.wordState`, `wordState_flatMap`, `block_sprod_eq`, `adIdx`, `adIdx_injective` —
  words of operators and the three blocks of slots of the adapted basis.
* `DSSln.matState_eq_negWord`, `matState_linearIndependent`, `aff_generated`.
* `DSSln.dsData_free` — **the complex is freely generated.**
* `DSSln.dsCohEquiv` — **the basis of the cohomology.**
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear RankedWords KoszulSlots
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  Words of operators and the blocks of slots -/

section Abstract

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {X : Type*}

/-- The state of a word of operators: the operators of the letters applied in turn. -/
def wordState (act : X → End ℂ M) (vac : M) : List X → M
  | [] => vac
  | x :: L => act x (wordState act vac L)

theorem wordState_replicate_append (act : X → End ℂ M) (vac : M) (x : X) (k : ℕ) (L : List X) :
    wordState act vac (List.replicate k x ++ L) = (act x ^ k) (wordState act vac L) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, pow_succ', Module.End.mul_apply, ← ih]
    rfl

theorem wordState_flatMap {Λ : Type*} (act : X → End ℂ M) (vac : M) (g : Λ → X) (m : Λ → ℕ)
    (L : List Λ) :
    wordState act vac (L.flatMap fun p => List.replicate (m p) (g p)) =
      (L.map fun p => act (g p) ^ m p).prod vac := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.flatMap_cons, wordState_replicate_append, ih, List.map_cons, List.prod_cons,
      Module.End.mul_apply]

theorem wordState_mem (act : X → End ℂ M) (vac : M) (P : Submodule ℂ M) (hvac : vac ∈ P) :
    ∀ L : List X, (∀ x ∈ L, ∀ y ∈ P, act x y ∈ P) → wordState act vac L ∈ P := by
  intro L
  induction L with
  | nil =>
    intro _
    exact hvac
  | cons x L ih =>
    intro h
    exact h x List.mem_cons_self _ (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- The product over the slots of the powers of the operators of letters is the state of the
ordered word. -/
theorem sprod_eq_wordState {Λ : Type*} [LinearOrder Λ] (act : X → End ℂ M) (g : Λ → X)
    (μ : Λ →₀ ℕ) (vac : M) :
    sprod (powOp fun l => act (g l)) μ vac =
      wordState act vac
        ((μ.support.sort (· ≤ ·)).flatMap fun p => List.replicate (μ p) (g p)) :=
  (wordState_flatMap act vac g μ _).symm

variable {N : ℕ}

/-- The slot of the adapted basis of a slot of a block. -/
def embOf {T : Type*} (c : T → AdIdx N) (l : T ×ₗ ℕ) : AdIdx N ×ₗ ℕ :=
  toLex (c (ofLex l).1, (ofLex l).2)

theorem embOf_strictMono {T : Type*} [Preorder T] (c : T → AdIdx N) (hc : StrictMono c) :
    StrictMono (embOf c) := by
  intro l l' h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hc h1))
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg c h1, h2⟩)

theorem embOf_lt {T T' : Type*} (c : T → AdIdx N) (c' : T' → AdIdx N) (h : ∀ a a', c a < c' a')
    (l : T ×ₗ ℕ) (l' : T' ×ₗ ℕ) : embOf c l < embOf c' l' :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl (h _ _))

/-- The index of a root vector. -/
def cE (γ : LRoot N) : AdIdx N := toLex (Sum.inl γ)

/-- The index of the element dual to a root. -/
def cX (γ : LRoot N) : AdIdx N := toLex (Sum.inr (toLex (Sum.inl γ)))

/-- The index of a diagonal. -/
def cP (d : Fin (N - 1)) : AdIdx N := toLex (Sum.inr (toLex (Sum.inr d)))

theorem cE_strictMono : StrictMono (cE (N := N)) := fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h

theorem cX_strictMono : StrictMono (cX (N := N)) := fun _ _ h =>
  Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr h)

theorem cP_strictMono : StrictMono (cP (N := N)) := fun _ _ h =>
  Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr h)

theorem cE_lt_cX (γ γ' : LRoot N) : cE γ < cX γ' := Sum.Lex.inl_lt_inr _ _

theorem cE_lt_cP (γ : LRoot N) (d : Fin (N - 1)) : cE γ < cP d := Sum.Lex.inl_lt_inr _ _

theorem cX_lt_cP (γ : LRoot N) (d : Fin (N - 1)) : cX γ < cP d :=
  Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)

/-- The exponents on the slots of the adapted basis, from those of the three blocks. -/
def adIdx (α₁ α₂ : Slot N →₀ ℕ) (ω : Slot3 N →₀ ℕ) : (AdIdx N ×ₗ ℕ) →₀ ℕ :=
  α₁.mapDomain (embOf cE) + (α₂.mapDomain (embOf cX) + ω.mapDomain (embOf cP))

theorem sprod_adIdx (opA : AdIdx N ×ₗ ℕ → End ℂ M) (α₁ α₂ : Slot N →₀ ℕ) (ω : Slot3 N →₀ ℕ) :
    sprod (powOp opA) (adIdx α₁ α₂ ω) =
      sprod (powOp fun l => opA (embOf cE l)) α₁ *
        (sprod (powOp fun l => opA (embOf cX l)) α₂ *
          sprod (powOp fun l => opA (embOf cP l)) ω) := by
  classical
  have h23 : ∀ l ∈ α₂.support, ∀ l' ∈ (ω.mapDomain (embOf cP)).support, embOf cX l < l' := by
    intro l _ l' hl'
    obtain ⟨l'', -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hl')
    exact embOf_lt cX cP cX_lt_cP l l''
  have h1 : ∀ l ∈ α₁.support,
      ∀ l' ∈ (α₂.mapDomain (embOf cX) + ω.mapDomain (embOf cP)).support, embOf cE l < l' := by
    intro l _ l' hl'
    rcases Finset.mem_union.mp (Finsupp.support_add hl') with h | h
    · obtain ⟨l'', -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      exact embOf_lt cE cX cE_lt_cX l l''
    · obtain ⟨l'', -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      exact embOf_lt cE cP cE_lt_cP l l''
  rw [adIdx,
    sprod_mapDomain_add (embOf cE) (embOf_strictMono cE cE_strictMono) (powOp opA) α₁ _ h1,
    sprod_mapDomain_add (embOf cX) (embOf_strictMono cX cX_strictMono) (powOp opA) α₂ _ h23,
    sprod_mapDomain (embOf cP) (embOf_strictMono cP cP_strictMono) (powOp opA) ω]
  rfl

/-- **The product over the three blocks is the product over the slots of the adapted
basis.** -/
theorem block_sprod_eq (opA : AdIdx N ×ₗ ℕ → End ℂ M) (E X : Slot N → End ℂ M)
    (P : Slot3 N → End ℂ M) (hE : ∀ l, E l = opA (embOf cE l))
    (hX : ∀ l, X l = opA (embOf cX l)) (hP : ∀ l, P l = opA (embOf cP l))
    (α₁ α₂ : Slot N →₀ ℕ) (ω : Slot3 N →₀ ℕ) (v : M) :
    sprod (powOp E) α₁ (sprod (powOp X) α₂ (sprod (powOp P) ω v)) =
      sprod (powOp opA) (adIdx α₁ α₂ ω) v := by
  obtain rfl : E = fun l => opA (embOf cE l) := funext hE
  obtain rfl : X = fun l => opA (embOf cX l) := funext hX
  obtain rfl : P = fun l => opA (embOf cP l) := funext hP
  rw [sprod_adIdx, Module.End.mul_apply, Module.End.mul_apply]

theorem embOf_ne {T T' : Type*} (c : T → AdIdx N) (c' : T' → AdIdx N) (h : ∀ a a', c a ≠ c' a')
    (l : T ×ₗ ℕ) : embOf c l ∉ Set.range (embOf c') := by
  rintro ⟨l', hl'⟩
  exact h _ _ (congrArg (fun p : AdIdx N ×ₗ ℕ => (ofLex p).1) hl').symm

theorem adIdx_apply (α₁ α₂ : Slot N →₀ ℕ) (ω : Slot3 N →₀ ℕ) :
    (∀ l, adIdx α₁ α₂ ω (embOf cE l) = α₁ l) ∧ (∀ l, adIdx α₁ α₂ ω (embOf cX l) = α₂ l) ∧
      (∀ l, adIdx α₁ α₂ ω (embOf cP l) = ω l) := by
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
  · rw [adIdx, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective (embOf_strictMono cE cE_strictMono).injective,
      Finsupp.mapDomain_of_notMem_range _ _
        (embOf_ne cE cX (fun a a' => ne_of_lt (cE_lt_cX a a')) l),
      Finsupp.mapDomain_of_notMem_range _ _
        (embOf_ne cE cP (fun a a' => ne_of_lt (cE_lt_cP a a')) l), add_zero, add_zero]
  · rw [adIdx, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective (embOf_strictMono cX cX_strictMono).injective,
      Finsupp.mapDomain_of_notMem_range _ _
        (embOf_ne cX cE (fun a a' => ne_of_gt (cE_lt_cX a' a)) l),
      Finsupp.mapDomain_of_notMem_range _ _
        (embOf_ne cX cP (fun a a' => ne_of_lt (cX_lt_cP a a')) l), add_zero, zero_add]
  · rw [adIdx, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective (embOf_strictMono cP cP_strictMono).injective,
      Finsupp.mapDomain_of_notMem_range _ _
        (embOf_ne cP cE (fun a a' => ne_of_gt (cE_lt_cP a' a)) l),
      Finsupp.mapDomain_of_notMem_range _ _
        (embOf_ne cP cX (fun a a' => ne_of_gt (cX_lt_cP a' a)) l), zero_add, zero_add]

theorem adIdx_injective : Function.Injective fun a : MatIdx N => adIdx a.1 a.2.1 a.2.2 := by
  rintro ⟨α₁, α₂, ω⟩ ⟨α₁', α₂', ω'⟩ h
  have h' : adIdx α₁ α₂ ω = adIdx α₁' α₂' ω' := h
  have e1 : α₁ = α₁' := Finsupp.ext fun l => ((adIdx_apply α₁ α₂ ω).1 l).symm.trans
    ((congrArg (fun θ : (AdIdx N ×ₗ ℕ) →₀ ℕ => θ (embOf cE l)) h').trans
      ((adIdx_apply α₁' α₂' ω').1 l))
  have e2 : α₂ = α₂' := Finsupp.ext fun l => ((adIdx_apply α₁ α₂ ω).2.1 l).symm.trans
    ((congrArg (fun θ : (AdIdx N ×ₗ ℕ) →₀ ℕ => θ (embOf cX l)) h').trans
      ((adIdx_apply α₁' α₂' ω').2.1 l))
  have e3 : ω = ω' := Finsupp.ext fun l => ((adIdx_apply α₁ α₂ ω).2.2 l).symm.trans
    ((congrArg (fun θ : (AdIdx N ×ₗ ℕ) →₀ ℕ => θ (embOf cP l)) h').trans
      ((adIdx_apply α₁' α₂' ω').2.2 l))
  rw [e1, e2, e3]

theorem adSp_even (k : AdIdx N) : spPar (adSp k) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k0, k = toLex k0 := ⟨ofLex k, rfl⟩
  rcases k with γ | k1
  · rfl
  · obtain ⟨k1, rfl⟩ : ∃ k0, k1 = toLex k0 := ⟨ofLex k1, rfl⟩
    rcases k1 with γ | d <;> rfl

end Abstract

/-- The monomials of the vacuum module of an affine Lie algebra are states of words. -/
theorem negWord_eq_wordState {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (κ : LinearMap.BilinForm ℂ 𝔤) (hκ : κ.IsInvariant) (k : ℂ) (L : List (𝔤 × ℕ)) :
    AffineLie.negWord κ hκ k L =
      wordState (fun x : 𝔤 × ℕ =>
        (AffineLie.vacuumRho κ hκ k (AffineLie.ofLoop κ hκ x.1 (-(x.2 : ℤ) - 1)) :
          End ℂ (AffineLie.vacuumSpace κ hκ k))) (AffineLie.vacuumVector κ hκ k) L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨y, m⟩ := x
    exact congrArg (fun v => AffineLie.vacuumRho κ hκ k
      (AffineLie.ofLoop κ hκ y (-(m : ℤ) - 1)) v) ih

/-! ## §2  The matter `V^ℓ(𝔰𝔩_N)` -/

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)

/-- The current of an element of `𝔰𝔩_N`, as a linear map. -/
def curL : sl (Fin (n + 2)) ℂ →ₗ[ℂ] Vacuum (slD n) ℓ where
  toFun x := cur n ℓ x
  map_add' x y := by
    rw [cur, map_add, LinearMap.add_apply]
    rfl
  map_smul' c x := by
    rw [cur, map_smul, LinearMap.smul_apply]
    rfl

/-- The generators of the matter are the currents of the elements of the five families. -/
theorem matGen_cur (s : Sp (n + 2)) :
    matGen (fun r s => cur n ℓ (proj (unit (r, s)))) s = cur n ℓ (slGen s) := by
  cases s with
  | e γ => rfl
  | x γ => exact (map_hd (curL n ℓ) (fun r s => proj (unit (r, s))) _ _).symm
  | p d => exact (map_hd (curL n ℓ) (fun r s => proj (unit (r, s))) _ _).symm
  | b γ => exact (cur_zero n ℓ).symm
  | c γ => exact (cur_zero n ℓ).symm

/-- The creation operator of a letter: an element of `𝔰𝔩_N` and a level. -/
def actA (x : sl (Fin (n + 2)) ℂ × ℕ) : End ℂ (Vacuum (slD n) ℓ) :=
  (universal (slD n) ℓ).op (-(x.2 : ℤ) - 1) x.1

/-- The creation modes of the generators of the matter are the operators of the letters. -/
theorem op_matGen (s : Sp (n + 2)) (m : ℕ) :
    op (affSVA n ℓ hℓ) (matGen fun r s => cur n ℓ (proj (unit (r, s)))) (s, m) =
      actA n ℓ (slGen s, m) :=
  (congrArg (fun v => mode ((affSVA n ℓ hℓ).Y v) (-(m : ℤ) - 1)) (matGen_cur n ℓ s)).trans
    (cur_realized n ℓ hℓ (slGen s) _)

/-- The operator of a slot of the adapted basis. -/
def opAd (p : AdIdx (n + 2) ×ₗ ℕ) : End ℂ (Vacuum (slD n) ℓ) :=
  actA n ℓ (adBasis (ofLex p).1, (ofLex p).2)

theorem op_adSp (k : AdIdx (n + 2)) (m : ℕ) :
    op (affSVA n ℓ hℓ) (matGen fun r s => cur n ℓ (proj (unit (r, s)))) (adSp k, m) =
      actA n ℓ (adBasis k, m) :=
  (op_matGen n ℓ hℓ (adSp k) m).trans
    (congrArg (fun z => actA n ℓ (z, m)) (adBasis_apply k).symm)

/-- **The monomials of the matter are the ordered monomials of the vacuum module** in the
creation modes of the adapted basis. -/
theorem matState_eq_negWord (α₁ α₂ : Slot (n + 2) →₀ ℕ) (ω : Slot3 (n + 2) →₀ ℕ) :
    matState (affSVA n ℓ hℓ) (matGen fun r s => cur n ℓ (proj (unit (r, s)))) α₁ α₂ ω =
      AffineLie.negWord (MatrixCurrent.form (Fin (n + 2))) (slD n).invariant ℓ
        (pbwWord adBasis (adIdx α₁ α₂ ω)) :=
  ((block_sprod_eq (opAd n ℓ) _ _ _
      (fun l => op_adSp n ℓ hℓ (cE (ofLex l).1) (ofLex l).2)
      (fun l => op_adSp n ℓ hℓ (cX (ofLex l).1) (ofLex l).2)
      (fun l => op_adSp n ℓ hℓ (cP (ofLex l).1) (ofLex l).2) α₁ α₂ ω _).trans
    (sprod_eq_wordState (actA n ℓ)
      (fun p : AdIdx (n + 2) ×ₗ ℕ => (adBasis (ofLex p).1, (ofLex p).2)) (adIdx α₁ α₂ ω) _)).trans
    (negWord_eq_wordState _ _ ℓ _).symm

/-- **The monomials of the matter are linearly independent.** -/
theorem matState_linearIndependent :
    LinearIndependent ℂ fun a : MatIdx (n + 2) =>
      matState (affSVA n ℓ hℓ) (matGen fun r s => cur n ℓ (proj (unit (r, s))))
        a.1 a.2.1 a.2.2 := by
  obtain ⟨B, hB⟩ := pbwBasis_holds (MatrixCurrent.form (Fin (n + 2))) (slD n).invariant
    (adBasis (N := n + 2)) ℓ
  have h := B.linearIndependent.comp _ (adIdx_injective (N := n + 2))
  have e : (fun a : MatIdx (n + 2) =>
      matState (affSVA n ℓ hℓ) (matGen fun r s => cur n ℓ (proj (unit (r, s))))
        a.1 a.2.1 a.2.2) = B ∘ fun a : MatIdx (n + 2) => adIdx a.1 a.2.1 a.2.2 :=
    funext fun a => (matState_eq_negWord n ℓ hℓ a.1 a.2.1 a.2.2).trans (hB _).symm
  rw [e]
  exact h

/-- **The creation modes of the generators of the matter generate `V^ℓ(𝔰𝔩_N)`.** -/
theorem aff_generated (P : Submodule ℂ (Vacuum (slD n) ℓ))
    (hvac : (affSVA n ℓ hℓ).vacuum ∈ P)
    (hP : ∀ (s : Sp (n + 2)) (m : ℕ), spPar s = 0 → ∀ x ∈ P,
      op (affSVA n ℓ hℓ) (matGen fun r s => cur n ℓ (proj (unit (r, s)))) (s, m) x ∈ P) :
    P = ⊤ := by
  obtain ⟨B, hB⟩ := pbwBasis_holds (MatrixCurrent.form (Fin (n + 2))) (slD n).invariant
    (adBasis (N := n + 2)) ℓ
  have hact : ∀ (k : AdIdx (n + 2)) (m : ℕ), ∀ y ∈ P, actA n ℓ (adBasis k, m) y ∈ P := by
    intro k m y hy
    exact (congrArg (fun T : End ℂ (Vacuum (slD n) ℓ) => T y ∈ P) (op_adSp n ℓ hℓ k m)).mp
      (hP (adSp k) m (adSp_even k) y hy)
  have hB' : ∀ μ, B μ ∈ P := by
    intro μ
    have hw : wordState (actA n ℓ) (vacuumA (slD n) ℓ) (pbwWord adBasis μ) ∈ P := by
      refine wordState_mem _ _ P hvac _ ?_
      intro x hx y hy
      obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp hx
      obtain rfl := List.eq_of_mem_replicate hp
      exact hact _ _ y hy
    exact (congrArg (fun z => z ∈ P) ((hB μ).trans (negWord_eq_wordState _ _ ℓ _))).mpr hw
  have hs : Submodule.span ℂ (Set.range B) ≤ P := Submodule.span_le.mpr (by
    rintro _ ⟨μ, rfl⟩
    exact hB' μ)
  exact eq_top_iff.mpr (le_of_eq_of_le B.span_eq.symm hs)

/-! ## §3  The complex -/

/-- **The Drinfeld–Sokolov complex of `V^ℓ(𝔰𝔩_{n+2})` is freely generated.** -/
theorem dsData_free : (dsData n ℓ hℓ).Free :=
  ofTensor_free (affSVA n ℓ hℓ) (ghM n).W (affSVA_compatible n ℓ hℓ) (ghM n).compatible
    (ds_gradingHyp n ℓ hℓ) (ghM n).fields (rootEquiv n)
    (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) ℓ hℓ)) ℓ
    (fun r s => cur n ℓ (proj (unit (r, s)))) (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
    (cur_J_J n ℓ hℓ) (fun v => DSMor.mem_parity_zero_toSuper _ v)
    ((cur_sum n ℓ Finset.univ fun t => proj (unit (t, t))).symm.trans
      ((congrArg (cur n ℓ) sum_proj_unit_diag).trans (cur_zero n ℓ)))
    (matState_linearIndependent n ℓ hℓ) (aff_generated n ℓ hℓ) (ghM n).nonzero
    (ComplexFermion.fock_generates (ghN n))

/-- **The cohomology of the Drinfeld–Sokolov complex of `V^ℓ(𝔰𝔩_{n+2})`**: the span of the
monomials in the creation modes of the coefficients `Wgen d`, `d = 0, …, n`, of the column
determinant maps isomorphically onto the cohomology; these monomials are linearly independent
(`DSSln.Data.wState_li`). -/
def dsCohEquiv : (dsData n ℓ hℓ).wSpan ≃ₗ[ℂ] (dsDifferential n ℓ hℓ).Coh :=
  (dsData n ℓ hℓ).cohEquiv (dsData_free n ℓ hℓ)

end

end VOA.DSSln
