/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.WeylModule

/-!
# The vacuum module is free over the creation modes

The commutators of the creation modes `x₍₋ₙ₋₁₎`, `n ≥ 0`, of the currents of `𝔤` do not depend on
the level.  A *creation module* (`CreationModule`) is a space with operators that have these
commutators.

Let `V^k(𝔤)` be the vacuum module of the affine Lie algebra of `𝔤` at the level `k`.  For every
vector `y` of a creation module `Y` there is exactly one linear map `V^k(𝔤) → Y` that takes the
vacuum vector to `y` and commutes with the creation modes: `u 𝟙 ↦ u y` for the words `u` in the
creation modes (`createMap`; `createOn` for a smooth module `Y`).  It does not commute with the
other modes.

For the Weyl module `V^k(E)` the map `E ⊗ V^k(𝔤) → V^k(E)`, `e ⊗ u 𝟙 ↦ u e`, is an isomorphism of
vector spaces (`createOn_weyl_bijective`): the Weyl module is a sum of copies of the vacuum module
for the algebra of the creation modes.  So every linear map from `E` to a creation module extends
to `V^k(E)` (`exists_weyl_creation_map`).

The reason is that the ordered words in the creation modes of a basis of `𝔤` give a basis of the
vacuum module, and that a word differs from its ordered form by shorter words, with the same
coefficients in every module (`CreationModule.exists_creation_map`).

## Main declarations

* **`CreationModule`**, `SmoothModule.creation`.
* `CreationModule.cre`, `CreationModule.creWord`, `CreationModule.creWord_perm`,
  `CreationModule.ordWord`.
* `CreationModule.prod`, **`CreationModule.exists_creation_map`**,
  `CreationModule.creation_map_ext`.
* **`createMap`**, `createMap_vacuum`, `createMap_op`, **`createOn`**, `createOn_vacuum`,
  `createOn_op`.
* **`createOn_weyl_bijective`**, **`exists_weyl_creation_map`**.
-/

namespace VOA.AffineGeneral

open Module (End)
open VOA.AffineLie VOA.PBWTheorem VacuumCurrents
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ}

/-! ## §1  Words in the creation modes -/

/-- **An action of the creation modes** of the currents of `𝔤` on a space: operators `x₍₋ₙ₋₁₎`,
`n ≥ 0`, linear in `x ∈ 𝔤`, with the commutators of the affine Lie algebra. -/
structure CreationModule (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (X : Type*) [AddCommGroup X]
    [Module ℂ X] where
  /-- The operators `x₍₋ₙ₋₁₎`. -/
  op : ℕ → 𝔤 →ₗ[ℂ] End ℂ X
  comm : ∀ (m n : ℕ) (x y : 𝔤) (u : X),
    op m x (op n y u) = op n y (op m x u) + op (m + n + 1) ⁅x, y⁆ u

/-- The creation modes of a smooth module. -/
def SmoothModule.creation {X : Type*} [AddCommGroup X] [Module ℂ X] (A : SmoothModule κ k X) :
    CreationModule 𝔤 X where
  op n := A.op (-(n : ℤ) - 1)
  comm m n x y u := by
    have h := A.comm (-(m : ℤ) - 1) (-(n : ℤ) - 1) x y u
    rwa [ite_eq_right (by omega), zero_smul, add_zero,
      show -(m : ℤ) - 1 + (-(n : ℤ) - 1) = -((m + n + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at h

namespace CreationModule

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (A : CreationModule 𝔤 X)

/-- The creation mode `x₍₋ₙ₋₁₎` of a letter `(x, n)`. -/
def cre (a : 𝔤 × ℕ) : End ℂ X := A.op a.2 a.1

/-- A word in the creation modes, acting on a vector. -/
def creWord : List (𝔤 × ℕ) → X →ₗ[ℂ] X
  | [] => LinearMap.id
  | a :: L => A.cre a ∘ₗ creWord L

@[simp] theorem creWord_nil (u : X) : A.creWord [] u = u := rfl

@[simp] theorem creWord_cons (a : 𝔤 × ℕ) (L : List (𝔤 × ℕ)) (u : X) :
    A.creWord (a :: L) u = A.cre a (A.creWord L u) := rfl

theorem cre_comm (x y : 𝔤) (m n : ℕ) (u : X) :
    A.cre (x, m) (A.cre (y, n) u) =
      A.cre (y, n) (A.cre (x, m) u) + A.cre (⁅x, y⁆, m + n + 1) u := A.comm m n x y u

/-- The span of the words of length at most `n`, acting on a vector. -/
def creSpan (u : X) (n : ℕ) : Submodule ℂ X :=
  Submodule.span ℂ {x | ∃ L : List (𝔤 × ℕ), L.length ≤ n ∧ x = A.creWord L u}

variable {A}

theorem creWord_mem {u : X} {L : List (𝔤 × ℕ)} {n : ℕ} (h : L.length ≤ n) :
    A.creWord L u ∈ A.creSpan u n := Submodule.subset_span ⟨L, h, rfl⟩

theorem creSpan_mono {u : X} {m n : ℕ} (h : m ≤ n) : A.creSpan u m ≤ A.creSpan u n :=
  Submodule.span_mono fun _ ⟨L, hL, hx⟩ => ⟨L, hL.trans h, hx⟩

theorem cre_mem {u x : X} {n : ℕ} (hx : x ∈ A.creSpan u n) (a : 𝔤 × ℕ) :
    A.cre a x ∈ A.creSpan u (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, hL, rfl⟩ := hy
    exact creWord_mem (L := a :: L) (Nat.succ_le_succ hL)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- **A permutation of the letters** changes the vector of a word by shorter words. -/
theorem creWord_perm (u : X) {L L' : List (𝔤 × ℕ)} (h : L.Perm L') : ∀ n : ℕ, L.length = n + 1 →
    A.creWord L u - A.creWord L' u ∈ A.creSpan u n := by
  induction h with
  | nil => exact fun n hn => absurd hn (by simp)
  | cons a h ih =>
    intro n hn
    rw [creWord_cons, creWord_cons, ← map_sub]
    cases n with
    | zero =>
      have h0 := List.eq_nil_of_length_eq_zero (Nat.succ_injective hn)
      subst h0
      rw [List.nil_perm.mp h, sub_self, map_zero]
      exact Submodule.zero_mem _
    | succ n => exact cre_mem (ih n (Nat.succ_injective hn)) a
  | swap a b L =>
    intro n hn
    obtain ⟨x, m⟩ := a
    obtain ⟨y, m'⟩ := b
    simp only [creWord_cons]
    rw [cre_comm, add_sub_cancel_left]
    exact creWord_mem (L := (⁅y, x⁆, m' + m + 1) :: L) (by
      rw [List.length_cons, List.length_cons] at hn
      rw [List.length_cons]
      omega)
  | trans h₁ _ ih₁ ih₂ =>
    intro n hn
    have h1 := Submodule.add_mem _ (ih₁ n hn) (ih₂ n (h₁.length_eq ▸ hn))
    rwa [sub_add_sub_cancel] at h1

section Basis

variable {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℂ 𝔤)

omit [LinearOrder ι] in
/-- The words in the vectors of a basis span. -/
theorem creSpan_le_letters (u : X) (n : ℕ) : A.creSpan u n ≤
    Submodule.span ℂ {x | ∃ L : List (ι ×ₗ ℕ), L.length ≤ n ∧
      x = A.creWord (L.map (VacuumBasis.letter b)) u} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, hL, rfl⟩
  induction L generalizing n with
  | nil => exact Submodule.subset_span ⟨[], Nat.zero_le _, rfl⟩
  | cons a L ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rw [List.length_cons] at hL; omega⟩
    have h1 := ih m (Nat.succ_le_succ_iff.mp hL)
    obtain ⟨x, l⟩ := a
    rw [creWord_cons]
    clear hL
    induction b.mem_span x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine Submodule.span_induction (p := fun y _ => A.cre (b i, l) y ∈ _) ?_ ?_ ?_ ?_ h1
      · rintro _ ⟨L', hL', rfl⟩
        exact Submodule.subset_span ⟨toLex (i, l) :: L', Nat.succ_le_succ hL', rfl⟩
      · rw [map_zero]
        exact Submodule.zero_mem _
      · exact fun y z _ _ hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz
      · exact fun c y _ hy => by rw [map_smul]; exact Submodule.smul_mem _ c hy
    | zero =>
      have h2 : A.cre (0, l) = 0 := map_zero (A.op _)
      rw [h2, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have h2 : A.cre (x + y, l) = A.cre (x, l) + A.cre (y, l) := map_add (A.op _) x y
      rw [h2, LinearMap.add_apply]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have h2 : A.cre (c • x, l) = c • A.cre (x, l) := map_smul (A.op _) c x
      rw [h2, LinearMap.smul_apply]
      exact Submodule.smul_mem _ c hx

/-- The ordered word of a multiset of letters. -/
def ordWord (u : X) (m : Multiset (ι ×ₗ ℕ)) : X :=
  A.creWord ((m.sort (· ≤ ·)).map (VacuumBasis.letter b)) u

/-- **The ordered words span.** -/
theorem creWord_mem_ordered (u : X) : ∀ (n : ℕ) (L : List (ι ×ₗ ℕ)), L.length = n →
    A.creWord (L.map (VacuumBasis.letter b)) u ∈
      Submodule.span ℂ (Set.range (A.ordWord b u)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hL
    have h0 : A.ordWord b u L ∈ Submodule.span ℂ (Set.range (A.ordWord b u)) :=
      Submodule.subset_span ⟨_, rfl⟩
    cases n with
    | zero =>
      rw [List.eq_nil_of_length_eq_zero hL] at h0 ⊢
      simpa [ordWord] using h0
    | succ n =>
      have hp : L.Perm ((L : Multiset (ι ×ₗ ℕ)).sort (· ≤ ·)) :=
        Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _).symm
      have h1 := creWord_perm (A := A) u (hp.map (VacuumBasis.letter b)) n (by
        rw [List.length_map, hL])
      have h2 : A.creSpan u n ≤ Submodule.span ℂ (Set.range (A.ordWord b u)) :=
        (creSpan_le_letters b u n).trans (Submodule.span_le.mpr (by
          rintro _ ⟨L', hL', rfl⟩
          exact ih _ (Nat.lt_succ_of_le hL') L' rfl))
      have h3 := Submodule.add_mem _ (h2 h1) h0
      rwa [ordWord, sub_add_cancel] at h3

theorem creSpan_le_ordered (u : X) (n : ℕ) :
    A.creSpan u n ≤ Submodule.span ℂ (Set.range (A.ordWord b u)) :=
  (creSpan_le_letters b u n).trans (Submodule.span_le.mpr (by
    rintro _ ⟨L, -, rfl⟩
    exact creWord_mem_ordered b u _ L rfl))

end Basis

/-! ## §2  Maps that commute with the creation modes -/

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

variable (A) in
/-- The product of two creation modules. -/
def prod (B : CreationModule 𝔤 Y) : CreationModule 𝔤 (X × Y) where
  op n :=
    { toFun := fun x => (A.op n x).prodMap (B.op n x)
      map_add' := fun x y => by
        refine LinearMap.ext fun u => Prod.ext ?_ ?_
        · exact LinearMap.congr_fun (map_add (A.op n) x y) u.1
        · exact LinearMap.congr_fun (map_add (B.op n) x y) u.2
      map_smul' := fun c x => by
        refine LinearMap.ext fun u => Prod.ext ?_ ?_
        · exact LinearMap.congr_fun (map_smul (A.op n) c x) u.1
        · exact LinearMap.congr_fun (map_smul (B.op n) c x) u.2 }
  comm m n x y u := Prod.ext (A.comm m n x y u.1) (B.comm m n x y u.2)

variable {B : CreationModule 𝔤 Y}

theorem prod_creWord (L : List (𝔤 × ℕ)) (u : X) (y : Y) :
    (A.prod B).creWord L (u, y) = (A.creWord L u, B.creWord L y) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [creWord_cons, ih]; rfl

/-- The vectors that are obtained from a vector by words in the creation modes. -/
def creAll (A : CreationModule 𝔤 X) (u : X) : Submodule ℂ X := ⨆ n, A.creSpan u n

theorem creWord_mem_creAll (u : X) (L : List (𝔤 × ℕ)) : A.creWord L u ∈ A.creAll u :=
  Submodule.mem_iSup_of_mem L.length (creWord_mem le_rfl)

theorem cre_mem_creAll {u x : X} (hx : x ∈ A.creAll u) (a : 𝔤 × ℕ) : A.cre a x ∈ A.creAll u := by
  have hdir : Directed (· ≤ ·) (A.creSpan u) :=
    directed_of_isDirected_le fun _ _ h => creSpan_mono h
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hx
  exact Submodule.mem_iSup_of_mem (n + 1) (cre_mem hn a)

/-- **The universal property of a free module over the creation modes.**  Let the ordered words in
the creation modes on a vector `u` be linearly independent, and let the words on `u` span.  Then for
every vector `y` of a creation module there is a linear map that takes `u` to `y` and commutes with
the creation modes. -/
theorem exists_creation_map {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℂ 𝔤) {u : X}
    (hli : LinearIndependent ℂ (A.ordWord b u)) (hspan : A.creAll u = ⊤)
    (B : CreationModule 𝔤 Y) (y : Y) :
    ∃ φ : X →ₗ[ℂ] Y, φ u = y ∧ ∀ a x, φ (A.cre a x) = B.cre a (φ x) := by
  let G : Submodule ℂ (X × Y) := (A.prod B).creAll (u, y)
  have hle : G ≤ Submodule.span ℂ (Set.range ((A.prod B).ordWord b (u, y))) :=
    iSup_le fun n => creSpan_le_ordered b _ n
  have hord : ∀ m, (A.prod B).ordWord b (u, y) m = (A.ordWord b u m, B.ordWord b y m) := fun m =>
    prod_creWord _ u y
  let f : G →ₗ[ℂ] X := LinearMap.fst ℂ X Y ∘ₗ G.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨z, hz⟩ h0
    have h1 : z.1 = 0 := LinearMap.mem_ker.mp h0
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hle hz)
    have h2 : (c.sum fun m r => r • A.ordWord b u m) = 0 := by
      rw [← h1, ← hc, Finsupp.sum, Finsupp.sum, Prod.fst_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [hord]; rfl
    have h3 : c = 0 := by
      have h4 := linearIndependent_iff.mp hli c
      exact h4 (by rw [Finsupp.linearCombination_apply]; exact h2)
    refine Subtype.ext ?_
    change z = 0
    rw [← hc, h3, Finsupp.sum_zero_index]
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hspan]
    refine iSup_le fun n => Submodule.span_le.mpr ?_
    rintro _ ⟨L, -, rfl⟩
    exact ⟨⟨_, creWord_mem_creAll (A := A.prod B) (u, y) L⟩, congrArg Prod.fst (prod_creWord L u y)⟩
  let e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  have he : ∀ z : G, e.symm z.1.1 = z := fun z => e.symm_apply_apply z
  refine ⟨LinearMap.snd ℂ X Y ∘ₗ G.subtype ∘ₗ e.symm.toLinearMap, ?_, fun a x => ?_⟩
  · exact congrArg (fun z : G => z.1.2) (he ⟨(u, y), creWord_mem_creAll (A := A.prod B) (u, y) []⟩)
  · obtain ⟨z, rfl⟩ := hsurj x
    have h1 : f ⟨(A.prod B).cre a z.1, cre_mem_creAll z.2 a⟩ = A.cre a (f z) := rfl
    have h2 := he ⟨(A.prod B).cre a z.1, cre_mem_creAll z.2 a⟩
    have h3 := he z
    change (e.symm (A.cre a (f z)) : X × Y).2 = B.cre a (e.symm (f z) : X × Y).2
    rw [← h1]
    exact (congrArg (fun z : G => z.1.2) h2).trans
      (congrArg (fun z : G => B.cre a z.1.2) h3.symm)

/-- Two maps that commute with the creation modes and agree on `u` are equal. -/
theorem creation_map_ext {u : X} (hspan : A.creAll u = ⊤) {φ ψ : X →ₗ[ℂ] Y}
    (hφ : ∀ a x, φ (A.cre a x) = B.cre a (φ x)) (hψ : ∀ a x, ψ (A.cre a x) = B.cre a (ψ x))
    (h : φ u = ψ u) : φ = ψ := by
  have key : ∀ L : List (𝔤 × ℕ), φ (A.creWord L u) = ψ (A.creWord L u) := fun L => by
    induction L with
    | nil => exact h
    | cons a L ih => rw [creWord_cons, hφ, hψ, ih]
  refine LinearMap.eqLocus_eq_top.mp (top_le_iff.mp (hspan ▸ iSup_le fun n =>
    Submodule.span_le.mpr ?_))
  rintro _ ⟨L, -, rfl⟩
  exact key L

end CreationModule

/-! ## §3  The vacuum module -/

section Vacuum

variable (hκ : κ.IsInvariant)

theorem vacuum_creWord (L : List (𝔤 × ℕ)) :
    (vacuumSmooth hκ k).creation.creWord L (vacuumVector κ hκ k) = negWord κ hκ k L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [CreationModule.creWord_cons, ih]; rfl

theorem vacuum_creAll : (vacuumSmooth hκ k).creation.creAll (vacuumVector κ hκ k) = ⊤ := by
  rw [← top_le_iff, ← negSpan_eq_top κ hκ k]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, rfl⟩
  rw [← vacuum_creWord hκ]
  exact CreationModule.creWord_mem_creAll _ L

section Basis

variable {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℂ 𝔤)

/-- The ordered words form a basis of the vacuum module. -/
theorem vacuum_ordWord (m : Multiset (ι ×ₗ ℕ)) :
    (vacuumSmooth hκ k).creation.ordWord b (vacuumVector κ hκ k) m =
      (VacuumBasis.ΦEquiv κ hκ b k).symm (Finsupp.single m 1) := by
  rw [LinearEquiv.eq_symm_apply, CreationModule.ordWord, vacuum_creWord]
  refine (VacuumBasis.Φ_negWord_sorted κ hκ b k _ (Multiset.pairwise_sort m (· ≤ ·))).trans ?_
  rw [Multiset.sort_eq]

theorem vacuum_ordWord_linearIndependent :
    LinearIndependent ℂ ((vacuumSmooth hκ k).creation.ordWord b (vacuumVector κ hκ k)) := by
  have h : (vacuumSmooth hκ k).creation.ordWord b (vacuumVector κ hκ k) =
      fun m => ((Finsupp.basisSingleOne).map (VacuumBasis.ΦEquiv κ hκ b k).symm) m :=
    funext fun m => by
      rw [vacuum_ordWord, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  rw [h]
  exact Module.Basis.linearIndependent _

end Basis

variable {hκ} {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

theorem exists_createMap (B : CreationModule 𝔤 Y) (y : Y) : ∃ φ : vacuumSpace κ hκ k →ₗ[ℂ] Y,
    φ (vacuumVector κ hκ k) = y ∧
      ∀ a x, φ ((vacuumSmooth hκ k).creation.cre a x) = B.cre a (φ x) := by
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  exact CreationModule.exists_creation_map (Module.Basis.ofVectorSpace ℂ 𝔤)
    (vacuum_ordWord_linearIndependent hκ _) (vacuum_creAll hκ) B y

variable (hκ k) in
/-- **The map `u 𝟙 ↦ u y`** from the vacuum module to a creation module, for the words `u` in the
creation modes. -/
def createMap (B : CreationModule 𝔤 Y) : Y →ₗ[ℂ] vacuumSpace κ hκ k →ₗ[ℂ] Y where
  toFun y := (exists_createMap B y).choose
  map_add' y z := by
    refine CreationModule.creation_map_ext (vacuum_creAll hκ)
      (exists_createMap B (y + z)).choose_spec.2
      (fun a x => ?_) ?_
    · rw [LinearMap.add_apply, LinearMap.add_apply, (exists_createMap B y).choose_spec.2,
        (exists_createMap B z).choose_spec.2, map_add]
    · rw [LinearMap.add_apply, (exists_createMap B (y + z)).choose_spec.1,
        (exists_createMap B y).choose_spec.1, (exists_createMap B z).choose_spec.1]
  map_smul' c y := by
    refine CreationModule.creation_map_ext (vacuum_creAll hκ)
      (exists_createMap B (c • y)).choose_spec.2
      (fun a x => ?_) ?_
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, RingHom.id_apply,
        (exists_createMap B y).choose_spec.2, map_smul]
    · rw [LinearMap.smul_apply, RingHom.id_apply, (exists_createMap B (c • y)).choose_spec.1,
        (exists_createMap B y).choose_spec.1]

@[simp] theorem createMap_vacuum (B : CreationModule 𝔤 Y) (y : Y) :
    createMap k hκ B y (vacuumVector κ hκ k) = y :=
  (exists_createMap B y).choose_spec.1

/-- The map commutes with the creation modes. -/
theorem createMap_op (B : CreationModule 𝔤 Y) (y : Y) (n : ℕ) (x : 𝔤) (v : vacuumSpace κ hκ k) :
    createMap k hκ B y ((vacuumSmooth hκ k).op (-(n : ℤ) - 1) x v) =
      B.op n x (createMap k hκ B y v) :=
  (exists_createMap B y).choose_spec.2 (x, n) v

variable (B : SmoothModule κ k Y)

variable (hκ) in
/-- **The map `u 𝟙 ↦ u y`** from the vacuum module to a smooth module of the same level. -/
def createOn : Y →ₗ[ℂ] vacuumSpace κ hκ k →ₗ[ℂ] Y := createMap k hκ B.creation

@[simp] theorem createOn_vacuum (y : Y) : createOn hκ B y (vacuumVector κ hκ k) = y :=
  createMap_vacuum _ y

/-- The map commutes with the creation modes. -/
theorem createOn_op (y : Y) (n : ℕ) (x : 𝔤) (v : vacuumSpace κ hκ k) :
    createOn hκ B y ((vacuumSmooth hκ k).op (-(n : ℤ) - 1) x v) =
      B.op (-(n : ℤ) - 1) x (createOn hκ B y v) :=
  createMap_op _ y n x v

theorem createOn_creWord (y : Y) (L : List (𝔤 × ℕ)) (v : vacuumSpace κ hκ k) :
    createOn hκ B y ((vacuumSmooth hκ k).creation.creWord L v) =
      B.creation.creWord L (createOn hκ B y v) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [CreationModule.creWord_cons, CreationModule.creWord_cons, ← ih]
    exact createOn_op B y a.2 a.1 _

end Vacuum

/-! ## §4  The Weyl modules -/

section Weyl

variable (hκ : κ.IsInvariant) {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E)

theorem weyl_creWord {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℂ 𝔤) (L : List (ι ×ₗ ℕ))
    (e : E) : (weylSmooth hκ (k := k) ρ).creation.creWord (L.map (VacuumBasis.letter b))
      (weylBottom hκ ρ e) =
      weylWord hκ ρ b L e := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, CreationModule.creWord_cons, ih, weylWord_cons]; rfl

variable (k) in
/-- **The Weyl module is a sum of copies of the vacuum module** for the creation modes: the map
`e ⊗ u 𝟙 ↦ u e`, for the words `u` in the creation modes, is an isomorphism. -/
theorem createOn_weyl_bijective : Function.Bijective (TensorProduct.lift
    (createOn hκ (weylSmooth hκ (k := k) ρ) ∘ₗ weylBottom hκ ρ)) := by
  let b := Module.Basis.ofVectorSpace ℂ 𝔤
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  let e : E ⊗[ℂ] vacuumSpace κ hκ k ≃ₗ[ℂ] WeylModule hκ k ρ :=
    ((TensorProduct.congr (LinearEquiv.refl ℂ E) (VacuumBasis.ΦEquiv κ hκ b k)).trans
      (TensorProduct.finsuppScalarRight ℂ ℂ E _)).trans (weylEquiv hκ ρ b).symm
  have h : TensorProduct.lift (createOn hκ (weylSmooth hκ (k := k) ρ) ∘ₗ weylBottom hκ ρ) =
      e.toLinearMap := by
    refine TensorProduct.ext' fun x v => ?_
    obtain ⟨c, rfl⟩ := (VacuumBasis.ΦEquiv κ hκ b k).symm.surjective v
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, TensorProduct.tmul_zero, map_zero, map_zero]
    | add c d hc hd => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hc, hd]
    | single m r =>
      have h1 : Finsupp.single m r = r • Finsupp.single m (1 : ℂ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, TensorProduct.tmul_smul, map_smul, map_smul]
      congr 1
      rw [TensorProduct.lift.tmul, LinearMap.comp_apply, ← vacuum_ordWord hκ b m,
        CreationModule.ordWord, createOn_creWord, createOn_vacuum, weyl_creWord]
      change _ = (weylEquiv hκ ρ b).symm (TensorProduct.finsuppScalarRight ℂ ℂ E _
        (x ⊗ₜ (VacuumBasis.ΦEquiv κ hκ b k) ((vacuumSmooth hκ k).creation.ordWord b _ m)))
      rw [vacuum_ordWord, LinearEquiv.apply_symm_apply, TensorProduct.finsuppScalarRight_apply_tmul,
        Finsupp.sum_single_index (by rw [zero_smul, Finsupp.single_zero]), one_smul,
        weylEquiv_symm_single]
  rw [h]
  exact e.bijective

variable {ρ} {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- **The Weyl module is free over the creation modes**: every linear map from the bottom to a
creation module extends to a map that commutes with the creation modes. -/
theorem exists_weyl_creation_map (B : CreationModule 𝔤 Y) (f : E →ₗ[ℂ] Y) :
    ∃ φ : WeylModule hκ k ρ →ₗ[ℂ] Y, (∀ e, φ (weylBottom hκ ρ e) = f e) ∧
      ∀ (n : ℕ) (x : 𝔤) (u : WeylModule hκ k ρ),
        φ ((weylSmooth hκ ρ).op (-(n : ℤ) - 1) x u) = B.op n x (φ u) := by
  let e := LinearEquiv.ofBijective _ (createOn_weyl_bijective k hκ ρ)
  have he : ∀ (y : E) (v : vacuumSpace κ hκ k),
      e (y ⊗ₜ v) = createOn hκ (weylSmooth hκ (k := k) ρ) (weylBottom hκ ρ y) v := fun y v => rfl
  have h1 : ∀ (y : E) (v : vacuumSpace κ hκ k), (TensorProduct.lift (createMap k hκ B ∘ₗ f) ∘ₗ
      e.symm.toLinearMap) (createOn hκ (weylSmooth hκ (k := k) ρ) (weylBottom hκ ρ y) v) =
        createMap k hκ B (f y) v := fun y v => by
    rw [← he, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
      TensorProduct.lift.tmul, LinearMap.comp_apply]
  refine ⟨TensorProduct.lift (createMap k hκ B ∘ₗ f) ∘ₗ e.symm.toLinearMap, fun y => ?_,
    fun n x u => ?_⟩
  · have h2 := h1 y (vacuumVector κ hκ k)
    rwa [createOn_vacuum, createMap_vacuum] at h2
  · obtain ⟨t, rfl⟩ := e.surjective u
    induction t with
    | add t t' h h' => simp only [map_add, h, h']
    | tmul y v => rw [he, ← createOn_op, h1, h1, createMap_op]

end Weyl

end

end VOA.AffineGeneral
