/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetTwoLabels
import VOA.Examples.WNJointKernel

/-!
# The coset construction of the degenerate modules of `W_N`

Let `N = n + 2`, let `M_w` be the module of `L₁(𝔰𝔩_N)` given by the spectral flow with an integral
weight `w`, for `w = 0` the algebra `L₁(𝔰𝔩_N)` itself, and let `k` be an irrational level.  This
file is the case of the trivial representation in `Examples.TypeACosetTwoLabels`, for the module
`V^k(𝔰𝔩_N) ⊗ M_w`.  The coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, which is `W_N` at the parameter
`α = −1/(k + N + 1)`, acts on it by the products `a₍ₘ₎u` (`cosetModule`, `cosetAct_tmul`), and
commutes with the diagonal currents, which have the level `k + 1` (`cosetDiag`).

**Theorem** (`nonempty_cosetMultEquiv`, `cosetMultModule_irreducible`).  Let `μ` be a dominant
weight with `∑_i μ_i = ∑_i w_i`.  The space of the highest weight vectors of weight `μ` of the
diagonal currents in `V^k(𝔰𝔩_N) ⊗ M_w` is an irreducible module of the coset, isomorphic to the
degenerate module `T_ν` of `W_N`, `ν = −μ ∘ rev`: the joint kernel of the shifted screening
operators in the Fock module of momentum `(α + 1) ν` (`Examples.WNDegenerate`).

**Theorem** (`exists_cosetDecomposition`).

  `V^k(𝔰𝔩_N) ⊗ M_w ≅ ⨁_μ V^{k+1}(F_μ) ⊗ T_ν(μ)`,   `ν(μ) = −μ ∘ rev`,

as a module of the affine Lie algebra at the level `k + 1` and of `W_N`; the sum is over the
dominant weights `μ` with the same sum of entries as `w`, and `F_μ` is the irreducible
representation of highest weight `μ`.

The vacuum module `V^k(𝔰𝔩_N)` is the Weyl module of the trivial representation
(`AffineGeneral.weylVacuumEquiv`), and the module `T_{ν,0}` with two labels is the joint kernel
`T_ν` (`Miura.twoLabelEquivDegenerate`).

## Main declarations

* `DSSln.vacuumTensorEquiv`, **`cosetDiag`**, `cosetAct`, `cosetAct_tmul`, `op_cosetAct`,
  **`cosetModule`**.
* `cosetDegenerate` — `T_ν` as a module of the coset.
* `CosetMult`, **`cosetMultModule`**, `cosetMultEquiv`.
* **`nonempty_cosetMultEquiv`**, `cosetMultModule_irreducible`.
* `IsCosetDecomposition`, **`exists_cosetDecomposition`**.

## References
* P. Goddard, A. Kent and D. Olive, *Unitary representations of the Virasoro and super-Virasoro
  algebras*, Commun. Math. Phys. 103 (1986) 105–119, for `N = 2`.
* T. Arakawa, T. Creutzig and A. Linshaw, *W-algebras as coset vertex algebras*, Invent. Math. 218
  (2019) 145–195, arXiv:1801.03822, Theorem 11.1.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura TypeAWeyl WeakModule TraceFactor
open scoped TensorProduct DirectSum
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §1  General facts -/

section General

variable {X X' Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
  [AddCommGroup Y] [Module ℂ Y]

theorem conj_apply_equiv (e : X ≃ₗ[ℂ] X') (T : End ℂ X) (u : X) : e.conj T (e u) = e (T u) := by
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]

theorem congr_finsum (e : X ≃ₗ[ℂ] X') (f : ℤ → X) (g : ℤ → Y) :
    TensorProduct.congr e (LinearEquiv.refl ℂ Y) (∑ᶠ j, f j ⊗ₜ[ℂ] g j) =
      ∑ᶠ j, e (f j) ⊗ₜ[ℂ] g j :=
  (TensorProduct.congr e (LinearEquiv.refl ℂ Y)).toAddEquiv.map_finsum _

/-- An operator that commutes with `D`, after conjugation. -/
theorem conj_comm {e : X ≃ₗ[ℂ] X'} {T D : End ℂ X} {D' : End ℂ X'} (h : ∀ u, D' (e u) = e (D u))
    (hT : ∀ u, D (T u) = T (D u)) (u : X') : D' (e.conj T u) = e.conj T (D' u) := by
  obtain ⟨u, rfl⟩ := e.surjective u
  rw [conj_apply_equiv, h, h, conj_apply_equiv, hT]

/-- A grading and integral weights along an isomorphism that intertwines the currents. -/
theorem exists_grading {n : ℕ} [NeZero n] {k : ℂ} {v : X} {v' : X'}
    {A : VacuumCurrents (MatrixCurrent.form (Fin n)) k v}
    {A' : VacuumCurrents (MatrixCurrent.form (Fin n)) k v'} {G : ℕ → Submodule ℂ X} {c c' : ℂ}
    (h : IntegralGrading A G) (hA : ((matrixAction A).shift c).Integral) (hc : c = c')
    (e : X ≃ₗ[ℂ] X') (he : ∀ (m : ℤ) x u, A'.op m x (e u) = e (A.op m x u)) :
    (∃ G', IntegralGrading A' G') ∧ ((matrixAction A').shift c').Integral :=
  ⟨⟨_, h.map e he⟩, hc ▸ integral_shift_map hA e he⟩

end General

variable {n : ℕ}

/-! ## §2  The vacuum module in the first factor -/

section Vacuum

variable (k : TraceLevel n) (w : Fin (n + 2) → ℤ)

/-- **The product of the vacuum module with `M_w`** is that of the Weyl module of the trivial
representation with `M_w`. -/
def vacuumTensorEquiv :
    WeylModule (slD n).invariant k.val (0 : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ ℂ) ⊗[ℂ] L1Space n ≃ₗ[ℂ]
      Vacuum (slD n) k.val ⊗[ℂ] L1Space n :=
  TensorProduct.congr (weylVacuumEquiv (slD n).invariant k.val) (LinearEquiv.refl ℂ (L1Space n))

/-- **The diagonal currents** on `V^k(𝔰𝔩_N) ⊗ M_w`, at the level `k + 1`. -/
def cosetDiag : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) (k.val + 1)
    (vacuumA (slD n) k.val ⊗ₜ[ℂ] (0 : L1Space n)) :=
  (universal (slD n) k.val).tensor (flowCur (l1_cartanModel n) (l1_integral n) w)

theorem vacuumTensorEquiv_op (m : ℤ) (x : sl (Fin (n + 2)) ℂ)
    (u : WeylModule (slD n).invariant k.val (0 : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ ℂ) ⊗[ℂ] L1Space n) :
    (cosetDiag k w).op m x (vacuumTensorEquiv k u) =
      vacuumTensorEquiv k
        ((flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val 0).op m x u) :=
  tensor_op_rTensor (weylSmooth (slD n).invariant (k := k.val) 0).currents
    (universal (slD n) k.val) (flowCur (l1_cartanModel n) (l1_integral n) w)
    (weylVacuumEquiv (slD n).invariant k.val)
    (fun m x u => weylVacuumEquiv_op (slD n).invariant (k := k.val) m x u) m x u

/-- **The action of `V^k ⊗ L₁` on `V^k ⊗ M_w`**, `a₍ₘ₎u`: the tensor product of the action of `V^k`
on itself and that of `L₁` on `M_w` (`cosetAct_tmul`). -/
def cosetAct (a : Vacuum (slD n) k.val ⊗[ℂ] L1Space n) (m : ℤ) :
    End ℂ (Vacuum (slD n) k.val ⊗[ℂ] L1Space n) :=
  (vacuumTensorEquiv k).conj (cosetWeylAct k w trivial_irreducible a m)

theorem cosetAct_vacuumTensorEquiv (a : Vacuum (slD n) k.val ⊗[ℂ] L1Space n) (m : ℤ)
    (u : WeylModule (slD n).invariant k.val (0 : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ ℂ) ⊗[ℂ] L1Space n) :
    cosetAct k w a m (vacuumTensorEquiv k u) =
      vacuumTensorEquiv k (cosetWeylAct k w trivial_irreducible a m u) :=
  conj_apply_equiv (vacuumTensorEquiv k) (cosetWeylAct k w trivial_irreducible a m) u

/-- **The action on pure tensors**: `(x ⊗ y)₍ₘ₎(x' ⊗ y') = ∑_j x₍₋ⱼ₋₁₎x' ⊗ y₍ₘ₊ⱼ₎y'`, with the
products of `V^k` and the action of `L₁` on `M_w`. -/
theorem cosetAct_tmul (x x' : Vacuum (slD n) k.val) (y y' : L1Space n) (m : ℤ) :
    cosetAct k w (x ⊗ₜ[ℂ] y) m (x' ⊗ₜ[ℂ] y') =
      ∑ᶠ j : ℤ, mode ((affineVOA (slD n) k.val (traceLevel_shift k)).Y x) (-j - 1) x' ⊗ₜ[ℂ]
        mode ((flowModule (l1_cartanModel n) (l1_integral n) w).YM y) (m + j) y' := by
  let e := weylVacuumEquiv (slD n).invariant k.val
  have h1 : vacuumTensorEquiv k (e.symm x' ⊗ₜ[ℂ] y') = x' ⊗ₜ[ℂ] y' :=
    congrArg (· ⊗ₜ[ℂ] y') (e.apply_symm_apply x')
  have h2 := cosetAct_vacuumTensorEquiv k w (x ⊗ₜ[ℂ] y) m (e.symm x' ⊗ₜ[ℂ] y')
  have h3 := congrArg (vacuumTensorEquiv k)
    (cosetWeylAct_tmul k w trivial_irreducible x y m (e.symm x') y')
  have h4 := congr_finsum e
    (fun j => mode ((weylMod n k.val (traceLevel_shift k) 0).YM x) (-j - 1) (e.symm x'))
    (fun j => mode ((flowModule (l1_cartanModel n) (l1_integral n) w).YM y) (m + j) y')
  have h5 : ∀ j : ℤ, e (mode ((weylMod n k.val (traceLevel_shift k) 0).YM x) (-j - 1) (e.symm x')) =
      mode ((affineVOA (slD n) k.val (traceLevel_shift k)).Y x) (-j - 1) x' := fun j =>
    ((weylAdjointEquiv (slD n) (traceLevel_shift k)).map_mode x (-j - 1) (e.symm x')).trans
      (congrArg (fun z => mode ((affineVOA (slD n) k.val (traceLevel_shift k)).Y x) (-j - 1) z)
        (e.apply_symm_apply x'))
  exact (congrArg (cosetAct k w (x ⊗ₜ[ℂ] y) m) h1).symm.trans
    (h2.trans (h3.trans (h4.trans (finsum_congr fun j => congrArg (· ⊗ₜ[ℂ] _) (h5 j)))))

/-- **The coset commutes with the diagonal currents.** -/
theorem op_cosetAct (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (j : ℤ)
    (x : sl (Fin (n + 2)) ℂ) (m : ℤ) (u : Vacuum (slD n) k.val ⊗[ℂ] L1Space n) :
    (cosetDiag k w).op j x (cosetAct k w a.1 m u) =
      cosetAct k w a.1 m ((cosetDiag k w).op j x u) :=
  conj_comm (e := vacuumTensorEquiv k) (vacuumTensorEquiv_op k w j x)
    (op_cosetWeylAct k w trivial_irreducible a j x m) u

/-- **`V^k(𝔰𝔩_N) ⊗ M_w` as a module of the coset** of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, at every level `k` of
the coset construction (`TraceLevel`): a state `a` acts by the products `a₍ₘ₎u` (`cosetAct`). -/
def cosetModule : WeakModule (cosetVOA k) (Vacuum (slD n) k.val ⊗[ℂ] L1Space n) :=
  (cosetWeylModule k w trivial_irreducible).transport (vacuumTensorEquiv k).symm

theorem cosetModule_mode (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ)
    (u : Vacuum (slD n) k.val ⊗[ℂ] L1Space n) :
    mode ((cosetModule k w).YM a) m u = cosetAct k w a.1 m u :=
  congrArg (vacuumTensorEquiv k) (LinearMap.congr_fun
    (cosetWeylModule_mode k w trivial_irreducible a m) ((vacuumTensorEquiv k).symm u))

end Vacuum

/-! ## §3  The degenerate modules as modules of the coset -/

section Degenerate

variable {k : TraceLevel n} (hk : ∀ q : ℚ, k.val ≠ q)

/-- **The degenerate module `T_ν` of `W_N` as a module of the coset.** -/
def cosetDegenerate (ν : Fin (n + 2) → ℤ) :
    WeakModule (cosetVOA k) (degenerate (cosetAlpha k) ν) :=
  (degenerateModule (cosetAlpha k) (cosetAlpha_ne k) n ν).comap
    (cosetEquivW_isVOAHom k (level_parameter hk) (lowInjective_of_nonrational k hk))

/-- The coset acts on `T_ν` through its isomorphism with `W_N`. -/
theorem cosetDegenerate_mode (ν : Fin (n + 2) → ℤ)
    (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ)
    (x : degenerate (cosetAlpha k) ν) : mode ((cosetDegenerate hk ν).YM a) m x =
      mode ((degenerateModule (cosetAlpha k) (cosetAlpha_ne k) n ν).YM
        (cosetEquivW k (lowInjective_of_nonrational k hk) (level_parameter hk) a)) m x := by
  unfold cosetDegenerate
  exact comap_mode _ _ a m x

/-- The module with the labels `ν` and `0` is the degenerate module `T_ν`. -/
def cosetTwoLabelEquiv {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    (cosetTwoLabel hk ν 0).Equiv (cosetDegenerate hk ν) :=
  (twoLabelEquivDegenerate hν (cosetAlpha_ne k) (cosetAlpha_irrational hk)).comap
    (cosetEquivW_isVOAHom k (level_parameter hk) (lowInjective_of_nonrational k hk))

theorem nonempty_cosetTwoLabelEquiv {ν ν' : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) (hν' : ν' = 0) :
    Nonempty ((cosetTwoLabel hk ν ν').Equiv (cosetDegenerate hk ν)) := by
  subst hν'
  exact ⟨cosetTwoLabelEquiv hk hν⟩

end Degenerate

/-! ## §4  The multiplicity spaces -/

section Mult

variable (k : TraceLevel n) (w μ : Fin (n + 2) → ℤ)

/-- **The multiplicity space** of the weight `μ` in `V^k(𝔰𝔩_N) ⊗ M_w`: the highest weight vectors of
weight `μ` of the diagonal currents.  A type of its own, so that the instances stay shallow. -/
def CosetMult : Type := highest (cosetDiag k w) μ

instance : AddCommGroup (CosetMult k w μ) :=
  inferInstanceAs (AddCommGroup (highest (cosetDiag k w) μ))

instance : Module ℂ (CosetMult k w μ) := inferInstanceAs (Module ℂ (highest (cosetDiag k w) μ))

/-- The coset preserves the highest weight vectors of the diagonal currents. -/
theorem cosetAct_mem (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ)
    {u : Vacuum (slD n) k.val ⊗[ℂ] L1Space n} (hu : u ∈ highest (cosetDiag k w) μ) :
    cosetAct k w a.1 m u ∈ highest (cosetDiag k w) μ :=
  map_mem_highest (fun j x u => op_cosetAct k w a j x m u) hu

/-- The highest weight vectors of the diagonal currents of a given weight form a submodule for the
coset. -/
def cosetSub : Submodule' (cosetModule k w) where
  carrier := highest (cosetDiag k w) μ
  act_mem a m u hu := by
    have h : (cosetModule k w).act a m u = cosetAct k w a.1 m u := cosetModule_mode k w a m u
    rw [h]
    exact cosetAct_mem k w μ a m hu

/-- **The multiplicity space as a module of the coset**, a submodule of `V^k(𝔰𝔩_N) ⊗ M_w`. -/
def cosetMultModule : WeakModule (cosetVOA k) (CosetMult k w μ) := (cosetSub k w μ).toWeakModule

/-- The states of the coset act on the multiplicity space as on `V^k(𝔰𝔩_N) ⊗ M_w`. -/
theorem cosetMultModule_mode (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ)
    (u : CosetMult k w μ) :
    (mode ((cosetMultModule k w μ).YM a) m u).1 = cosetAct k w a.1 m u.1 :=
  cosetModule_mode k w a m u.1

/-- The multiplicity space is that of the Weyl module of the trivial representation. -/
def cosetMultLinearEquiv :
    CosetWeylMult k w (0 : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ ℂ) μ ≃ₗ[ℂ] CosetMult k w μ :=
  highestEquiv (vacuumTensorEquiv k) (vacuumTensorEquiv_op k w) μ

theorem coe_cosetMultLinearEquiv
    (u : CosetWeylMult k w (0 : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ ℂ) μ) :
    (cosetMultLinearEquiv k w μ u).1 = vacuumTensorEquiv k u.1 := rfl

theorem cosetMultLinearEquiv_mode (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants)
    (m : ℤ) (u : CosetWeylMult k w (0 : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ ℂ) μ) :
    (cosetMultLinearEquiv k w μ
      (mode ((cosetWeylMultModule k w μ trivial_irreducible).YM a) m u)).1 =
        cosetAct k w a.1 m (vacuumTensorEquiv k u.1) :=
  (congrArg (vacuumTensorEquiv k) (cosetWeylMultModule_mode k w μ trivial_irreducible a m u)).trans
    (cosetAct_vacuumTensorEquiv k w a.1 m u.1).symm

/-- The multiplicity space is that of the Weyl module of the trivial representation, as a module of
the coset. -/
def cosetMultEquiv : (cosetWeylMultModule k w μ trivial_irreducible).Equiv
    (cosetMultModule k w μ) where
  toLinearEquiv := cosetMultLinearEquiv k w μ
  map_mode a m u := Subtype.ext ((cosetMultLinearEquiv_mode k w μ a m u).trans
    (cosetMultModule_mode k w μ a m (cosetMultLinearEquiv k w μ u)).symm)

/-! ## §5  The coset construction -/

private theorem sum_zero_add {μ w : Fin (n + 2) → ℤ} (h : ∑ i, μ i = ∑ i, w i) :
    ∑ i, μ i = ∑ i, (0 : Fin (n + 2) → ℤ) i + ∑ i, w i := by
  rw [h, Pi.zero_def, Finset.sum_const_zero, zero_add]

/-- **The coset construction of the degenerate modules of `W_N`.**  Let `μ` be a dominant weight and
`w` a weight with the same sum of entries, and let the level `k` be irrational.  Then the space of
the highest weight vectors of weight `μ` of the diagonal currents of `V^k(𝔰𝔩_N) ⊗ M_w` is an
irreducible module of the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, isomorphic to the degenerate module `T_ν`
of `W_N`, `ν = −μ ∘ rev`, at the parameter `α = −1/(k + N + 1)`; the coset acts on `T_ν` through its
isomorphism with `W_N`. -/
theorem nonempty_cosetMultEquiv (hk : ∀ q : ℚ, k.val ≠ q) (hμ : ∑ i, μ i = ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    Nonempty ((cosetMultModule k w μ).Equiv (cosetDegenerate hk (dualWeight μ))) :=
  (nonempty_cosetWeylEquiv k w trivial_irreducible hk trivial_isHighestVector
    (sum_zero_add hμ) hdom).elim fun f =>
      (nonempty_cosetTwoLabelEquiv hk (dualWeight_dominant hdom) dualWeight_zero).elim fun g =>
        ⟨(cosetMultEquiv k w μ).symm.trans (f.trans g)⟩

/-- The multiplicity spaces of the dominant weights are irreducible modules of the coset. -/
theorem cosetMultModule_irreducible (hk : ∀ q : ℚ, k.val ≠ q) (hμ : ∑ i, μ i = ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) : (cosetMultModule k w μ).IsIrreducible :=
  (cosetMultEquiv k w μ).symm.irreducible (cosetWeylMultModule_irreducible k w
    trivial_irreducible hk trivial_isHighestVector (sum_zero_add hμ) hdom)

end Mult

/-! ## §6  The decomposition -/

section Decomposition

variable (k : TraceLevel n) {w : Fin (n + 2) → ℤ} (hk : ∀ q : ℚ, k.val ≠ q)

variable (w) in
/-- `V^k(𝔰𝔩_N) ⊗ M_w` is a graded module of the diagonal currents, and its weights lie in one class
modulo the root lattice. -/
theorem exists_cosetDiag_grading : (∃ G, IntegralGrading (cosetDiag k w) G) ∧
    ((matrixAction (cosetDiag k w)).shift ((meanQ w : ℚ) : ℂ)).Integral :=
  exists_grading (twoLabel_grading k w trivial_irreducible 0 trivial_isHighestVector)
    (twoLabel_integral k w trivial_irreducible 0 trivial_isHighestVector)
    (congrArg (fun w => ((meanQ w : ℚ) : ℂ)) (zero_add w)) (vacuumTensorEquiv k)
    (vacuumTensorEquiv_op k w)

variable {F : DominantWeight w → Type*} [∀ μ, AddCommGroup (F μ)] [∀ μ, Module ℂ (F μ)]
  [∀ μ, FiniteDimensional ℂ (F μ)] (σ : ∀ μ, sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ (F μ))

/-- **A decomposition of `V^k(𝔰𝔩_N) ⊗ M_w`** into Weyl modules of level `k + 1`, tensored with the
degenerate modules `T_ν`, `ν = −μ ∘ rev`, of `W_N`: a linear isomorphism that intertwines the
currents, which act on the Weyl modules and by the diagonal currents, and the coset, which acts on
`T_ν` through its isomorphism with `W_N` and on `V^k ⊗ M_w` by the products (`cosetModule`). -/
structure IsCosetDecomposition (Θ : (⨁ μ : DominantWeight w,
    WeylModule (slD n).invariant (k.val + 1) (σ μ) ⊗[ℂ] degenerate (cosetAlpha k)
      (dualWeight μ.1)) ≃ₗ[ℂ] Vacuum (slD n) k.val ⊗[ℂ] L1Space n) : Prop where
  /-- The isomorphism intertwines the currents of level `k + 1`. -/
  op : ∀ μ (m : ℤ) (x : sl (Fin (n + 2)) ℂ) v t,
    Θ (weylSummand σ μ ((weylSmooth (slD n).invariant (σ μ)).op m x v) t) =
      (cosetDiag k w).op m x (Θ (weylSummand σ μ v t))
  /-- The isomorphism intertwines the coset. -/
  act : ∀ μ (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ) v t,
    Θ (weylSummand σ μ v (mode ((cosetDegenerate hk (dualWeight μ.1)).YM a) m t)) =
      mode ((cosetModule k w).YM a) m (Θ (weylSummand σ μ v t))

/-- **The decomposition of `V^k(𝔰𝔩_N) ⊗ M_w`.**  Let `M_w` be the module of `L₁(𝔰𝔩_N)` given by the
spectral flow with an integral weight `w`; for `w = 0` it is `L₁(𝔰𝔩_N)`.  For every dominant weight
`μ` with the same sum of entries as `w` let `F_μ` be a finite-dimensional irreducible representation
of `𝔰𝔩_N` with highest weight `μ`.  At every irrational level `k`

  `V^k(𝔰𝔩_N) ⊗ M_w ≅ ⨁_μ V^{k+1}(F_μ) ⊗ T_ν(μ)`,   `ν(μ) = −μ ∘ rev`,

as a module of the affine Lie algebra at the level `k + 1` and of the coset `W_N`. -/
theorem exists_cosetDecomposition (hirr : ∀ μ, (repAction (σ μ)).Irreducible) {e : ∀ μ, F μ}
    (he : ∀ μ, IsHighestVector (σ μ) μ.1 (e μ)) : ∃ Θ, IsCosetDecomposition k hk σ Θ := by
  obtain ⟨⟨G, h⟩, hA⟩ := exists_cosetDiag_grading k w
  have hF := completeFamily hirr he hA
  let f := fun μ : DominantWeight w =>
    (nonempty_cosetMultEquiv k w μ.1 hk μ.2.2 μ.2.1).some.symm
  let ψ : ∀ μ : DominantWeight w, degenerate (cosetAlpha k) (dualWeight μ.1) ≃ₗ[ℂ]
      highest (cosetDiag k w) μ.1 := fun μ => (f μ).toLinearEquiv
  have hψ : ∀ (μ : DominantWeight w) a m t,
      (ψ μ (mode ((cosetDegenerate hk (dualWeight μ.1)).YM a) m t)).1 =
        cosetAct k w a.1 m (ψ μ t).1 := fun μ a m t =>
    (congrArg Subtype.val ((f μ).map_mode a m t)).trans
      (cosetMultModule_mode k w μ.1 a m ((f μ).toLinearEquiv t))
  exact ⟨weylDecomposition hF h (level_add_one_ne hk) ψ,
    { op := weylDecomposition_op hF h (level_add_one_ne hk) ψ
      act := fun μ a m v t => (weylDecomposition_commutant hF h (level_add_one_ne hk) ψ
        (fun j x u => op_cosetAct k w a j x m u) μ v (hψ μ a m t)).trans
          (cosetModule_mode k w a m _).symm }⟩

end Decomposition

end

end VOA.DSSln
