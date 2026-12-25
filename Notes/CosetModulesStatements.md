# Headline statements: the coset construction of the modules of W_N, and the comparison

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This file documents the headline results on the modules of the diagonal
coset of $V^k(\mathfrak{sl}_N)\otimes L_1(\mathfrak{sl}_N)$ and their
comparison with free fields and with the Drinfeld–Sokolov reduction, in
the format of the [coset statements](CosetStatements.md): the mathematical
statement, the Lean declarations copied verbatim, and a dictionary between
the two. It accompanies the [literature note](CosetModules.md).

Each entry has four parts.

* **Mathematics.** The statement in ordinary notation.
* **Lean.** The declarations, quoted verbatim from the named file up to
  the start of the proof. Each quotation is checked against its source.
* **Dictionary.** What each Lean term means and where the Lean statement
  is stronger, weaker or differently phrased.
* **Status.** The comparison with the literature, what is not claimed,
  and where the hypotheses are instantiated. Witness names refer to
  [the non-vacuity probe](../scripts/audit/CosetModulesNonVacuity.lean).

Section numbers follow the literature note; its section 2 describes
intermediate steps, whose main declarations are in the axiom audit but are
not quoted here. Every theorem and definition quoted here is in the axiom
audit and depends on `propext`, `Classical.choice` and `Quot.sound` only.

## Conventions

* The conventions of the [statements on the coset](TypeACosetStatements.md),
  of the [statements on affine modules](AffineModulesStatements.md), of the
  [statements on modules of W_N](WNModulesStatements.md) and of the
  [statements on reductions](WeylModuleReductionStatements.md) apply. In
  particular $N=n+2$, a level is a term `k : TraceLevel n`, and
  `((universal (slD n) k.val).tensor (l1Cur n)).invariants` is the space
  of the coset $C^k$, `cosetVOA k` the coset as a vertex operator algebra.
  Every irrational number is a level in this sense.
* A level `k : TraceLevel n` satisfies $k+N+1\ne0$ and
  $d(k+N)\notin\{0,N\}$ for every integer $d\ge1$; for these levels the
  library defines the coset as a vertex operator algebra. Most theorems
  assume that the level is irrational: `hk : ∀ q : ℚ, k.val ≠ q`.
* $\alpha=-1/(k+N+1)$ is `cosetAlpha k`, and $\kappa=\alpha+1$ is the
  level of the bosons for $W_N$.
* For a weight $w\in\mathbb Z^N$ let $M_w$ be the spectral flow of
  $L_1(\mathfrak{sl}_N)$ by $w$, a module on the space `L1Space n` of
  $L_1(\mathfrak{sl}_N)$ itself. In Lean it is
  `flowModule (l1_cartanModel n) (l1_integral n) w`. The mode of index $m$
  of $E_{ij}$ acts on it as that of index $m+w_i-w_j$ on
  $L_1(\mathfrak{sl}_N)$, for $i\ne j$, and the vacuum vector has the
  weight $w$. $M_0=L_1(\mathfrak{sl}_N)$
  (`AffineGeneral.MatrixCurrent.flowModule_zero`).
* For a weight $\mu$ let $\mu^*$ be the weight `dualWeight μ`,
  $\mu^*_a=-\mu_{N-1-a}$ (indices from $0$). It is dominant if $\mu$ is.
* `σ` is a representation of $\mathfrak{sl}_N$ on a finite-dimensional
  space $F$, irreducible by `hE : (repAction σ).Irreducible`, and
  `hφ : IsHighestVector σ lam φ` says that $\varphi$ is a highest weight
  vector of weight $\lambda$.

## 1. The coset is W_N at every irrational level

**Mathematics.** Let $k$ be irrational. The coset $C^k$ is isomorphic to
$W_N$ at $\alpha=-1/(k+N+1)$, with the vacuum, all products, the conformal
weights and the conformal vector, and it is isomorphic to the principal
Drinfeld–Sokolov reduction of $V^\ell(\mathfrak{sl}_N)$ at the level with
$(\ell+N)(k+N+1)=k+N$, with the vacuum and all products.

**Lean.**

Source: [VOA/Examples/TypeACosetIrrational.lean](../VOA/Examples/TypeACosetIrrational.lean)

~~~lean
/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Miura algebra `W_N` at every irrational
level** `k`, `N = n + 2`, at `α = −1/(k + N + 1)`: there is a linear isomorphism from the coset onto
the commutant of `W^(1)` in the Miura algebra that preserves the vacuum, all the products, the
conformal weights and the conformal vector.  Every irrational number is a level of `TraceLevel n`
(`TraceFactor.nonrational_basis`). -/
theorem exists_cosetEquivW_of_irrational (α : ℂ) (hα : α + 1 ≠ 0)
    (h : α * (k.val + ((n + 2 : ℕ) : ℂ) + 1) = -1) :
    ∃ e : ((universal (slD n) k.val).tensor (l1Cur n)).invariants ≃ₗ[ℂ]
        ModeCommutant.commutant (Miura.algebra α hα (n + 2)) {Miura.genS α hα (n + 2) 1},
      e (cosetVOA k).vacuum = (Miura.wAlgebra α hα (n + 2) (by omega)).vacuum ∧
      (∀ u m v, e ((cosetVOA k).smul u m v) =
        (Miura.wAlgebra α hα (n + 2) (by omega)).smul (e u) m (e v)) ∧
      (∀ (j : ℤ) u, u ∈ (cosetVOA k).grading j →
        e u ∈ (Miura.wAlgebra α hα (n + 2) (by omega)).grading j) ∧
      e (cosetVOA k).conformalVector =
        (Miura.wAlgebra α hα (n + 2) (by omega)).conformalVector :=
~~~

Source: [VOA/Examples/TypeACosetIrrational.lean](../VOA/Examples/TypeACosetIrrational.lean)

~~~lean
/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Drinfeld–Sokolov reduction of
`V^ℓ(𝔰𝔩_N)` at every irrational level** `k`, for the level `ℓ` with
`(ℓ + N)(k + N + 1) = k + N`: there is a linear isomorphism from the coset onto the cohomology of
the complex of `Examples.DSSlnAffine` that preserves the vacuum and all the products. -/
theorem exists_cosetEquivDS_of_irrational (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)
    (h : (ℓ + ((n + 2 : ℕ) : ℂ)) * (k.val + ((n + 2 : ℕ) : ℂ) + 1) =
      k.val + ((n + 2 : ℕ) : ℂ)) :
    ∃ e : ((universal (slD n) k.val).tensor (l1Cur n)).invariants ≃ₗ[ℂ]
        (dsDifferential n ℓ hℓ).Coh,
      e (cosetVOA k).vacuum = (dsDifferential n ℓ hℓ).vacuum ∧
      ∀ u m v, e ((cosetVOA k).smul u m v) = (dsDifferential n ℓ hℓ).smul (e u) m (e v) :=
~~~

**Dictionary.** As in the [statements on the coset](TypeACosetStatements.md),
section 6. The two hypotheses there, (H1) and (H2), are replaced by the
irrationality of $k$. The isomorphism of the first theorem is
`cosetEquivW k`, which takes a state $a$ of the coset to the state of $W_N$
with the polynomial `cosetW k a`, the Miura image of $a$. The labels of
modules in the following sections refer to it: for $N\ge3$ another
isomorphism can exchange $T_{\nu,\nu'}$ with $T_{\nu^*,\nu'^*}$ (a remark
that is not proved in Lean).

**Status.** Known (Arakawa–Creutzig–Linshaw, Theorem 8.7, which also covers
rational levels with $k+N\notin\mathbb Q_{\le0}$). The hypothesis is
instantiated at $k=\sqrt2$ by `level_irrational`.

## 3. The dimensions of the modules with two labels

**Mathematics.** Let $\alpha$ be irrational and let $\nu$, $\nu'$ be
dominant weights. The submodule $T_{\nu,\nu'}$ that the vector $1$
generates in the Fock module of momentum $\kappa\nu-\nu'$ has the graded
dimensions $d_m$ with
$$
 \sum_md_mq^m=\frac{\sum_{\tau\in S_N}\operatorname{sgn}(\tau)\,
 q^{(\nu+\rho,\;\nu'+\rho-\tau(\nu'+\rho))}}{\prod_{j\ge1}(1-q^j)^{N-1}},
 \qquad \rho_a=N-1-a .
$$

**Lean.**

Source: [VOA/Examples/TypeACosetTwoLabelDimension.lean](../VOA/Examples/TypeACosetTwoLabelDimension.lean)

~~~lean
/-- **The graded dimensions of the modules of `W_N` with two labels**, for dominant weights at every
irrational parameter: they are the coefficients of the character with two labels. -/
theorem finrank_twoLabelSub {n : ℕ} {α : ℂ} {hα : α + 1 ≠ 0} (hκ : ∀ x : ℚ, α + 1 ≠ x)
    {ν ν' : Fin (n + 2) → ℤ} (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (hν' : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν' b ≤ ν' a) (d : ℕ) :
    (finrank ℂ ((twoLabelSub α hα n ν ν').carrier ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) : ℤ) = twoLabelCount (labelWeight ν) (labelWeight ν') d := by
~~~

**Dictionary.** `twoLabelCount` and `labelWeight` are defined in the
[statements on modules of W_N](WNModulesStatements.md), section 4. That
$\alpha$ is irrational (`hκ`) and that $\nu$, $\nu'$ are dominant are
hypotheses. The level $k$ does not occur in the statement; it is used in
the proof.

**Status.** Known for the modules defined by the reduction
(Arakawa–E. Frenkel, formula (4.19)).

## 4. The joint kernels at every irrational parameter

**Mathematics.** Let $\alpha$ be irrational and $\nu$ a dominant weight.

1. The module $T_\nu\subset F_{\kappa\nu}$ of the polynomials without the
   sum of the bosons that the screening operators with the modes shifted by
   $\nu$ kill is the module $T_{\nu,0}$ that the vector $1$ generates. It
   is irreducible.
2. The module $T^\vee_\nu\subset F_{-\nu}$ of the polynomials without the
   sum of the bosons that the dual screening operators kill is
   $T_{0,\nu}$. It is irreducible.
3. Let $\nu=\mu^*$, and let $V$ be the irreducible representation of
   $\mathfrak{gl}_N$ of highest weight $\mu$, with the spaces $V[\eta]$ of
   vectors of weight $\eta\in\mathbb Z^N$. Both modules have the graded
   dimensions
   $$
    \prod_{s=2}^N\prod_{j\ge s}\frac1{1-q^j}\cdot
    \sum_\eta\dim V[\eta]\,q^{\sum_ii(\eta_i-\mu_i)} ,
   $$
   and the first factor is the character of $W_N$.

**Lean.**

Source: [VOA/Examples/WNJointKernel.lean](../VOA/Examples/WNJointKernel.lean)

~~~lean
/-- **The vector `1` generates the joint kernel of the shifted screening operators**, for a dominant
weight `ν` at every irrational parameter: `T_ν = T_{ν,0}`. -/
theorem twoLabelSub_eq_degenerate : (twoLabelSub α hα n ν 0).carrier = degenerate α ν := by
~~~

Source: [VOA/Examples/WNJointKernel.lean](../VOA/Examples/WNJointKernel.lean)

~~~lean
/-- **The degenerate module `T_ν` of a dominant weight `ν` is irreducible at every irrational
parameter.** -/
theorem degenerateModule_irreducible_of_irrational : (degenerateModule α hα n ν).IsIrreducible := by
~~~

Source: [VOA/Examples/WNJointKernel.lean](../VOA/Examples/WNJointKernel.lean)

~~~lean
/-- **The vector `1` generates the joint kernel of the dual screening operators**, for a dominant
weight `ν` at every irrational parameter: `T^∨_ν = T_{0,ν}`. -/
theorem twoLabelSub_eq_dualDegenerate : (twoLabelSub α hα n 0 ν).carrier = dualDegenerate α ν :=
~~~

Source: [VOA/Examples/WNJointKernel.lean](../VOA/Examples/WNJointKernel.lean)

~~~lean
/-- **The module `T^∨_ν` of the second family is irreducible at every irrational parameter**, for a
dominant weight `ν`. -/
theorem dualDegenerateModule_irreducible_of_irrational :
    (dualDegenerateModule α hα n ν).IsIrreducible :=
~~~

Source: [VOA/Examples/WNDualCharacter.lean](../VOA/Examples/WNDualCharacter.lean)

~~~lean
/-- **The character of a degenerate module of the first family**, at every irrational parameter: the
product of the character of `W_N` and of the character of the irreducible representation of highest
weight `μ`, graded by the height of the weights above `μ`. -/
theorem finrank_degenerate_eq_character_of_irrational (d : ℕ) :
    (finrank ℂ (degenerate α (dualWeight μ) ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) : ℤ) = ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
        genCount n (d - (Action.height η - Action.height μ)) := by
~~~

Source: [VOA/Examples/WNDualCharacter.lean](../VOA/Examples/WNDualCharacter.lean)

~~~lean
/-- **The character of a degenerate module of the second family**, at every irrational parameter:
the product of the character of `W_N` and of the character of the irreducible representation of
highest weight `μ`, graded by the height of the weights above `μ`. -/
theorem finrank_dualDegenerate_eq_character (d : ℕ) :
    (finrank ℂ (dualDegenerate α (dualWeight μ) ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) : ℤ) = ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
        genCount n (d - (Action.height η - Action.height μ)) := by
~~~

**Dictionary.**

* `degenerate α ν` and `dualDegenerate α ν` are $T_\nu$ and $T^\vee_\nu$
  of the [statements on modules of W_N](WNModulesStatements.md), sections 2
  and 5. In the first four theorems the hypotheses
  `hκ : ∀ x : ℚ, α + 1 ≠ x` and that $\nu$ is dominant come from the
  `variable` lines.
* In the last two theorems `A` is an irreducible action of the matrix
  units on a finite-dimensional space `F`, the representation $V$, with a
  highest weight vector `v` $\ne0$ of weight $\mu$ (`hA`, `hv`, `h0`, and
  `hκ` as above, from the `variable` line). `A.space ⊤ η` is $V[\eta]$,
  `Action.height η` is
  $\sum_ii\eta_i$, and `genCount n d` is the coefficient of $q^d$ in the
  first factor, as in the
  [statements on modules of W_N](WNModulesStatements.md), section 4.

**Status.** Known (Arakawa–Creutzig–Linshaw, Proposition 7.2;
Arakawa–E. Frenkel, (3.16) and Theorem 4.3), as cases with one label zero.
The witness `joint_kernel_sqrt_two` is the irreducibility of $T_\nu$ at
$\alpha=\sqrt2$, for all $N$ and all dominant weights.

## 5. The coset construction and the decomposition

**Mathematics.** Let $F_\lambda$ be the irreducible representation of
$\mathfrak{sl}_N$ of highest weight $\lambda$, and let $w\in\mathbb Z^N$.

1. Let $k+N+1\ne0$ and $d(k+N)\notin\{0,N\}$ for every integer
   $d\ge1$. The products
   $(x\otimes y)_{(m)}(u\otimes v)=\sum_jx_{(-j-1)}u\otimes y_{(m+j)}v$
   make $V^k(F_\lambda)\otimes M_w$ into a module of the coset $C^k$. For
   every weight $\mu$ the space of the highest weight vectors of weight
   $\mu$ of the diagonal currents is a submodule, the *multiplicity space*
   of $\mu$.
2. Let $k$ be irrational, and let $\mu$ be a dominant weight with
   $\sum_i\mu_i=\sum_i\lambda_i+\sum_iw_i$. The multiplicity space of
   $\mu$ is an irreducible module of $C^k$, isomorphic to the module
   $T_{\mu^*,\lambda^*}$ of $W_N$.
3. Let $k$ be irrational. As a module of the affine Lie algebra at the
   level $k+1$ and of $C^k$,
   $$
    V^k(F_\lambda)\otimes M_w\cong\bigoplus_\mu
    V^{k+1}(F_\mu)\otimes T_{\mu^*,\lambda^*},
   $$
   the sum over the dominant weights $\mu$ with
   $\sum_i\mu_i=\sum_i\lambda_i+\sum_iw_i$.
4. For $\lambda=0$ this holds with $V^k(\mathfrak{sl}_N)$ in place of the
   Weyl module, and the modules are the $T_{\mu^*}$ of section 4.

**Lean.**

Source: [VOA/Examples/TypeACosetWeylModule.lean](../VOA/Examples/TypeACosetWeylModule.lean)

~~~lean
/-- **The action of `V^k ⊗ L₁` on `V^k(F) ⊗ M_w`**, `a₍ₘ₎u`: the tensor product of the action of
`V^k` on the Weyl module of an irreducible representation `F` and that of `L₁` on `M_w`
(`cosetWeylAct_tmul`). -/
def cosetWeylAct (a : Vacuum (slD n) k.val ⊗[ℂ] L1Space n) (m : ℤ) :
    End ℂ (WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n) :=
  weylCosetAct (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
    (exists_repCasimir σ hE).choose_spec a m
~~~

Source: [VOA/Examples/TypeACosetWeylModule.lean](../VOA/Examples/TypeACosetWeylModule.lean)

~~~lean
/-- **The action on pure tensors**: `(x ⊗ y)₍ₘ₎(u ⊗ y') = ∑_j x₍₋ⱼ₋₁₎u ⊗ y₍ₘ₊ⱼ₎y'`. -/
theorem cosetWeylAct_tmul (x : Vacuum (slD n) k.val) (y : L1Space n) (m : ℤ)
    (u : WeylModule (slD n).invariant k.val σ) (y' : L1Space n) :
    cosetWeylAct k w hE (x ⊗ₜ[ℂ] y) m (u ⊗ₜ[ℂ] y') =
      ∑ᶠ j : ℤ, mode ((weylMod n k.val (traceLevel_shift k) σ).YM x) (-j - 1) u ⊗ₜ[ℂ]
        mode ((flowModule (l1_cartanModel n) (l1_integral n) w).YM y) (m + j) y' :=
~~~

Source: [VOA/Examples/TypeACosetWeylModule.lean](../VOA/Examples/TypeACosetWeylModule.lean)

~~~lean
/-- **`V^k(F) ⊗ M_w` as a module of the coset** of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, at every level `k` of the
coset construction (`TraceLevel`): a state `a` acts by the products `a₍ₘ₎u` (`cosetWeylAct`). -/
def cosetWeylModule :
    WeakModule (cosetVOA k) (WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n) :=
~~~

Source: [VOA/Examples/TypeACosetWeylModule.lean](../VOA/Examples/TypeACosetWeylModule.lean)

~~~lean
theorem cosetWeylModule_mode (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ) :
    mode ((cosetWeylModule k w hE).YM a) m = cosetWeylAct k w hE a.1 m :=
~~~

Source: [VOA/Examples/TypeACosetTwoLabels.lean](../VOA/Examples/TypeACosetTwoLabels.lean)

~~~lean
/-- **The multiplicity space** of the weight `μ` in `V^k(F) ⊗ M_w`: the highest weight vectors of
weight `μ` of the diagonal currents, `V^k(F)` the Weyl module of a representation `F` of `𝔰𝔩_N` and
`M_w` the spectral flow of `L₁(𝔰𝔩_N)` by the weight `w`.  A type of its own, so that the instances
stay shallow. -/
def CosetWeylMult : Type _ := weylMultiplicity (l1_cartanModel n) (l1_integral n) w k.val σ μ
~~~

Source: [VOA/Examples/TypeACosetTwoLabels.lean](../VOA/Examples/TypeACosetTwoLabels.lean)

~~~lean
/-- **The multiplicity space as a module of the coset**, at every level of the coset construction
(`TraceLevel`): a submodule of `V^k(F) ⊗ M_w`, on which the coset acts by the products `a₍ₘ₎u`
(`cosetWeylModule`), since the coset commutes with the diagonal currents. -/
def cosetWeylMultModule : WeakModule (cosetVOA k) (CosetWeylMult k w σ μ) :=
  (cosetWeylSub k w hE μ).toWeakModule
~~~

Source: [VOA/Examples/TypeACosetTwoLabels.lean](../VOA/Examples/TypeACosetTwoLabels.lean)

~~~lean
/-- The states of the coset act on the multiplicity space as on `V^k(F) ⊗ M_w`. -/
theorem cosetWeylMultModule_mode (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants)
    (m : ℤ) (u : CosetWeylMult k w σ μ) :
    (mode ((cosetWeylMultModule k w μ hE).YM a) m u).1 = cosetWeylAct k w hE a.1 m u.1 :=
~~~

Source: [VOA/Examples/TypeACosetTwoLabels.lean](../VOA/Examples/TypeACosetTwoLabels.lean)

~~~lean
/-- **The module `T_{ν,ν'}` of `W_N` as a module of the coset.** -/
def cosetTwoLabel (ν ν' : Fin (n + 2) → ℤ) : WeakModule (cosetVOA k)
    (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n ν ν').carrier :=
  (twoLabelModule (cosetAlpha k) (cosetAlpha_ne k) n ν ν').comap
    (cosetEquivW_isVOAHom k (level_parameter hk) (lowInjective_of_nonrational k hk))
~~~

Source: [VOA/Examples/TypeACosetTwoLabels.lean](../VOA/Examples/TypeACosetTwoLabels.lean)

~~~lean
/-- **The coset construction of the modules of `W_N` with two labels.**  Let `F` be a
finite-dimensional irreducible representation of `𝔰𝔩_N` with highest weight `λ`, `w` a weight, and
`μ` a dominant weight with `∑_i μ_i = ∑_i λ_i + ∑_i w_i`, and let the level `k` be irrational.  Then
the space of the highest weight vectors of weight `μ` of the diagonal currents of `V^k(F) ⊗ M_w` is
an irreducible module of the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, isomorphic to the module `T_{ν,ν'}` of
`W_N`, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`, at the parameter `α = −1/(k + N + 1)`; the coset acts on
`T_{ν,ν'}` through its isomorphism with `W_N`. -/
theorem nonempty_cosetWeylEquiv (hk : ∀ q : ℚ, k.val ≠ q) {φ : F}
    (hφ : IsHighestVector σ lam φ) (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    Nonempty ((cosetWeylMultModule k w μ hE).Equiv
      (cosetTwoLabel hk (dualWeight μ) (dualWeight lam))) :=
~~~

Source: [VOA/Examples/TypeACosetTwoLabels.lean](../VOA/Examples/TypeACosetTwoLabels.lean)

~~~lean
/-- The multiplicity spaces of the dominant weights are irreducible modules of the coset. -/
theorem cosetWeylMultModule_irreducible (hk : ∀ q : ℚ, k.val ≠ q) {φ : F}
    (hφ : IsHighestVector σ lam φ) (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    (cosetWeylMultModule k w μ hE).IsIrreducible :=
~~~

Source: [VOA/Examples/TypeACosetTwoLabels.lean](../VOA/Examples/TypeACosetTwoLabels.lean)

~~~lean
/-- **A decomposition of `V^k(F) ⊗ M_w`** into Weyl modules of level `k + 1`, tensored with the
modules `T_{ν,ν'}` of `W_N`, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`: a linear isomorphism that intertwines
the currents, which act on the Weyl modules and by the diagonal currents, and the coset, which acts
on `T_{ν,ν'}` through its isomorphism with `W_N` and on `V^k(F) ⊗ M_w` by the products
(`cosetWeylModule`). -/
structure IsCosetWeylDecomposition (Θ : (⨁ μ : DominantWeight (lam + w),
    WeylModule (slD n).invariant (k.val + 1) (σ' μ) ⊗[ℂ]
      (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n (dualWeight μ.1) (dualWeight lam)).carrier)
        ≃ₗ[ℂ] WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n) : Prop where
  /-- The isomorphism intertwines the currents of level `k + 1`. -/
  op : ∀ μ (m : ℤ) (x : sl (Fin (n + 2)) ℂ) v t,
    Θ (weylSummand σ' μ ((weylSmooth (slD n).invariant (σ' μ)).op m x v) t) =
      (flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val σ).op m x (Θ (weylSummand σ' μ v t))
  /-- The isomorphism intertwines the coset. -/
  act : ∀ μ (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ) v t,
    Θ (weylSummand σ' μ v (mode ((cosetTwoLabel hk (dualWeight μ.1) (dualWeight lam)).YM a) m t)) =
      mode ((cosetWeylModule k w hE).YM a) m (Θ (weylSummand σ' μ v t))
~~~

Source: [VOA/Examples/TypeACosetTwoLabels.lean](../VOA/Examples/TypeACosetTwoLabels.lean)

~~~lean
/-- **The decomposition of `V^k(F_λ) ⊗ M_w`.**  Let `F_λ` be a finite-dimensional irreducible
representation of `𝔰𝔩_N` with highest weight `λ`, and `M_w` the module of `L₁(𝔰𝔩_N)` given by the
spectral flow with an integral weight `w`; for `w = 0` it is `L₁(𝔰𝔩_N)`.  For every dominant weight
`μ` with `∑_i μ_i = ∑_i λ_i + ∑_i w_i` let `F_μ` be a finite-dimensional irreducible representation
with highest weight `μ`.  At every irrational level `k`

  `V^k(F_λ) ⊗ M_w ≅ ⨁_μ V^{k+1}(F_μ) ⊗ T_{ν(μ),ν(λ)}`,   `ν(μ) = −μ ∘ rev`,

as a module of the affine Lie algebra at the level `k + 1` and of the coset `W_N`. -/
theorem exists_cosetWeylDecomposition {φ : F} (hφ : IsHighestVector σ lam φ)
    (hirr : ∀ μ, (repAction (σ' μ)).Irreducible) {e : ∀ μ, F' μ}
    (he : ∀ μ, IsHighestVector (σ' μ) μ.1 (e μ)) :
    ∃ Θ, IsCosetWeylDecomposition k w hE lam hk σ' Θ := by
~~~

Source: [VOA/Examples/TypeACosetWNModules.lean](../VOA/Examples/TypeACosetWNModules.lean)

~~~lean
/-- **The coset construction of the degenerate modules of `W_N`.**  Let `μ` be a dominant weight and
`w` a weight with the same sum of entries, and let the level `k` be irrational.  Then the space of
the highest weight vectors of weight `μ` of the diagonal currents of `V^k(𝔰𝔩_N) ⊗ M_w` is an
irreducible module of the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, isomorphic to the degenerate module `T_ν`
of `W_N`, `ν = −μ ∘ rev`, at the parameter `α = −1/(k + N + 1)`; the coset acts on `T_ν` through its
isomorphism with `W_N`. -/
theorem nonempty_cosetMultEquiv (hk : ∀ q : ℚ, k.val ≠ q) (hμ : ∑ i, μ i = ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    Nonempty ((cosetMultModule k w μ).Equiv (cosetDegenerate hk (dualWeight μ))) :=
~~~

Source: [VOA/Examples/TypeACosetWNModules.lean](../VOA/Examples/TypeACosetWNModules.lean)

~~~lean
/-- The multiplicity spaces of the dominant weights are irreducible modules of the coset. -/
theorem cosetMultModule_irreducible (hk : ∀ q : ℚ, k.val ≠ q) (hμ : ∑ i, μ i = ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) : (cosetMultModule k w μ).IsIrreducible :=
~~~

Source: [VOA/Examples/TypeACosetWNModules.lean](../VOA/Examples/TypeACosetWNModules.lean)

~~~lean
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
~~~

Source: [VOA/Examples/TypeACosetWNModules.lean](../VOA/Examples/TypeACosetWNModules.lean)

~~~lean
/-- **The decomposition of `V^k(𝔰𝔩_N) ⊗ M_w`.**  Let `M_w` be the module of `L₁(𝔰𝔩_N)` given by the
spectral flow with an integral weight `w`; for `w = 0` it is `L₁(𝔰𝔩_N)`.  For every dominant weight
`μ` with the same sum of entries as `w` let `F_μ` be a finite-dimensional irreducible representation
of `𝔰𝔩_N` with highest weight `μ`.  At every irrational level `k`

  `V^k(𝔰𝔩_N) ⊗ M_w ≅ ⨁_μ V^{k+1}(F_μ) ⊗ T_ν(μ)`,   `ν(μ) = −μ ∘ rev`,

as a module of the affine Lie algebra at the level `k + 1` and of the coset `W_N`. -/
theorem exists_cosetDecomposition (hirr : ∀ μ, (repAction (σ μ)).Irreducible) {e : ∀ μ, F μ}
    (he : ∀ μ, IsHighestVector (σ μ) μ.1 (e μ)) : ∃ Θ, IsCosetDecomposition k hk σ Θ := by
~~~

**Dictionary.**

* `weylMod n k.val _ σ` is $V^k(F)$ as a module of $V^k(\mathfrak{sl}_N)$.
  The sum over $j$ is a finite sum in a purely algebraic sense (`∑ᶠ`): for
  given vectors only finitely many terms are not zero.
* `CosetWeylMult k w σ μ` is the multiplicity space, and
  `weylMultiplicity … μ` the subspace `highest … μ` of the highest weight
  vectors of weight $\mu$ of the diagonal currents `flowWeylDiag … σ` of
  $V^k(F)\otimes M_w$.
* `cosetTwoLabel hk ν ν'` is $T_{\nu,\nu'}$ as a module of the coset,
  through the isomorphism `cosetEquivW k` of section 1. The modules are
  $T_{\mu^*,\lambda^*}=T^\kappa_{\lambda,\mu}$ in the notation of Arakawa
  and E. Frenkel.
* `DominantWeight (lam + w)` is the type of the dominant weights $\mu$ with
  $\sum_i\mu_i=\sum_i\lambda_i+\sum_iw_i$. A weight of $\mathfrak{sl}_N$ is
  given by integers up to a common shift, and every class with the correct
  sum modulo $N$ has one representative with this sum. The representations
  `σ' μ`, one for every such weight, are data of the statement; they exist
  (`DSSln.exists_irreducible_family`).
* `weylSummand σ' μ v t` is the vector $v\otimes t$ of the summand of
  $\mu$.
* In part 4 `cosetDiag k w`, `cosetModule k w` and `CosetMult k w μ` are
  the diagonal currents, the module of the coset and the multiplicity space
  for $V^k(\mathfrak{sl}_N)\otimes M_w$, with the same formula for the
  products (`DSSln.cosetAct_tmul`), and `cosetDegenerate hk ν` is $T_\nu$
  as a module of the coset.

**Status.** Known: Arakawa, Creutzig and Linshaw, Theorem 11.1, for simply
laced Lie algebras, with $M_w$ replaced by the irreducible modules of
$L_1(\mathfrak g)$, and with the irreducible modules of the $W$-algebra
given by their highest weights. The modules $M_w$ are irreducible
(`WeakModule.IsIrreducible.flow`, `WeakModule.adjoint_irreducible`); that
every irreducible module of $L_1(\mathfrak{sl}_N)$ is one of them is not
proved here. The witnesses `coset_sqrt_two` and `decomposition_sqrt_two`
instantiate parts 2 and 3 at $k=\sqrt2$, for all $N$ and all weights, and
`coset_sl_three` is the case $N=3$, $\lambda=w=\omega_1$, $\mu=\omega_2$,
without any hypothesis.

## 6. The reductions of Weyl modules at every irrational level

**Mathematics.** Let $\ell$ be irrational and $\alpha=\ell+N-1$. Let
$F_\lambda$ be irreducible of highest weight $\lambda$, and $\nu$ a dominant
weight. The reduction of $V^\ell(F_\lambda)$ with the label $\nu$, a module
of $W_N$ by the [statements on reductions](WeylModuleReductionStatements.md),
section 4, is irreducible and isomorphic to $T_{\nu,\lambda^*}$, with the
class of the highest weight vector going to $1$. For $\nu=0$ it is the
module $T^\vee_{\lambda^*}$ of the dual screening operators. For $\lambda=0$
it is $T_\nu$. There is a linear form $\varepsilon$ on $F_\lambda$ with the
value $1$ on the highest weight vector $\varphi$ such that, for every
dominant $\nu$, the Miura map along $\varepsilon$ is a linear isomorphism of
the space of the closed vectors of ghost number zero in the span of the
hatted monomials onto $T_{\nu,\lambda^*}$.

**Lean.**

Source: [VOA/Examples/DSSlnTwoLabels.lean](../VOA/Examples/DSSlnTwoLabels.lean)

~~~lean
/-- **The Drinfeld–Sokolov reductions of the Weyl modules with two labels.**  Let `F` be an
irreducible finite-dimensional representation of `𝔰𝔩_N` with the highest weight `μ`, let `ν` be a
dominant weight, and let the level `ℓ` be irrational.  Then the reduction of the Weyl module
`V^ℓ(F)` with the label `ν` is an irreducible module of `W_N`, isomorphic to the free-field module
`T_{ν,ν'}` with two labels, `ν' = −μ ∘ rev`, with the class of the highest weight vector of `F` as
the vector `1`. -/
theorem weylReductionModule_twoLabel (hirr : ∀ q : ℚ, ℓ ≠ q) {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    (weylReductionModule n ℓ hℓ hE hν).IsIrreducible ∧
      ∃ e : (weylReductionModule n ℓ hℓ hE hν).Equiv
          (twoLabelModule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n ν (dualWeight μ)),
        (e.toLinearEquiv (weylVector n ℓ hℓ hE hφ ν)).1 = 1 :=
~~~

Source: [VOA/Examples/DSSlnTwoLabels.lean](../VOA/Examples/DSSlnTwoLabels.lean)

~~~lean
/-- **The principal Drinfeld–Sokolov reductions of the Weyl modules.**  Let `F` be an irreducible
finite-dimensional representation of `𝔰𝔩_N` with the highest weight `μ`, and let the level `ℓ` be
irrational.  Then the principal reduction of the Weyl module `V^ℓ(F)` is an irreducible module of
`W_N`, isomorphic to the degenerate module `T^∨_{ν'}` of the second family, `ν' = −μ ∘ rev`, at the
parameter `α = ℓ + N − 1`, with the class of the highest weight vector of `F` as the vector
`1`. -/
theorem weylReductionModule_dual (hirr : ∀ q : ℚ, ℓ ≠ q) :
    (weylReductionModule n ℓ hℓ hE (ν := 0) fun _ _ _ => le_rfl).IsIrreducible ∧
      ∃ e : (weylReductionModule n ℓ hℓ hE (ν := 0) fun _ _ _ => le_rfl).Equiv (dualDegenerateSub
          (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n (dualWeight μ)).toWeakModule,
        (e.toLinearEquiv (weylVector n ℓ hℓ hE hφ 0)).1 = 1 := by
~~~

Source: [VOA/Examples/DSSlnTwoLabels.lean](../VOA/Examples/DSSlnTwoLabels.lean)

~~~lean
/-- **The Miura image of the reductions of a Weyl module**, at every irrational level.  Let `F` be
an irreducible representation of `𝔰𝔩_N` with the highest weight `μ` and the highest weight vector
`φ`, `ν' = −μ ∘ rev`.  There is a linear form `ε` on `F` with `ε(φ) = 1` such that for every
dominant weight `ν` the Miura map of the form `ε` is an isomorphism of the space of the closed
vectors of ghost number zero in the hatted span, for the character shifted by `ν`, with the module
`T_{ν,ν'}` of `W_N`. -/
theorem exists_miura_weylReduction (hirr : ∀ q : ℚ, ℓ ≠ q) :
    ∃ ε : F →ₗ[ℂ] ℂ, ε φ = 1 ∧ ∀ ν : Fin (n + 2) → ℤ,
      (∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) →
        (∀ y ∈ (weylCx n ℓ hℓ hE).hatClosedX (charModes ν),
          (weylCx n ℓ hℓ hE).miuraX (dsData_free n ℓ hℓ) ε y = 0 → y = 0) ∧
        ((weylCx n ℓ hℓ hE).hatClosedX (charModes ν)).map
          ((weylCx n ℓ hℓ hE).miuraX (dsData_free n ℓ hℓ) ε) =
            (twoLabelSub (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n ν
              (dualWeight μ)).carrier :=
~~~

Source: [VOA/Examples/DSSlnDegenerate.lean](../VOA/Examples/DSSlnDegenerate.lean)

~~~lean
/-- **The Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` with the character shifted by a weight** `ν`:
the cohomology in ghost number zero of the complex of `V^ℓ(𝔰𝔩_N)` with the differential
`Q₀ + ∑_r c^{r,r+1}₍f_r₎`, `f_r = ν_{N−2−r} − ν_{N−1−r}`, for a dominant weight `ν`. -/
def ShiftedReduction : Type := (dsData n ℓ hℓ).self.CohX (charModes ν)
~~~

Source: [VOA/Examples/DSSlnDegenerate.lean](../VOA/Examples/DSSlnDegenerate.lean)

~~~lean
/-- **The reduction with the shifted character as a module of `W_N`** at `α = ℓ + N − 1`, at every
level `ℓ ≠ −N`: the states of `W_N`, as classes of closed states of the complex, act by their modes,
twisted by the spectral flow of the weight (`shiftedReductionModule_mode`). -/
def shiftedReductionModule :
    WeakModule (wN (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n) (ShiftedReduction n ℓ hℓ ν) :=
~~~

Source: [VOA/Examples/DSSlnDegenerate.lean](../VOA/Examples/DSSlnDegenerate.lean)

~~~lean
theorem shiftedReductionModule_mode (a : (dsData n ℓ hℓ).CohZero 1 fun _ => 0) (m : ℤ)
    (v : ShiftedReduction n ℓ hℓ ν) :
    mode ((shiftedReductionModule n ℓ hℓ hν).YM (reductionToW n ℓ hℓ a)) m v =
      (dsData n ℓ hℓ).self.twAct
        (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) ν) (dsData_free n ℓ hℓ)
        (charModes_eq hν) m a v :=
~~~

Source: [VOA/Examples/DSSlnDegenerate.lean](../VOA/Examples/DSSlnDegenerate.lean)

~~~lean
/-- **The degenerate modules of `W_N` by the Drinfeld–Sokolov reduction.**  Let `ν` be a dominant
integral weight and let the level `ℓ` be irrational.  Then the reduction of `V^ℓ(𝔰𝔩_N)` with the
character shifted by `ν` is an irreducible module of `W_N`, isomorphic to the degenerate module
`T_ν` at the parameter `α = ℓ + N − 1`, with the class of the vacuum as the highest weight vector
`1`. -/
theorem shiftedReductionModule_irreducible_and_equiv (hirr : ∀ q : ℚ, ℓ ≠ q) :
    (shiftedReductionModule n ℓ hℓ hν).IsIrreducible ∧
      ∃ e : (shiftedReductionModule n ℓ hℓ hν).Equiv
          (degenerateModule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n ν),
        ((e.toLinearEquiv (shiftedVacuum n ℓ hℓ ν) :
          degenerate (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν) : FockN (n + 2)) = 1 := by
~~~

**Dictionary.**

* The highest weight of the representation, $\lambda$ in the mathematical
  statement, is called `μ` in these files.
* `weylReductionModule` and `weylVector` are defined in the
  [statements on reductions](WeylModuleReductionStatements.md), section 4.
* `hatClosedX (charModes ν)` is the space of the closed vectors of ghost
  number zero in the span of the hatted monomials on $F$, and `miuraX … ε`
  the Miura map of the algebra on the component that the linear form
  $\varepsilon$ gives. In the proof $\varepsilon$ is the coordinate of
  $\varphi$ in a basis of weight vectors.
* `ShiftedReduction n ℓ hℓ ν` is the case $\lambda=0$, for the complex of
  $V^\ell(\mathfrak{sl}_N)$ itself, and `shiftedVacuum` the class of the
  vacuum.

**Status.** Known: Arakawa and E. Frenkel, Theorem 2.3 and section 4.1,
where the module is identified by its highest weight (Theorem 4.3), as
conjectured by Creutzig and Gaiotto. The witness `reduction_sqrt_two`
instantiates the first theorem at $\ell=\sqrt2$.

## 7. Comparison, and duality

**Mathematics.** Let $F_\lambda$, $F_\mu$ be irreducible of highest weights
$\lambda$, $\mu$.

1. Let $k$ be irrational, $(\ell+N)(k+N+1)=k+N$, and
   $\sum_i\mu_i=\sum_i\lambda_i+\sum_iw_i$. The multiplicity space of $\mu$
   in $V^k(F_\lambda)\otimes M_w$ and the reduction of $V^\ell(F_\lambda)$
   with the label $\mu^*$ are isomorphic: there is a linear isomorphism that
   takes the action of a state of $C^k$ to that of the state of $W_N$ with
   the same polynomial in the bosons.
2. Let $(\ell+N)(\ell'+N)=1$. The principal reductions of
   $V^\ell(\mathfrak{sl}_N)$ and $V^{\ell'}(\mathfrak{sl}_N)$ are
   isomorphic, with the vacuum and all products.
3. Let in addition $\ell$ be irrational. The reduction of
   $V^{\ell'}(F_\mu)$ with the label $\lambda^*$ is isomorphic to the
   reduction of $V^\ell(F_\lambda)$ with the label $\mu^*$: there is a
   linear isomorphism that takes the action of a state of $W_N$ at the level
   $\ell'$ to that of its image at the level $\ell$ under the duality, the
   scaling $J\mapsto-J/(\ell+N)$ of the bosons. The classes of the highest
   weight vectors correspond.

**Lean.**

Source: [VOA/Examples/TypeACosetTwoLabelReduction.lean](../VOA/Examples/TypeACosetTwoLabelReduction.lean)

~~~lean
/-- **The states of the coset as states of `W_N` at the level of the reduction**: for every state
`a` of the coset there is exactly one state of `W_N` at `α = ℓ + N − 1` with the same polynomial in
the bosons. -/
theorem existsUnique_reduction_state (hk : ∀ q : ℚ, k.val ≠ q)
    (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) :
    ∃! u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n, wPoly _ _ n u = cosetW k a :=
~~~

Source: [VOA/Examples/TypeACosetTwoLabelReduction.lean](../VOA/Examples/TypeACosetTwoLabelReduction.lean)

~~~lean
/-- **The coset construction and the Drinfeld–Sokolov construction with two labels agree.**  Let `F`
be an irreducible finite-dimensional representation of `𝔰𝔩_N` with highest weight `λ`, let `μ` be a
dominant weight and `w` a weight with `∑_i μ_i = ∑_i λ_i + ∑_i w_i`, let the level `k` be
irrational, and let `(ℓ + N)(k + N + 1) = k + N`.  Then the multiplicity space of `μ` in
`V^k(F) ⊗ M_w` is isomorphic to the reduction of the Weyl module `V^ℓ(F)` with the character shifted
by `ν = −μ ∘ rev`: the action of a state of the coset corresponds to the action of the state of
`W_N` with the same polynomial in the bosons. -/
theorem exists_multiplicity_equiv_weylReduction (hk : ∀ q : ℚ, k.val ≠ q)
    (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    ∃ e : CosetWeylMult k w σ μ ≃ₗ[ℂ] WeylReduction n ℓ hℓ hE (dualWeight μ),
      ∀ (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants)
        (u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n), wPoly _ _ n u = cosetW k a →
        ∀ m x, e (mode ((cosetWeylMultModule k w μ hE).YM a) m x) =
          mode ((weylReductionModule n ℓ hℓ hE (dualWeight_dominant hdom)).YM u) m (e x) :=
~~~

Source: [VOA/Examples/DSSlnDuality.lean](../VOA/Examples/DSSlnDuality.lean)

~~~lean
/-- **Feigin–Frenkel duality**: the Drinfeld–Sokolov reductions of `V^ℓ(𝔰𝔩_N)` and `V^{ℓ'}(𝔰𝔩_N)`,
`N = n + 2`, are isomorphic if `(ℓ + N)(ℓ' + N) = 1`: there is a linear isomorphism of the
cohomologies that preserves the vacuum and all the products. -/
theorem exists_dsDualEquiv (ℓ ℓ' : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) (hℓ' : ℓ' + (slD n).h ≠ 0)
    (h : (ℓ + ((n + 2 : ℕ) : ℂ)) * (ℓ' + ((n + 2 : ℕ) : ℂ)) = 1) :
    ∃ e : (dsDifferential n ℓ' hℓ').Coh ≃ₗ[ℂ] (dsDifferential n ℓ hℓ).Coh,
      e (dsDifferential n ℓ' hℓ').vacuum = (dsDifferential n ℓ hℓ).vacuum ∧
      ∀ u m v, e ((dsDifferential n ℓ' hℓ').smul u m v) =
        (dsDifferential n ℓ hℓ).smul (e u) m (e v) :=
~~~

Source: [VOA/Examples/DSSlnWeylDuality.lean](../VOA/Examples/DSSlnWeylDuality.lean)

~~~lean
/-- **The duality on the states**: for every state `u'` of `W_N` at the level `ℓ'` there is exactly
one state of `W_N` at the level `ℓ` whose polynomial is that of `u'`, with the bosons scaled by
`−1/(ℓ + N)`. -/
theorem existsUnique_dual_state (u' : WState (ℓ' + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ' hℓ') n) :
    ∃! u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n,
      wPoly _ _ n u = scaleN (n + 2) (-(ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹) (wPoly _ _ n u') := by
~~~

Source: [VOA/Examples/DSSlnWeylDuality.lean](../VOA/Examples/DSSlnWeylDuality.lean)

~~~lean
/-- **Feigin–Frenkel duality exchanges the two labels of the reductions.**  Let `F` and `G` be
irreducible finite-dimensional representations of `𝔰𝔩_N` with the highest weights `λ` and `μ`, let
`(ℓ + N)(ℓ' + N) = 1`, and let `ℓ` be irrational.  The reduction of the Weyl module `V^{ℓ'}(G)` with
the character shifted by `−λ ∘ rev` is isomorphic to the reduction of the Weyl module `V^ℓ(F)` with
the character shifted by `−μ ∘ rev`: the classes of the highest weight vectors correspond, and the
action of a state `u'` of `W_N` at the level `ℓ'` corresponds to the action of its image `u` under
the duality, the scaling of the bosons by `−1/(ℓ + N)` (`existsUnique_dual_state`). -/
theorem exists_weylReduction_duality (hirr : ∀ q : ℚ, ℓ ≠ q) :
    ∃ e : WeylReduction n ℓ' hℓ' hG (dualWeight lam) ≃ₗ[ℂ] WeylReduction n ℓ hℓ hF (dualWeight μ),
      e (weylVector n ℓ' hℓ' hG hγ (dualWeight lam)) = weylVector n ℓ hℓ hF hφ (dualWeight μ) ∧
      ∀ (u' : WState (ℓ' + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ' hℓ') n)
        (u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n),
        wPoly _ _ n u =
            scaleN (n + 2) (-(ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹) (wPoly _ _ n u') →
        ∀ m y, e (mode ((weylReductionModule n ℓ' hℓ' hG
            (dualWeight_dominant hφ.dominant)).YM u') m y) =
          mode ((weylReductionModule n ℓ hℓ hF (dualWeight_dominant hγ.dominant)).YM u) m (e y) :=
~~~

**Dictionary.**

* `wPoly _ _ n u` is the polynomial of a state `u` of $W_N$, and
  `cosetW k a` that of a state $a$ of the coset. In part 1 the parameters
  $\ell+N-1$ and $-1/(k+N+1)$ are equal, but the two types of states are
  written with different expressions; the condition that the polynomials are
  equal identifies the states, and every state $a$ has exactly one partner
  (`existsUnique_reduction_state`).
* In part 2 `(dsDifferential n ℓ hℓ).Coh` is the reduction, with the
  products `smul`, as in the
  [Drinfeld–Sokolov statements](DrinfeldSokolovStatements.md).
* In part 3 `G`, with the highest weight vector `γ` of weight `μ`, is
  $F_\mu$, `scaleN (n + 2) c` is the scaling of the bosons by $c$, and
  every state $u'$ has exactly one partner (`existsUnique_dual_state`). The
  label $\mu^*$ is the shift by the weight $\mu$ in the conventions of
  Arakawa and E. Frenkel: the ghost of the simple root $\alpha_r$ enters
  with the mode $\mu_r-\mu_{r+1}$.

**Status.** Part 2 is the theorem of Feigin and E. Frenkel for
$\mathfrak{sl}_N$. Part 3 is Theorem 2.2 of Arakawa and E. Frenkel for
$\mathfrak{sl}_N$; they show that it fails at some rational levels (section
4.4). The witnesses `comparison_sqrt_two` and `duality_sqrt_two` instantiate
parts 1 and 3 at $k=\sqrt2$ and at $\ell=\sqrt2$, for all $N$ and all
weights.
