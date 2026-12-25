# Headline statements: modules of W_N on free fields

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This file documents the headline results on the Fock modules and the
degenerate modules of the Miura algebra $W_N$ in the format of the
[coset statements](CosetStatements.md): the mathematical statement, the
Lean declarations copied verbatim, and a dictionary between the two. It
accompanies the [literature note](WNModules.md).

Each entry has four parts.

* **Mathematics.** The statement in ordinary notation.
* **Lean.** The declarations, quoted verbatim from the named file up to
  the start of the proof. Each quotation is checked against its source.
* **Dictionary.** What each Lean term means and where the Lean statement
  is stronger, weaker or differently phrased.
* **Status.** The comparison with the literature, what is not claimed,
  and where the hypotheses are instantiated. Witness names refer to
  [the non-vacuity probe](../scripts/audit/WNModulesNonVacuity.lean).

Section numbers follow the literature note. Every theorem and definition
quoted here is in the axiom audit and depends on `propext`,
`Classical.choice` and `Quot.sound` only. The definitions `Miura.fund` and
`Miura.labelWeight` depend on no axiom and are not listed there.

## Conventions

* The conventions of the [Drinfeld–Sokolov statements](DrinfeldSokolovStatements.md)
  and of the [statements on the coset](TypeACosetStatements.md) apply. In
  particular $N=n+2$, `FockN N` is the space of polynomials in the
  variables `X (m, a)`, which stand for the creation modes
  $J^{[a+1]}_{(-m-1)}$ of $N$ free bosons, `gradingWN N d` is the piece of
  degree $d\in\mathbb N$, and `gradingZN N d` the one of degree
  $d\in\mathbb Z$, zero for $d<0$.
* $\alpha\in\mathbb C$ with $\alpha\ne-1$ (`hα : α + 1 ≠ 0`), and
  $\kappa=\alpha+1$ is the level of the bosons. *Irrational* means: not a
  rational number, so a number that is not real is irrational; in Lean
  `∀ x : ℚ, α + 1 ≠ x`. `vop q β j` with
  $\beta=\kappa^{-1}$ is the mode $V_{q,(j)}$ of the vertex operator of
  charge $q$ of the bosons at this level.
* `subalgebra α hα (n + 2)`, with the generators `genS α hα (n + 2) r` of
  weight $r$, is $W_N\times$Heisenberg, and `wAlgebra α hα (n + 2) _`,
  abbreviated `wN α hα n`, is the vertex operator algebra $W_N$. The type
  of its states is `WState α hα n`, and `wPoly α hα n u` is the polynomial
  of a state `u`; two coercions also give it. `wSubmodule α hα (n + 2)` is
  the space of the polynomials of the states.
* The bosons are numbered from $0$ in Lean: the index `a : Fin N` is the
  boson $J^{[a+1]}$. Neighbouring bosons are given by a pair `a`, `b` with
  `b.val = a.val + 1`. `pairQ a b` is the charge $e_a-e_b$.
* `centred N` is the space of the polynomials without the sum of the
  bosons: the polynomials that the derivatives $\sum_a\partial/\partial
  x_{l,a}$, `sumDerivN N l`, kill.
* A weight is a term `ν : Fin N → ℤ`. It is dominant if
  `ν b ≤ ν a` for neighbours. `dualWeight μ` is the weight
  $\mu^*_a=-\mu_{N-1-a}$ (indices from $0$), which is dominant if $\mu$
  is.
* Many hypotheses come from the `variable` lines of the files, for example
  `hν`, that $\nu$ is dominant. The dictionaries name those that the
  quotations do not show.
* Vertex operator algebras $W$ act on weak modules as in the
  [statements on affine modules](AffineModulesStatements.md);
  `Submodule'.toWeakModule` is a submodule as a module of its own.

## 1. Fock modules and their screening operators

**Mathematics.** For $p\in\mathbb C^N$ let $F_p$ be the Fock module of
the bosons with the zero modes $J^{[a]}_{(0)}=p_a$, on the space of
polynomials. Let $q=e_a-e_{a+1}$, and let $m=(p_a-p_{a+1})/\kappa$ be an
integer. The mode $V_{q,(m)}:F_p\to F_{p+q}$ commutes with all modes of
all states of $W_N$.

**Lean.**

Source: [VOA/Examples/MiuraFock.lean](../VOA/Examples/MiuraFock.lean)

~~~lean
/-- The state of the current that shifts the zero modes of the bosons by the momentum `p`. -/
def momState (p : Fin N → ℂ) : FockN N := currentStateN N fun a => (α + 1)⁻¹ * p a
~~~

Source: [VOA/Examples/MiuraFock.lean](../VOA/Examples/MiuraFock.lean)

~~~lean
/-- **The Fock module of momentum `p`** of the algebra of `N` bosons. -/
def fock (p : Fin N → ℂ) : WeakModule (ambient α hα N) (FockN N) :=
  (adjointWeakModule (ambient α hα N)).shift (momState_mem α hα p) (mode_momState_zero α hα p)
~~~

Source: [VOA/Examples/MiuraFock.lean](../VOA/Examples/MiuraFock.lean)

~~~lean
/-- **The screening operators commute with `W_N`.**  Let `b = a + 1` and let `m = (p_a − p_b)/κ` be
an integer.  The mode `V₍ₘ₎` of the vertex operator of charge `q = e_a − e_b`, as a map from the
Fock module of momentum `p` to that of momentum `p + q`, commutes with all modes of all states of
`W_N`. -/
theorem screening_intertwines (n : ℕ) (p : Fin (n + 2) → ℂ) {a b : Fin (n + 2)}
    (hab : b.val = a.val + 1) (m : ℤ) (hm : (α + 1) * m = p a - p b) {u : FockN (n + 2)}
    (hu : u ∈ wSubmodule α hα (n + 2)) (k : ℤ) (x : FockN (n + 2)) :
    vop (pairQ a b) (α + 1)⁻¹ m (mode ((fock α hα p).YM u) k x) =
      mode ((fock α hα (p + pairQ a b)).YM u) k (vop (pairQ a b) (α + 1)⁻¹ m x) :=
~~~

**Dictionary.**

* `ambient α hα N` is the vertex operator algebra of the $N$ bosons at the
  level $\kappa$, with the conformal vector of $W_N\times$Heisenberg.
  `shift` is the spectral flow of the
  [statements on affine modules](AffineModulesStatements.md), section
  4.1, for a current with $h_{(0)}=0$. It adds $p_a$ to the zero mode of
  $J^{[a+1]}$, which is zero in the algebra (`Miura.fock_currentStateN`
  in the same file).
* The spaces of all Fock modules are the same space `FockN N`.
* The mode $m$ is an integer `m : ℤ` with `hm : (α + 1) * m = p a - p b`.

**Status.** Known (Feigin–Frenkel), as a special case of the screening
operators between Fock modules. The hypotheses are met for
$p=\kappa\nu$ and every weight $\nu$ (section 2).

## 2. The degenerate modules and their highest weights

**Mathematics.** Let $\nu\in\mathbb Z^N$.

1. The polynomials in $F_{\kappa\nu}$ without the sum of the bosons that
   are killed by $V_{e_a-e_{a+1},(\nu_a-\nu_{a+1})}$ for all neighbours
   form a module $T_\nu$ of $W_N$.
2. Let $W^{(r)}$ be the generators of $W_N\times$Heisenberg, the
   coefficients in
   $(\alpha\partial+J^{[N]})\cdots(\alpha\partial+J^{[1]})
   =\sum_rW^{(r)}(\alpha\partial)^{N-r}$, with the derivatives on the
   right. On the vector $1\in F_p$ the zero mode of $W^{(r)}$, the mode of
   index $r-1$, is a scalar $c_{N-r}$, the modes of larger index are zero,
   and
   $$
    \sum_{j=0}^Nc_j\,x(x-\alpha)\cdots(x-(j-1)\alpha)
    =\prod_{a=1}^N(x+p_a-(a-1)\alpha).
   $$
3. The zero modes of the states of $W_N$ of positive weight act on
   $1\in F_p$ by scalars, the *highest weight* $\chi_p$. On the generators
   of $W_N$, which are the $W^{(r)}$, $2\le r\le N$, without the sum of the
   bosons, they are the scalars of part 2 for $p_a-\frac1N\sum_bp_b$ in
   place of $p_a$.
4. $\chi_p=\chi_{p'}$ if and only if the numbers $p'_a-(a-1)\alpha$ are
   the numbers $p_a-(a-1)\alpha$ up to a permutation and a common shift.
5. On the vectors of degree $d$ in $F_p$ without the sum of the bosons
   $L_0$ of $W_N$ is $h(p)+d$, with
   $$
    h(p)=\frac1{2\kappa}\Bigl(\sum_ap_a^2-\frac1N\Bigl(\sum_ap_a\Bigr)^2\Bigr)
    +\frac\alpha\kappa\sum_a\Bigl(\frac{N+1}2-a\Bigr)p_a .
   $$

**Lean.**

Source: [VOA/Examples/WNDegenerate.lean](../VOA/Examples/WNDegenerate.lean)

~~~lean
/-- The momentum `κν`. -/
def momentum (ν : Fin N → ℤ) (a : Fin N) : ℂ := (α + 1) * ν a
~~~

Source: [VOA/Examples/WNDegenerate.lean](../VOA/Examples/WNDegenerate.lean)

~~~lean
/-- **The degenerate module `T_ν`**, as a space of polynomials: the joint kernel of the screening
operators, on the polynomials without the sum of the bosons. -/
def degenerate (ν : Fin N → ℤ) : Submodule ℂ (FockN N) :=
  centred N ⊓ ⨅ (a : Fin N) (b : Fin N) (_ : b.val = a.val + 1),
    LinearMap.ker (vop (pairQ a b) (α + 1)⁻¹ (ν a - ν b))
~~~

Source: [VOA/Examples/WNDegenerate.lean](../VOA/Examples/WNDegenerate.lean)

~~~lean
/-- **The degenerate module `T_ν` of `W_N`**, by free fields. -/
def degenerateModule (n : ℕ) (ν : Fin (n + 2) → ℤ) :
    WeakModule (wAlgebra α hα (n + 2) (by omega)) (degenerate α ν) :=
  (degenerateSub α hα n ν).toWeakModule
~~~

Source: [VOA/Examples/WNDegenerate.lean](../VOA/Examples/WNDegenerate.lean)

~~~lean
theorem degenerateModule_mode (n : ℕ) (ν : Fin (n + 2) → ℤ)
    (u : ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1}) (k : ℤ)
    (x : degenerate α ν) :
    ((mode ((degenerateModule α hα n ν).YM u) k x : degenerate α ν) : FockN (n + 2)) =
      mode ((fock α hα (momentum α ν)).YM
        ((u : (subalgebra α hα (n + 2)).carrier) : FockN (n + 2))) k x := rfl
~~~

Source: [VOA/Examples/WNDegenerate.lean](../VOA/Examples/WNDegenerate.lean)

~~~lean
/-- **The highest weight of the Fock module.**  On the vector `1` of the Fock module of momentum
`p` the generator `W^(r)` of `W_N × Heisenberg`, the coefficient in
`(α∂ + J_{N−1}) ⋯ (α∂ + J_0) = ∑_r W^(r) (α∂)^{N−r}`, acts by its zero mode as the scalar `c_{N−r}`
and by zero in its modes of larger index; the scalars are given by
`∑_j c_j x (x − α) ⋯ (x − (j − 1)α) = ∏_a (x + p_a − aα)` (`sum_hwCoeff`). -/
theorem gen_top_mode (p : Fin N → ℂ) {r : ℕ} (hr : r ≤ N) :
    (∀ k : ℤ, (r : ℤ) ≤ k → mode ((fock α hα p).YM (gen α N r)) k 1 = 0) ∧
      mode ((fock α hα p).YM (gen α N r)) ((r : ℤ) - 1) 1 =
        hwCoeff α (fun a => if h : a < N then p ⟨a, h⟩ else 0) N (N - r) • 1 := by
~~~

Source: [VOA/Examples/WNDegenerate.lean](../VOA/Examples/WNDegenerate.lean)

~~~lean
/-- **The generating function of the highest weight**:
`∑_j c_j x (x − α) ⋯ (x − (j − 1)α) = ∏_{a < L} (x + π_a − aα)`. -/
theorem sum_hwCoeff (π : ℕ → ℂ) (x : ℂ) (L : ℕ) :
    ∑ j ∈ range (L + 1), hwCoeff α π L j * ∏ i ∈ range j, (x - i * α) =
      ∏ a ∈ range L, (x + π a - a * α) := by
~~~

Source: [VOA/Examples/WNHighestWeight.lean](../VOA/Examples/WNHighestWeight.lean)

~~~lean
/-- **The zero modes act on the vector `1` by the highest weight.** -/
theorem hwChar_mode_one (p : Fin (n + 2) → ℂ) {s : ℤ} {u : WState α hα n}
    (hu : u ∈ (wN α hα n).grading s) :
    mode ((wFock α hα n p).YM u) (s - 1) 1 = hwChar α hα n p u • 1 := by
~~~

Source: [VOA/Examples/WNHighestWeight.lean](../VOA/Examples/WNHighestWeight.lean)

~~~lean
/-- The values of the highest weight on the generators. -/
theorem hwChar_gen (p : Fin (n + 2) → ℂ) (d : Fin (n + 1)) :
    hwChar α hα n p (wGen α hα n d) = hwCoeff α (meanFree p) (n + 2) (n - d.val) := by
~~~

Source: [VOA/Examples/WNHighestWeight.lean](../VOA/Examples/WNHighestWeight.lean)

~~~lean
/-- **Two Fock modules have the same highest weight if and only if** the numbers `p_a − aα` of the
two momenta agree up to a permutation and a common shift. -/
theorem hwChar_eq_iff {p p' : Fin (n + 2) → ℂ} : hwChar α hα n p' = hwChar α hα n p ↔
    ∃ (σ : Equiv.Perm (Fin (n + 2))) (c : ℂ), ∀ a, p' a = dot α σ p a + c := by
~~~

Source: [VOA/Examples/WNConformalWeight.lean](../VOA/Examples/WNConformalWeight.lean)

~~~lean
/-- **The conformal weight of the Fock module** of momentum `p` of `W_N`. -/
def confWeight {N : ℕ} (p : Fin N → ℂ) : ℂ :=
  1 / (2 * (α + 1)) * (∑ a, p a ^ 2 - (∑ a, p a) ^ 2 / N) +
    α / (α + 1) * ∑ a : Fin N, (((N : ℂ) - 1) / 2 - ((a : ℕ) : ℂ)) * p a
~~~

Source: [VOA/Examples/WNTwoLabelGeneration.lean](../VOA/Examples/WNTwoLabelGeneration.lean)

~~~lean
/-- On the homogeneous polynomials without the sum of the bosons `L₀` is the degree plus the
conformal weight. -/
theorem conformal_mode_centred (p : Fin (n + 2) → ℂ) {d : ℤ} {y : FockN (n + 2)}
    (hy : y ∈ gradingZN (n + 2) d) (hc : ∀ l, sumDerivN (n + 2) l y = 0) :
    mode ((wFock α hα n p).YM (wN α hα n).conformalVector) 1 y = (confWeight α p + d) • y := by
~~~

**Dictionary.**

* `momentum α ν` is $\kappa\nu$. `degenerateModule α hα n ν` is the
  submodule `degenerateSub α hα n ν` of $F_{\kappa\nu}$, with the space
  `degenerate α ν`, as a module of its own. `ModeCommutant.commutant` in
  `degenerateModule_mode` is the space of the states of $W_N$, as a
  commutant.
* `gen α N r` is the polynomial of $W^{(r)}$. `hwCoeff α π L j` is the
  number $c_j$ for the first $L$ factors and the momentum $\pi$, defined by
  a recursion.
* `wFock α hα n p` is $F_p$ as a module of $W_N$, and
  `(wN α hα n).grading s` is the space of states of weight $s$. `hwChar`
  is $\chi_p$, as a linear function on all of $W_N$.
* `wGen α hα n d` is the generator of $W_N$ of weight $d+2$, and
  `meanFree p a` is $p_a-\frac1N\sum_bp_b$.
* `dot α σ p` is the momentum $p'$ with
  $p'_a-a\alpha=p_{\sigma(a)}-\sigma(a)\alpha$, indices from $0$.

**Status.** The highest weights are known (Fateev–Lukyanov;
Bouwknegt–Schoutens). $T_\nu$ is defined for every weight; it contains the
vector $1$ if $\nu$ is dominant (`Miura.one_mem_degenerate`). By part 5
the grading of $T_\nu$ by the degree is that by $L_0$.

## 3. Irreducibility at $\alpha=0$ and at generic parameters

**Mathematics.** Let $\nu$ be a dominant weight. There is a countable set
$E\subset\mathbb C$, which does not contain $0$, such that for every
$\alpha\ne-1$ outside of $E$ the module $T_\nu$ is irreducible, and its
graded dimensions are those at $\alpha=0$.

At $\alpha=0$ every nonzero vector of $T_\nu$ generates $T_\nu$, for every
weight $\nu$; if $\nu$ is not dominant, $T_\nu=0$ at $\alpha=0$.

**Lean.**

Source: [VOA/Examples/WNGeneric.lean](../VOA/Examples/WNGeneric.lean)

~~~lean
/-- **The degenerate modules at `α = 0` and at generic parameters**: for a dominant weight `ν` there
is a countable set of parameters, which does not contain `0`, such that for every other `α ≠ −1` the
module `T_ν` is irreducible and has the graded dimensions of `α = 0`. -/
theorem exists_countable_irreducible : ∃ E : Set ℂ, E.Countable ∧ 0 ∉ E ∧
    ∀ (α : ℂ) (hα : α + 1 ≠ 0), α ∉ E → (degenerateModule α hα n ν).IsIrreducible ∧ ∀ d : ℕ,
      Module.finrank ℂ (degenerate α ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) =
        Module.finrank ℂ (degenerate 0 ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) :=
~~~

Source: [VOA/Examples/WNLevelOne.lean](../VOA/Examples/WNLevelOne.lean)

~~~lean
/-- **The degenerate modules are irreducible at `α = 0`**: if `P ≠ 0` and `P'` are vectors of `T_ν`,
then `P'` is a finite sum of vectors `Q₍ₖ₎P` with states `Q` of `W_N`. -/
theorem exists_modes_degenerate_zero (n : ℕ) (ν : Fin (n + 2) → ℤ) {P P' : FockN (n + 2)}
    (hP : P ∈ degenerate 0 ν) (hP' : P' ∈ degenerate 0 ν) (hne : P ≠ 0) :
    ∃ (m : ℕ) (Q : Fin m → FockN (n + 2)) (k : Fin m → ℤ),
      (∀ l, Q l ∈ wSubmodule 0 zero_add_one_ne (n + 2)) ∧
        P' = ∑ l, mode ((fock 0 zero_add_one_ne (momentum 0 ν)).YM (Q l)) (k l) P :=
~~~

Source: [VOA/Examples/WNLevelOne.lean](../VOA/Examples/WNLevelOne.lean)

~~~lean
/-- At `α = 0` the degenerate module of a weight that is not dominant is zero. -/
theorem degenerate_zero_eq_bot {n : ℕ} {ν : Fin (n + 2) → ℤ} {a b : Fin (n + 2)} (hab : a < b)
    (h : ν a < ν b) : degenerate 0 ν = ⊥ := by
~~~

**Dictionary.**

* In the first theorem $\nu$ is dominant by the hypothesis `hν` of the
  `variable` line.
* The statement on generation is phrased with vectors: every vector of
  $T_\nu$ is a finite sum of vectors $Q_{(k)}P$ with states $Q$ of $W_N$,
  for a given nonzero $P$.

**Status.** At generic parameters irreducibility is Proposition 7.2 of
Arakawa–Creutzig–Linshaw (*W-algebras as coset vertex algebras*), with one
label zero. At $\alpha=0$ the statements are known from the
theory of dual pairs (Dong–Li–Mason; E. Frenkel–Kac–Radul–Wang). The set
$E$ is not made explicit. The witness `generic_irreducible` gives, for
every $N$ and every dominant $\nu$, an irrational parameter outside of it,
by cardinality.

## 4. Characters

**Mathematics.** Let $\mu$ be a dominant weight, $\nu_a=-\mu_{N+1-a}$, and
let $F$ be the irreducible representation of $\mathfrak{gl}_N$ of highest
weight $\mu$, with the spaces $F[\eta]$ of vectors of weight
$\eta\in\mathbb Z^N$. At $\alpha=0$
$$
 \sum_d\dim(T_\nu)_d\,q^d
 =\frac{\sum_\sigma\operatorname{sgn}(\sigma)\,q^{\sum_i(i-\mu_i)(i-\sigma(i))}}
 {\prod_{j\ge1}(1-q^j)^{N-1}}
 =\prod_{s=2}^N\prod_{j\ge s}\frac1{1-q^j}\cdot\sum_\eta\dim F[\eta]\,
 q^{\sum_ii(\eta_i-\mu_i)} .
$$
For families $A,B\in\mathbb Z^N$ let
$$
 \sum_dc_d(A,B)\,q^d
 =\frac{\sum_\tau\operatorname{sgn}(\tau)\,q^{\sum_iA_i(B_i-B_{\tau(i)})}}
 {\prod_{j\ge1}(1-q^j)^{N-1}} .
$$
Then $c_d(A,B)=c_d(B,A)$. Now let $\nu$ be any dominant weight,
independent of $\mu$. With $A_i=i+\nu_{N-1-i}$ and $B_i=i-\mu_i$ (indices
from $0$) this series is the product of the character of $T_\nu$ at
$\alpha=0$ and of the character of $F$ graded by
$\sum_iA_i(\eta_i-\mu_i)$.

**Lean.**

Source: [VOA/Examples/WNCharacter.lean](../VOA/Examples/WNCharacter.lean)

~~~lean
/-- The number of the monomials of degree `k` in the creation modes of `r` bosons; zero for negative
`k`. -/
def oscCount (r : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then coeff k.toNat (reciprocalEuler ^ r : PowerSeries ℤ) else 0
~~~

Source: [VOA/Examples/WNCharacter.lean](../VOA/Examples/WNCharacter.lean)

~~~lean
/-- **The graded dimensions of the degenerate modules at `α = 0`**: for a dominant weight `μ` and
`ν = −μ ∘ rev`,

  `∑_d dim (T_ν)_d q^d = ∑_σ sgn(σ) q^{∑_i (i − μ_i)(i − σ(i))} / ∏_{j ≥ 1} (1 − q^j)^{N−1}`. -/
theorem finrank_degenerate_zero {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ i j : Fin (n + 2), i < j → μ j ≤ μ i) (d : ℕ) :
    (finrank ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) :
      ℤ) = ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) *
        oscCount (n + 1) (d - ∑ i, ((i.val : ℤ) - μ i) * weight σ i) :=
~~~

Source: [VOA/Examples/WNCharacter.lean](../VOA/Examples/WNCharacter.lean)

~~~lean
/-- The number of the monomials of degree `k` in the creation modes of the generators of `W_N`; zero
for negative `k`. -/
def genCount (n : ℕ) (k : ℤ) : ℤ := if 0 ≤ k then (Nat.card (TraceParts n k.toNat) : ℤ) else 0
~~~

Source: [VOA/Examples/WNCharacter.lean](../VOA/Examples/WNCharacter.lean)

~~~lean
/-- **The character of a degenerate module and that of a representation.**  Let `F` be an
irreducible finite-dimensional representation of the matrix units with highest weight `μ`, graded by
the height of the weights above `μ`.  Then at `α = 0`

  `ch T_ν = ch W_N · ch F`,  `ν = −μ ∘ rev`. -/
theorem finrank_degenerate_eq_character {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] {A : Action (n + 2) F} (hA : A.Irreducible) {μ : Fin (n + 2) → ℤ}
    {v : F} (hv : A.IsHighest μ v) (h0 : v ≠ 0) (d : ℕ) :
    (finrank ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) :
      ℤ) = ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
        genCount n (d - (Action.height η - Action.height μ)) := by
~~~

Source: [VOA/Examples/WNTwoLabelCount.lean](../VOA/Examples/WNTwoLabelCount.lean)

~~~lean
/-- **The coefficients of the character with two labels**,
`∑_τ sgn(τ) q^{∑_i A_i (B_i − B_{τ(i)})} / ∏_j (1 − q^j)^{N−1}`. -/
def twoLabelCount (A B : Fin (n + 2) → ℤ) (d : ℤ) : ℤ :=
  ∑ τ : Perm (Fin (n + 2)), (Perm.sign τ : ℤ) * oscCount (n + 1) (d - ∑ i, A i * (B i - B (τ i)))
~~~

Source: [VOA/Examples/WNTwoLabelCount.lean](../VOA/Examples/WNTwoLabelCount.lean)

~~~lean
/-- **The symmetry in the two labels.** -/
theorem twoLabelCount_comm (A B : Fin (n + 2) → ℤ) (d : ℤ) :
    twoLabelCount A B d = twoLabelCount B A d := by
~~~

Source: [VOA/Examples/WNTwoLabelCount.lean](../VOA/Examples/WNTwoLabelCount.lean)

~~~lean
/-- The coweight of a dominant weight. -/
def labelWeight (ν : Fin (n + 2) → ℤ) (i : Fin (n + 2)) : ℤ := i.val + ν (Fin.rev i)
~~~

Source: [VOA/Examples/WNTwoLabelCount.lean](../VOA/Examples/WNTwoLabelCount.lean)

~~~lean
/-- The dimension of the piece of degree `k` of the degenerate module `T_ν` at `α = 0`; zero for
negative `k`. -/
def degenerateCount (ν : Fin (n + 2) → ℤ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (finrank ℂ (degenerate 0 ν ⊓ gradingWN (n + 2) k.toNat :
    Submodule ℂ (FockN (n + 2))) : ℤ) else 0
~~~

Source: [VOA/Examples/WNTwoLabelCount.lean](../VOA/Examples/WNTwoLabelCount.lean)

~~~lean
/-- **The series with two labels** is the product of the character of the degenerate module `T_ν` at
`α = 0` and of the character of the irreducible representation of highest weight `μ`, graded by the
value of the coweight of `ν` on the weights minus its value on `μ`. -/
theorem sum_degenerate_eq {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) {F : Type*} [AddCommGroup F]
    [Module ℂ F] [FiniteDimensional ℂ F] {A : Action (n + 2) F} (hA : A.Irreducible)
    {μ : Fin (n + 2) → ℤ} {v : F} (hv : A.IsHighest μ v) (h0 : v ≠ 0) (d : ℤ) :
    ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
      degenerateCount ν (d - (coval (labelWeight ν) η - coval (labelWeight ν) μ)) =
        twoLabelCount (labelWeight ν) (labelWeight (dualWeight μ)) d := by
~~~

**Dictionary.**

* The series are given by their coefficients: `oscCount r k` is the
  coefficient of $q^k$ in $\prod_j(1-q^j)^{-r}$, and `genCount n k` that
  of $\prod_{s=2}^N\prod_{j\ge s}(1-q^j)^{-1}$, the character of $W_N$ at
  $\alpha=0$. Both are zero for negative $k$. `degenerateCount ν k` is the
  dimension of the piece of degree $k$ of $T_\nu$ at $\alpha=0$.
* `weight σ i` is $i-\sigma(i)$. `A : Action (n + 2) F` is an action of
  the matrix units on $F$, irreducible by `hA`, and $v\ne0$ is a highest
  weight vector of weight $\mu$ (`hv : A.IsHighest μ v`, `h0`).
  `A.space ⊤ η` is $F[\eta]$, `Action.height η` is $\sum_ii\eta_i$ and
  `coval a η` is $\sum_ia_i\eta_i$, with indices from $0$. The sums over
  $\eta$ are finite.

**Status.** The first formula is in E. Frenkel–Kac–Radul–Wang, section 6,
as a product. The series with two labels is formula (4.19) of
Arakawa–E. Frenkel. The witness `character_witness` gives the
representations for every dominant weight. Weyl's character formula
(`TypeAWeyl.Action.Irreducible.sum_character_fun`) and the formula for the
multiplicity of a highest weight
(`TypeAWeyl.Action.Stable.finrank_highest`), which enter, are proved in
`VOA/Representation` for all $N$.

## 5. Feigin–Frenkel duality and the second family

**Mathematics.** Let $\alpha\ne-1$ and
$\alpha^\vee=(\alpha+1)^{-1}-1=-\alpha/(\alpha+1)$.

1. The scaling $J^{[a]}\mapsto-J^{[a]}/(\alpha+1)$ is an isomorphism of
   $W_N$ at the parameter $\alpha^\vee$ with $W_N$ at $\alpha$. It
   preserves the vacuum, all products and the conformal vector.
2. Let $T^\vee_\nu$ be the space of the polynomials in $F_{-\nu}$ without
   the sum of the bosons that are killed by the modes $\nu_a-\nu_{a+1}$ of
   the vertex operators of charge $-(\alpha+1)(e_a-e_{a+1})$, for all
   neighbours. It is a module of $W_N$, isomorphic through part 1 to the
   module $T_\nu$ at $\alpha^\vee$.

**Lean.**

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- **The dual parameter** `α^∨ = −α/(α + 1)`: `(α + 1)(α^∨ + 1) = 1`. -/
def dualParam (α : ℂ) : ℂ := (α + 1)⁻¹ - 1
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- The scaling `X (n, a) ↦ c X (n, a)` of the polynomials of `N` bosons. -/
def scaleN (N : ℕ) (c : ℂ) : FockN N →ₐ[ℂ] FockN N := aeval fun i => c • X i
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- **Feigin–Frenkel duality for `W_N`**: the scaling `J_a ↦ −J_a/(α + 1)` as a linear isomorphism
from `W_N` at the dual parameter `−α/(α + 1)` onto `W_N` at `α`. -/
def dualEquiv (n : ℕ) :
    ModeCommutant.commutant (algebra (dualParam α) (dualParam_ne hα) (n + 2))
        {genS (dualParam α) (dualParam_ne hα) (n + 2) 1} ≃ₗ[ℂ]
      ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1} :=
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
theorem coe_dualEquiv (x : ModeCommutant.commutant (algebra (dualParam α) (dualParam_ne hα) (n + 2))
      {genS (dualParam α) (dualParam_ne hα) (n + 2) 1}) :
    ((dualEquiv hα n x : (subalgebra α hα (n + 2)).carrier) : FockN (n + 2)) =
      scaleN (n + 2) (-(α + 1)⁻¹)
        ((x : (subalgebra (dualParam α) (dualParam_ne hα) (n + 2)).carrier) : FockN (n + 2)) := by
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- **The duality preserves the vacuum and all products.** -/
theorem dualEquiv_isVOAHom : IsVOAHom (wAlgebra (dualParam α) (dualParam_ne hα) (n + 2) (by omega))
    (wAlgebra α hα (n + 2) (by omega)) (dualEquiv hα n).toLinearMap := by
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- **The duality preserves the conformal vector.** -/
theorem dualEquiv_conformalVector :
    dualEquiv hα n (wAlgebra (dualParam α) (dualParam_ne hα) (n + 2) (by omega)).conformalVector =
      (wAlgebra α hα (n + 2) (by omega)).conformalVector := by
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- **The degenerate module `T^∨_ν` of the second family**, as a space of polynomials: the joint
kernel of the dual screening operators, the modes `ν_a − ν_{a+1}` of the vertex operators of charge
`−(α + 1)(e_a − e_{a+1})`, on the polynomials without the sum of the bosons. -/
def dualDegenerate (α : ℂ) (ν : Fin N → ℤ) : Submodule ℂ (FockN N) :=
  centred N ⊓ ⨅ (a : Fin N) (b : Fin N) (_ : b.val = a.val + 1),
    LinearMap.ker (vop (-(α + 1) • pairQ a b) (α + 1)⁻¹ (ν a - ν b))
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- **The degenerate module `T^∨_ν` of `W_N`**, by free fields. -/
def dualDegenerateModule :
    WeakModule (wAlgebra α hα (n + 2) (by omega)) (dualDegenerate α ν) :=
  (dualDegenerateSub α hα n ν).toWeakModule
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- **The second family is the first family at the dual parameter**, through the duality of
`W_N`. -/
def dualDegenerateEquiv : (dualPullback α hα n ν).Equiv (dualDegenerateModule α hα n ν) where
~~~

Source: [VOA/Examples/MiuraDuality.lean](../VOA/Examples/MiuraDuality.lean)

~~~lean
/-- **The modules of the second family are irreducible** if the module of the first family at the
dual parameter `−α/(α + 1)` is irreducible. -/
theorem dualDegenerateModule_irreducible {ν : Fin (n + 2) → ℤ}
    (h : (degenerateModule (dualParam α) (dualParam_ne hα) n ν).IsIrreducible) :
    (dualDegenerateModule α hα n ν).IsIrreducible :=
~~~

**Dictionary.**

* The space of $W_N$ is written as the commutant of `genS α hα (n + 2) 1`,
  the Heisenberg current, in the Miura algebra `algebra α hα (n + 2)`;
  this is the space of `wAlgebra`.
* `dualPullback α hα n ν` is the module $T_\nu$ at $\alpha^\vee$, on which
  $W_N$ at $\alpha$ acts through the inverse of the duality, and `Equiv`
  is an isomorphism of weak modules.

**Status.** Part 1 is the theorem of Feigin and E. Frenkel for
$\mathfrak{sl}_N$, for every $\alpha\ne-1$, in the free field realization;
the proof by scaling is in Arakawa's lectures (Corollaries 5.20 and 5.21).
There are no further hypotheses. `dualDegenerateModule_irreducible`
assumes that $T_\nu$ at $\alpha^\vee$ is irreducible; the witness
`dual_witness` gives a parameter for every dominant $\nu$.

## 6. Modules with two labels

**Mathematics.** For $\nu,\nu'\in\mathbb Z^N$ let $T_{\nu,\nu'}$ be the
$W_N$-submodule of $F_{\kappa\nu-\nu'}$ that the vector $1$ generates.

1. The scaling of section 5 takes $T_{\nu',\nu}$ at $\alpha^\vee$ onto
   $T_{\nu,\nu'}$ at $\alpha$.
2. Let $\nu$ be dominant. If $T_\nu$ is irreducible, then
   $T_{\nu,0}=T_\nu$. If $T^\vee_\nu$ is irreducible, then
   $T_{0,\nu}=T^\vee_\nu$.

**Lean.**

Source: [VOA/Examples/WNTwoLabels.lean](../VOA/Examples/WNTwoLabels.lean)

~~~lean
/-- The momentum `κν − ν'`. -/
def twoLabelMomentum {N : ℕ} (α : ℂ) (ν ν' : Fin N → ℤ) (a : Fin N) : ℂ := momentum α ν a - ν' a
~~~

Source: [VOA/Examples/WNTwoLabels.lean](../VOA/Examples/WNTwoLabels.lean)

~~~lean
/-- **The submodule that a vector generates**: the intersection of the submodules that contain
it. -/
def Submodule'.generated (A : WeakModule W M) (x : M) : Submodule' A where
  carrier := sInf {p | ∃ S : Submodule' A, S.carrier = p ∧ x ∈ p}
  act_mem u k y hy := by
    rw [Submodule.mem_sInf] at hy ⊢
    rintro p ⟨S, rfl, hx⟩
    exact S.act_mem u k (hy _ ⟨S, rfl, hx⟩)
~~~

Source: [VOA/Examples/WNTwoLabels.lean](../VOA/Examples/WNTwoLabels.lean)

~~~lean
/-- **The module `T_{ν,ν'}` of `W_N` with two labels**, as a submodule of the Fock module of
momentum `κν − ν'`: the submodule that the vector `1` generates. -/
def twoLabelSub : Submodule' (wFock α hα n (twoLabelMomentum α ν ν')) := Submodule'.generated _ 1
~~~

Source: [VOA/Examples/WNTwoLabels.lean](../VOA/Examples/WNTwoLabels.lean)

~~~lean
/-- **The module `T_{ν,ν'}` of `W_N` with two labels.** -/
def twoLabelModule : WeakModule (wAlgebra α hα (n + 2) (by omega))
    (twoLabelSub α hα n ν ν').carrier :=
  (twoLabelSub α hα n ν ν').toWeakModule
~~~

Source: [VOA/Examples/WNTwoLabels.lean](../VOA/Examples/WNTwoLabels.lean)

~~~lean
/-- **Feigin–Frenkel duality exchanges the two labels**: the scaling of the bosons takes `T_{ν',ν}`
at the dual parameter onto `T_{ν,ν'}`. -/
theorem scaleN_mem_twoLabel :
    (twoLabelSub (dualParam α) (dualParam_ne hα) n ν' ν).carrier.map
      (scaleEquiv (n + 2) (dualScale_ne hα)).toLinearMap = (twoLabelSub α hα n ν ν').carrier := by
~~~

Source: [VOA/Examples/WNTwoLabels.lean](../VOA/Examples/WNTwoLabels.lean)

~~~lean
/-- **The first family**: `T_{ν,0} = T_ν`, if this module is irreducible. -/
theorem twoLabelSub_zero_right (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (hirr : (degenerateModule α hα n ν).IsIrreducible) :
    (twoLabelSub α hα n ν 0).carrier = degenerate α ν := by
~~~

Source: [VOA/Examples/WNTwoLabels.lean](../VOA/Examples/WNTwoLabels.lean)

~~~lean
/-- **The second family**: `T_{0,ν} = T^∨_ν`, if this module is irreducible. -/
theorem twoLabelSub_zero_left (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (hirr : (dualDegenerateModule α hα n ν).IsIrreducible) :
    (twoLabelSub α hα n 0 ν).carrier = dualDegenerate α ν := by
~~~

**Dictionary.** `scaleEquiv` is the scaling as a linear isomorphism of the
polynomials. In part 2 `hν` says that $\nu$ is dominant. In the notation of
Arakawa and E. Frenkel $T_{\nu,\nu'}$ corresponds to
$T^\kappa_{\nu'^*,\nu^*}$, with $\nu^*=$ `dualWeight ν`.

**Status.** The definition is explicit but says nothing on the structure of
the module; its irreducibility at irrational parameters, for dominant
labels and under a bound for the fundamental modules, is section 7. The
hypotheses of part 2 hold for all $\alpha$ outside a countable set
(section 3).

## 7. Fusion with a fundamental module, and irreducibility

**Mathematics.** Let $\omega_r=(1,\ldots,1,0,\ldots,0)$ with $r$ entries
$1$. Say that $r$ satisfies the *bound* if $T_{0,\omega_r}$ is spanned by
at most $\binom Nr$ vectors modulo the products $u_{(-k)}b$, $k\ge1$, with
the states $u$ of $W_N$ of positive weight and $b\in T_{0,\omega_r}$, in
every degree of some grading that is bounded below and compatible with the
modes.

1. For all momenta $p$, $q$ there is an intertwining operator of type
   $\binom{F_{p+q}}{F_q\ F_p}$ of the algebra of the bosons, in which the
   vector $1$ of $F_q$ acts by the vertex operator of charge $q$.
2. Let $\alpha$ be irrational, let $\nu$, $\mu$ be dominant weights, and
   let all $r=1,\ldots,N-1$ satisfy the bound. Every nonzero
   $W_N$-submodule of $F_{\kappa\nu-\mu}$ that consists of polynomials
   without the sum of the bosons contains the vector $1$. In particular
   $T_{\nu,\mu}$ is irreducible.
3. (The selection rule.) Let $T$ be a submodule of $F_{-\omega_r}$ that
   contains $1$ and is spanned by at most $\binom Nr$ vectors modulo the
   products $u_{(-k)}b$. Let $p$ be a momentum such that the highest
   weights of the $F_{p-e_S}$, for the sets $S$ of $r$ indices with the
   indicators $e_S$, are different. If $f\ne0$ is a three-point function on
   $T$ with the highest weight $\chi_p$ at zero, on which $L_0$ acts at
   infinity by a scalar $c$, then $c=h(p-e_S)$ for a set $S$ of $r$
   indices.

**Lean.**

Source: [VOA/Modules/WeakIntertwiner.lean](../VOA/Modules/WeakIntertwiner.lean)

~~~lean
/-- **A weak intertwining operator** of type `(B; P, A)`: the modes `b₍ₙ₎ : A → B` of the vectors
`b` of `P`, with the Jacobi identity for the states of the algebra. -/
structure WeakIntertwiner (P : WeakModule W ℬ) (A : WeakModule W M) (B : WeakModule W N) where
  /-- The modes. -/
  act : ℬ →ₗ[ℂ] ℤ → (M →ₗ[ℂ] N)
  truncation : ∀ (b : ℬ) (x : M), ∃ L : ℕ, ∀ n : ℤ, (L : ℤ) ≤ n → act b n x = 0
  jacobi : ∀ (u : 𝒱) (b : ℬ) (x : M) (ℓ m n : ℤ), ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
    ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
        (mode (B.YM u) (ℓ + m - i) (act b (n + i) x) -
          negOnePow ℓ • act b (ℓ + n - i) (mode (A.YM u) (m + i) x)) =
      ∑ i ∈ range J, cbz m i • act (mode (P.YM u) (ℓ + i) b) (m + n - i) x
~~~

Source: [VOA/Examples/FockIntertwiner.lean](../VOA/Examples/FockIntertwiner.lean)

~~~lean
/-- **The intertwining operator** of type `(F_{p+q}; F_q, F_p)`. -/
def fockInt : WeakIntertwiner (fock α hα q) (fock α hα p) (fock α hα (p + q)) where
~~~

Source: [VOA/Examples/FockIntertwiner.lean](../VOA/Examples/FockIntertwiner.lean)

~~~lean
/-- **The operator of the vector `1` is the vertex operator.** -/
theorem fockInt_one (n : ℤ) : (fockInt α hα p q).act 1 n = vop q (α + 1)⁻¹ n := by
~~~

Source: [VOA/Modules/ThreePoint.lean](../VOA/Modules/ThreePoint.lean)

~~~lean
/-- **Vectors that span a graded module modulo the products** `u₍₋ₖ₎b` with homogeneous states
`u ∈ G` of positive weight, `k ≥ 1`. -/
structure C1Span (G : Set 𝒱) {J : Type*} (g : ℤ → Submodule ℂ ℬ) (v : J → ℬ) : Prop where
  shift : ∀ (s : ℤ), ∀ u ∈ W.grading s, ∀ (n d : ℤ), ∀ b ∈ g d,
    mode (P.YM u) n b ∈ g (d + s - n - 1)
  neg : ∀ d < 0, g d = ⊥
  top : ⨆ d, g d = ⊤
  span : ∀ d, g d ≤ Submodule.span ℂ (Set.range v) ⊔ Submodule.span ℂ {y | ∃ s : ℕ, 1 ≤ s ∧
    ∃ u ∈ W.grading s, u ∈ G ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ d' : ℤ, d' + s + k - 1 = d ∧ ∃ b ∈ g d',
      mode (P.YM u) (-(k : ℤ)) b = y}
~~~

Source: [VOA/Examples/WNFusion.lean](../VOA/Examples/WNFusion.lean)

~~~lean
/-- The fundamental weight `ω_r = (1, …, 1, 0, …, 0)`. -/
def fund (r : ℕ) (a : Fin (n + 2)) : ℤ := if a.val < r then 1 else 0
~~~

Source: [VOA/Examples/WNTwoLabelIrreducible.lean](../VOA/Examples/WNTwoLabelIrreducible.lean)

~~~lean
/-- **The bound for a fundamental module of the second family**: the module `T_{0,ω_r}` is spanned
by at most `C(N, r)` vectors modulo the products `u₍₋ₖ₎b` with the states `u` of `W_N` of positive
weight. -/
def FundamentalBound (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Finite J) (g : ℤ → Submodule ℂ (twoLabelSub α hα n 0 (fund m)).carrier)
    (v : J → (twoLabelSub α hα n 0 (fund m)).carrier),
    (twoLabelSub α hα n 0 (fund m)).toWeakModule.C1Span Set.univ g v ∧
      Nat.card J ≤ (n + 2).choose m
~~~

Source: [VOA/Examples/WNTwoLabelIrreducible.lean](../VOA/Examples/WNTwoLabelIrreducible.lean)

~~~lean
/-- **Every nonzero submodule of the polynomials without the sum of the bosons contains the vector**
`1`: in a Fock module of momentum `κν − μ` for dominant `ν`, `μ` at an irrational level, if the
fundamental modules of the second family satisfy the bound. -/
theorem one_mem_of_ne_bot {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a)
    (P : Submodule' (wFock α hα n (twoLabelMomentum α ν μ)))
    (hP : ∀ y ∈ P.carrier, ∀ l, sumDerivN (n + 2) l y = 0) (hne : P.carrier ≠ ⊥) :
    (1 : FockN (n + 2)) ∈ P.carrier := by
~~~

Source: [VOA/Examples/WNTwoLabelIrreducible.lean](../VOA/Examples/WNTwoLabelIrreducible.lean)

~~~lean
/-- **The modules of `W_N` with two dominant labels are irreducible** at an irrational level, if the
fundamental modules of the second family satisfy the bound. -/
theorem twoLabelModule_irreducible {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) :
    (twoLabelModule α hα n ν μ).IsIrreducible := by
~~~

Source: [VOA/Modules/ThreePoint.lean](../VOA/Modules/ThreePoint.lean)

~~~lean
/-- The operator `b ↦ ∑_i C(r, i) u₍ᵢ₋ₖ₎b`. -/
def binMode (r k : ℕ) (u : 𝒱) : End ℂ ℬ :=
  ∑ i ∈ range (r + 1), ((r.choose i : ℕ) : ℂ) • mode (P.YM u) (-(k : ℤ) + i)
~~~

Source: [VOA/Modules/ThreePoint.lean](../VOA/Modules/ThreePoint.lean)

~~~lean
/-- **The relations** of a three-point function with the weight `χ`, for one of the two rules and
the homogeneous states of a set `G`. -/
def Rel (G : Set 𝒱) (ρ : (ℕ → ℕ → ℕ) × (ℕ → ℂ)) (χ : 𝒱 → ℂ) (f : ℬ →ₗ[ℂ] ℂ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ u ∈ W.grading s, u ∈ G → ∀ k : ℕ, 1 ≤ k → ∀ b : ℬ,
    f (P.binMode (ρ.1 s k) k u b) = ρ.2 k * χ u * f b
~~~

Source: [VOA/Modules/ThreePoint.lean](../VOA/Modules/ThreePoint.lean)

~~~lean
/-- The rule for a fixed weight at infinity: the exponent `s − 1 + k`, and the factor `1`. -/
def leftRule : (ℕ → ℕ → ℕ) × (ℕ → ℂ) := (fun s k => s - 1 + k, fun _ => 1)
~~~

Source: [VOA/Modules/ThreePoint.lean](../VOA/Modules/ThreePoint.lean)

~~~lean
/-- The rule for a fixed weight at zero: the exponent `s − 1`, and the factor `−(−1)^k`. -/
def rightRule : (ℕ → ℕ → ℕ) × (ℕ → ℂ) := (fun s _ => s - 1, fun k => -(-1) ^ k)
~~~

Source: [VOA/Examples/WNFusion.lean](../VOA/Examples/WNFusion.lean)

~~~lean
/-- **The selection rule at infinity.**  Let `T` be spanned modulo the products `u₍₋ₖ₎b` by at most
`C(N, r)` vectors.  Let `f ≠ 0` be a three-point function on `T` with the highest weight `χ_p` at
zero, on which `L₀` acts at infinity by a scalar.  This scalar is `h(p − e_S)` for a set `S` of `r`
indices, if the highest weights `χ_{p − e_S}` are different. -/
theorem fusion_right (hm : m ≤ n + 2)
    (hp : ∀ S S' : Finset (Fin (n + 2)), S.card = m → S'.card = m →
      (∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, hwChar α hα n (fun a => p a - ind S a) u =
        hwChar α hα n (fun a => p a - ind S' a) u) → S = S')
    {f : T.carrier →ₗ[ℂ] ℂ} (hf : T.toWeakModule.Rel Set.univ rightRule (hwChar α hα n p) f)
    (hf0 : f ≠ 0) {c : ℂ} (hc : ∀ b, f (T.toWeakModule.binMode (leftRule.1 2 1) 1
      (wN α hα n).conformalVector b) = leftRule.2 1 * c * f b) :
    ∃ S : Finset (Fin (n + 2)), S.card = m ∧ confWeight α (fun a => p a - ind S a) = c := by
~~~

**Dictionary.**

* In `WeakIntertwiner` the infinite sums of the Jacobi identity are
  replaced by finite sums over ranges that contain all nonzero terms, as
  in the other statements on modes. No condition on the translation is
  imposed. The part of an intertwining operator of I. Frenkel, Huang and
  Lepowsky between ordinary modules with the exponents in one class
  $s+\mathbb Z$ gives such an operator
  (`WeakIntertwiner.ofIntertwiningOperator`).
* `C1Span G g v` says that the module is graded by `g`, bounded below, and
  that in each degree it is spanned by the vectors `v j` and the products
  $u_{(-k)}b$, with $u\in G$ of positive weight.
* The hypotheses of part 2 are `hκ : ∀ x : ℚ, α + 1 ≠ x`, that $\nu$ is
  dominant, and `hB : ∀ m, 1 ≤ m → m ≤ n + 1 → FundamentalBound α hα n m`,
  from the `variable` line of the section.
* A three-point function is a linear form that satisfies `Rel`: these are
  the relations that the Jacobi identity gives for
  $f(b)=\langle v',b(1)v\rangle$, with a highest weight vector $v$
  (`rightRule`) or a highest weight vector $v'$ for the transposed modes
  (`leftRule`). `Miura.exists_solution` constructs three-point functions
  with the highest weights $\chi_p$ at zero and $\chi_{p-e_S}$ at
  infinity.
* In `fusion_right` the submodule is `T`, the bound consists of
  `hC : T.toWeakModule.C1Span Set.univ g v` and
  `hcard : Nat.card J ≤ (n + 2).choose m`, `h1T` says $1\in T$, and `hq`
  that the momentum of the Fock module is $-\omega_r$ up to a common
  shift; they come from the `variable` lines. `hc` says that $L_0$ acts at
  infinity by $c$, and `ind S` is $e_S$.

**Status.** The hypothesis `hB` of part 2 is proved in the
[statements on reductions](WeylModuleReductionStatements.md), section 5.
Part 3 is a form of the argument of Nahm for the bound by the
dimension modulo the products $u_{(-k)}b$; with zero and infinity
exchanged it is `Miura.fusion_left`.
