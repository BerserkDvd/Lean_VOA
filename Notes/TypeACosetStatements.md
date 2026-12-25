# Headline statements: the coset of V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N) and W_N

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This file documents the headline results on the diagonal coset of
$V^k(\mathfrak{sl}_N)\otimes L_1(\mathfrak{sl}_N)$, the Miura algebra
$W_N$ and the Drinfeld–Sokolov reduction in the format of the
[coset statements](CosetStatements.md): the mathematical statement, the
Lean declarations copied verbatim, and a dictionary between the two. It
accompanies the [literature note](TypeACosetReduction.md).

Each entry has four parts.

* **Mathematics.** The statement in ordinary notation.
* **Lean.** The declarations, quoted verbatim from the named file up to
  the start of the proof. Each quotation is checked against its source.
* **Dictionary.** What each Lean term means and where the Lean statement
  is stronger, weaker or differently phrased.
* **Status.** The comparison with the literature, what is not claimed,
  and where the hypotheses are instantiated. Witness names refer to
  [the non-vacuity probe](../scripts/audit/TypeACosetNonVacuity.lean).

Section numbers follow the literature note. Sections 3 and 4 of the
note describe intermediate steps; their declarations are in the axiom
audit but are not quoted here. Every theorem and definition quoted here
is in the axiom audit and depends on `propext`, `Classical.choice` and
`Quot.sound` only.

## Conventions

* The conventions of the [coset statements](CosetStatements.md) and of
  the [Drinfeld–Sokolov statements](DrinfeldSokolovStatements.md) apply.
  In particular `W.smul a n b` $=a_{(n)}b$, `mode (W.Y a) n` $=a_{(n)}$,
  and `ModeCommutant.commutant W S` is the commutant of $S$ in $W$.
* `FockN L` is the polynomial ring in the variables `X (m, a)`, $m\ge0$,
  `a : Fin L`, which stand for the creation modes
  $x_{m,a}=J^{[a+1]}_{(-m-1)}$ of $L$ free bosons. A polynomial stands
  for the state obtained by applying its monomials to the vacuum.
  `gradingWN L d` is the space of polynomials of weight $d$, where
  `X (m, a)` has weight $m+1$.
* The Lean index is `n = N - 2`. The Lie algebra `slD n` is
  $\mathfrak{sl}_N$ with the trace form; its dual Coxeter number
  `(slD n).h` is $N$ (`DSSln.slD_h`).
* A level is a term `k : TraceLevel n` of the coset statements,
  sections 6–7: a complex number `k.val` with $k+N+1\ne0$ and
  $d(k+N)\notin\{0,N\}$ for every integer $d\ge1$. In the quoted
  declarations of `TypeACosetWAlgebra`, `k` is a variable of this type.
* `universal (slD n) k.val` and `l1Cur n` are the currents of
  $V^k(\mathfrak{sl}_N)$ and of $L_1(\mathfrak{sl}_N)$, `A.tensor B` is
  the diagonal action on the tensor product, and `(A.tensor B).invariants`
  is the space of vectors killed by its nonnegative modes. So
  `((universal (slD n) k.val).tensor (l1Cur n)).invariants` is the coset
  $C^k$ as a subspace.
* Throughout, $\kappa=k+N$,
  $$
   \alpha=-\frac1{\kappa+1},\qquad
   \alpha+1=\frac{\kappa}{\kappa+1},\qquad
   \beta=\frac1{\alpha+1}=1+\frac1\kappa .
  $$

## 1. Vertex operators on the polynomials in free bosons

**Mathematics.** Let $L\ge1$ and $\kappa,\beta\in\mathbb C$ with
$\kappa\beta=1$. Let $J^{[1]},\ldots,J^{[L]}$ act on the polynomials in
the $x_{m,a}$ as free bosons at level $\kappa$: $J^{[a]}_{(-m-1)}$ is
multiplication by $x_{m,a}$, $J^{[a]}_{(m)}=m\kappa\,\partial/\partial
x_{m-1,a}$ for $m\ge1$, and $J^{[a]}_{(0)}=0$. For $q\in\mathbb C^L$ put
$q\cdot x_m=\sum_aq_ax_{m,a}$ and define the modes $V_{q,(j)}$,
$j\in\mathbb Z$, by
$$
 \sum_jV_{q,(j)}P\,z^{-j-1}
 =\exp\Bigl(\beta\sum_{m\ge0}\frac{q\cdot x_m}{m+1}z^{m+1}\Bigr)\,
 P\bigl(x_{m,a}-q_az^{-m-1}\bigr).
$$
Each $V_{q,(j)}P$ is a polynomial. Then:

1. $J^{[a]}_{(m)}V_{q,(j)}P=V_{q,(j)}J^{[a]}_{(m)}P+q_aV_{q,(j+m)}P$
   for every $m\ne0$.
2. With $q\cdot J=\sum_aq_aJ^{[a]}$, the normally ordered product of
   $q\cdot J$ with $V_q$ is $\kappa\,\partial V_q$:
   $$
    \sum_{r\ge0}(q\cdot J)_{(-1-r)}V_{q,(j+r)}P
    +\sum_{r\ge0}V_{q,(j-1-r)}(q\cdot J)_{(r)}P=-\kappa j\,V_{q,(j-1)}P .
   $$

**Lean.**

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- The creation polynomial of the boson with coefficients `q`, at depth `n`. -/
def linX (q : Fin N → ℂ) (n : ℕ) : FockN N := ∑ a, q a • X (n, a)
~~~

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- The coefficient of `z^m` in `exp(β ∑_{n ≥ 0} (q·x_n) z^{n+1}/(n+1))`, by the recursion
`(m + 1) γ_{m+1} = β ∑_{n ≤ m} (q·x_n) γ_{m−n}`. -/
def gam (q : Fin N → ℂ) (β : ℂ) : ℕ → FockN N
  | 0 => 1
  | m + 1 => (((m : ℂ) + 1)⁻¹ * β) •
      ∑ n ∈ Finset.range (m + 1), linX q n * gam q β (m - n)
~~~

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- The coefficients of the exponential, extended by zero to the negative integers. -/
def gamZ (q : Fin N → ℂ) (β : ℂ) (i : ℤ) : FockN N := if 0 ≤ i then gam q β i.toNat else 0
~~~

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- The substitution `X (n, a) ↦ X (n, a) − q_a w^{n+1}`, with values in the polynomials in
`w`. -/
def shiftHom (q : Fin N → ℂ) : FockN N →ₐ[ℂ] Polynomial (FockN N) :=
  MvPolynomial.aeval fun x : ℕ × Fin N =>
    Polynomial.C (X x) - Polynomial.C (MvPolynomial.C (q x.2)) * Polynomial.X ^ (x.1 + 1)
~~~

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- The pairing of a polynomial in `w` with the exponential, at the mode `j`: the coefficient
of `w^d` is multiplied by the coefficient of `z^{d−j−1}`. -/
def resMap (q : Fin N → ℂ) (β : ℂ) (j : ℤ) : Polynomial (FockN N) →ₗ[ℂ] FockN N :=
  Polynomial.lsum fun d => LinearMap.mulLeft ℂ (gamZ q β ((d : ℤ) - j - 1))
~~~

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- **The mode `j` of the vertex operator** of charge `q`, at the parameter `β`. -/
def vop (q : Fin N → ℂ) (β : ℂ) (j : ℤ) : Module.End ℂ (FockN N) :=
  resMap q β j ∘ₗ (shiftHom q).toLinearMap
~~~

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- The boson with coefficients `q`: its modes. -/
def oscQ (κ : ℂ) (q : Fin N → ℂ) (m : ℤ) : Module.End ℂ (FockN N) := ∑ a, q a • oscN N κ a m
~~~

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- **The commutators with the modes of the bosons**: for `m ≠ 0`,
`φ_a(m) V₍ⱼ₎ = V₍ⱼ₎ φ_a(m) + q_a V₍ⱼ₊ₘ₎`, when `κ β = 1`. -/
theorem oscN_vop {κ β : ℂ} (hκ : κ * β = 1) (q : Fin N → ℂ) (a : Fin N) {m : ℤ} (hm : m ≠ 0)
    (j : ℤ) (p : FockN N) :
    oscN N κ a m (vop q β j p) = vop q β j (oscN N κ a m p) + q a • vop q β (j + m) p := by
~~~

Source: [VOA/Examples/HeisenbergNVertexOperator.lean](../VOA/Examples/HeisenbergNVertexOperator.lean)

~~~lean
/-- **The normally ordered product of the boson `q·φ` with the vertex operator is `κ` times
its derivative**: for `κ β = 1` and sums over ranges that contain the nonzero terms,

  `∑_r (q·φ)(−1−r) V₍ⱼ₊ᵣ₎ p + ∑_r V₍ⱼ₋₁₋ᵣ₎ (q·φ)(r) p = −κ j V₍ⱼ₋₁₎ p`. -/
theorem vop_nprod {κ β : ℂ} (hκ : κ * β = 1) (q : Fin N → ℂ) (p : FockN N) :
    ∃ B : ℕ, ∀ (j : ℤ) (K L : ℕ), B + j.natAbs ≤ K → B ≤ L →
      ∑ r ∈ Finset.range K, oscQ κ q (-1 - r) (vop q β (j + r) p)
        + ∑ r ∈ Finset.range L, vop q β (j - 1 - r) (oscQ κ q r p)
        = (-(κ * j)) • vop q β (j - 1) p := by
~~~

**Dictionary.**

* `oscN L κ a m` is LeanVOA's mode $J^{[a+1]}_{(m)}$ of the bosons at
  level $\kappa$ on `FockN L`, as described above, and `oscQ κ q m` is
  $(q\cdot J)_{(m)}$.
* `linX q m` is $q\cdot x_m$. `gam q β m` is the coefficient of $z^m$ in
  the exponential, defined by the recursion of its docstring, which
  determines it; `gamZ` extends it by zero to negative $m$.
* `shiftHom q` is the substitution $x_{m,a}\mapsto x_{m,a}-q_aw^{m+1}$,
  with values in the polynomials in $w=z^{-1}$, and `resMap q β j`
  multiplies the coefficient of $w^d$ by that of $z^{d-j-1}$ in the
  exponential and sums over $d$. So `vop q β j P` is the coefficient
  of $z^{-j-1}$ in the displayed series, that is $V_{q,(j)}P$.
* `oscN_vop` and `vop_nprod` take `hκ : κ * β = 1`. In `oscN_vop` the
  mode is restricted to `m ≠ 0`, since `oscN` is zero for `m = 0`.
* In `vop_nprod` the sums run over ranges `Finset.range K` and
  `Finset.range L`, and the statement holds as soon as `K` and `L` exceed
  a bound `B` that depends on `p` (and `K` also exceeds $|j|$ plus that
  bound). Beyond it, the terms are zero.

**Status.** These are the vertex operators of Frenkel and Kac, which
Feigin and Frenkel use as screening operators
([note, section 1](TypeACosetReduction.md)). Here they are defined on
the polynomials, without a lattice vertex algebra or a Fock module of
nonzero charge. Only the two properties displayed are proved: nothing
is claimed about products of two vertex operators. The hypotheses are
`κ * β = 1` and `m ≠ 0`, which hold for every $\kappa\ne0$.

## 2. W_N and the screening operators

**Mathematics.** Let $N\ge2$ and $\alpha\in\mathbb C$ with
$\alpha+1\ne0$, and let $W_N$ be the algebra of the
[Drinfeld–Sokolov statements](DrinfeldSokolovStatements.md), section 1,
for $N$ bosons at level $\alpha+1$, as a space of polynomials in the
$x_{m,a}$. For $\beta\in\mathbb C$ and $1\le b\le N-1$ let
$S^\beta_b=V_{e_b-e_{b+1},(0)}$ be the zero mode of the vertex operator
of section 1 at the parameter $\beta$, with the charge $1$ on $J^{[b]}$
and $-1$ on $J^{[b+1]}$. For $d\ge0$ let
$K_\beta(d)$ be the space of polynomials $P$ of weight $d$ such that
$\sum_a\partial P/\partial x_{m,a}=0$ for every $m\ge0$ and
$S^\beta_bP=0$ for every $b$. Then:

1. $S^\beta_b$ kills $W_N$ for $\beta=1/(\alpha+1)$ and every $b$.
2. Let $E_N$ be the set of $\beta$ such that
   $\dim K_\beta(d)>\dim K_1(d)$ for some $d$. Then $E_N$ is countable
   and $1\notin E_N$. For each $D$, the set of $\beta$ with
   $\dim K_\beta(d)>\dim K_1(d)$ for some $d\le D$ is finite.
3. If $1/(\alpha+1)\notin E_N$, then for every $d$ the space
   $K_{1/(\alpha+1)}(d)$ is the space of states of weight $d$ of $W_N$,
   and its dimension is the number of ordered monomials of weight $d$ in
   the creation modes of $N-1$ fields of weights $2,\ldots,N$.

**Lean.**

Source: [VOA/Examples/LevelOneScreening.lean](../VOA/Examples/LevelOneScreening.lean)

~~~lean
/-- The charge of the root `(r, s)` of `𝔰𝔩_N` on the bosons: `1` on the boson `N − 1 − r` and
`−1` on the boson `N − 1 − s`. -/
noncomputable def pairCharge (r s : Fin N) (a : Fin N) : ℂ :=
  (if a = Fin.rev r then 1 else 0) - (if a = Fin.rev s then 1 else 0)
~~~

Source: [VOA/Examples/LevelOneScreening.lean](../VOA/Examples/LevelOneScreening.lean)

~~~lean
/-- **The kernel of the screening operators in weight `d`**: the polynomials of weight `d`,
killed by the derivatives along the sum of the bosons and by the zero modes of the vertex
operators of the simple roots at the parameter `β`. -/
noncomputable def screeningKernel (N : ℕ) (β : ℂ) (d : ℕ) : Submodule ℂ (FockN N) where
  carrier := {P | P ∈ gradingWN N d ∧ (∀ m, Miura.sumDerivN N m P = 0) ∧
    ∀ i i' : Fin N, i'.val = i.val + 1 → vop (pairCharge i' i) β 0 P = 0}
~~~

Source: [VOA/Examples/DSSlnScreening.lean](../VOA/Examples/DSSlnScreening.lean)

~~~lean
/-- The charges of the ghost `c^{i,i'}` under the images of the diagonal hatted currents: one
on the boson of `i'`, minus one on the boson of `i`. -/
def scrCharge (i i' : Fin N) (a : Fin N) : ℂ := theta i' a - theta i a
~~~

Source: [VOA/Examples/MiuraScreeningKernel.lean](../VOA/Examples/MiuraScreeningKernel.lean)

~~~lean
/-- The charges of the ghost of a root under the diagonal hatted currents are the charges of
the opposite root on the bosons. -/
theorem scrCharge_eq_pairCharge (i i' : Fin N) : scrCharge i i' = pairCharge i' i := by
~~~

Source: [VOA/Examples/MiuraScreening.lean](../VOA/Examples/MiuraScreening.lean)

~~~lean
/-- **The Miura algebra `W_N` lies in the joint kernel of the screening operators**, for every
`N = n + 2` and every `α ≠ −1`: the zero mode of the vertex operator of the charge of a simple
root, at `β = 1/(α + 1)`, kills every state of `W_N`. -/
theorem vop_wAlgebra_eq_zero (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) {i i' : Fin (n + 2)}
    (hi : i'.val = i.val + 1)
    (x : ModeCommutant.commutant (Miura.algebra α hα (n + 2)) {Miura.genS α hα (n + 2) 1}) :
    vop (scrCharge i i') (α + 1)⁻¹ 0
      ((x : (Miura.subalgebra α hα (n + 2)).carrier) : FockN (n + 2)) = 0 := by
~~~

Source: [VOA/Examples/MiuraScreeningKernel.lean](../VOA/Examples/MiuraScreeningKernel.lean)

~~~lean
/-- **The states of `W_N` as polynomials in the bosons.** -/
noncomputable def wSubmodule (α : ℂ) (hα : α + 1 ≠ 0) (N : ℕ) : Submodule ℂ (FockN N) :=
  (ModeCommutant.commutant (Miura.algebra α hα N) {Miura.genS α hα N 1}).map
    (Miura.subalgebra α hα N).carrier.subtype
~~~

Source: [VOA/Examples/ScreeningKernelGeneric.lean](../VOA/Examples/ScreeningKernelGeneric.lean)

~~~lean
/-- **The exceptional parameters**: the `β` at which, in some weight, the kernel of the
screening operators of `𝔰𝔩_N` is larger than at `β = 1`. -/
def exceptional (N : ℕ) : Set ℂ :=
  ⋃ d : ℕ, {β : ℂ | Module.finrank ℂ (screeningKernel N 1 d) <
    Module.finrank ℂ (screeningKernel N β d)}
~~~

Source: [VOA/Examples/ScreeningKernelGeneric.lean](../VOA/Examples/ScreeningKernelGeneric.lean)

~~~lean
/-- **The exceptional parameters are countably many.** -/
theorem exceptional_countable (N : ℕ) : (exceptional N).Countable :=
~~~

Source: [VOA/Examples/ScreeningKernelGeneric.lean](../VOA/Examples/ScreeningKernelGeneric.lean)

~~~lean
theorem one_notMem_exceptional (N : ℕ) : (1 : ℂ) ∉ exceptional N := by
~~~

Source: [VOA/Examples/ScreeningKernelGeneric.lean](../VOA/Examples/ScreeningKernelGeneric.lean)

~~~lean
/-- **The parameters exceptional in the weight `d`**: the `β` at which the kernel of the
screening operators in the weight `d` is larger than at `β = 1`. -/
def exceptionalAt (N d : ℕ) : Set ℂ :=
  {β : ℂ | Module.finrank ℂ (screeningKernel N 1 d) < Module.finrank ℂ (screeningKernel N β d)}
~~~

Source: [VOA/Examples/ScreeningKernelGeneric.lean](../VOA/Examples/ScreeningKernelGeneric.lean)

~~~lean
/-- **The parameters exceptional in some weight `d ≤ D`.** -/
def exceptionalUpTo (N D : ℕ) : Set ℂ := ⋃ d ∈ Finset.range (D + 1), exceptionalAt N d
~~~

Source: [VOA/Examples/ScreeningKernelGeneric.lean](../VOA/Examples/ScreeningKernelGeneric.lean)

~~~lean
/-- **The parameters exceptional in the weights up to `D` are finitely many.** -/
theorem exceptionalUpTo_finite (N D : ℕ) : (exceptionalUpTo N D).Finite :=
~~~

Source: [VOA/Examples/MiuraScreeningKernel.lean](../VOA/Examples/MiuraScreeningKernel.lean)

~~~lean
/-- **`W_N` is the kernel of the screening operators**, in each conformal weight: for
`N = n + 2`, `α ≠ −1` and `β = 1/(α + 1)` not exceptional, the polynomials of weight `d`
without the sum of the bosons that are killed by the screening operators are the states of
weight `d` of `W_N`. -/
theorem screeningKernel_eq_wSubmodule (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ)
    (hβ : (α + 1)⁻¹ ∉ exceptional (n + 2)) (d : ℕ) :
    screeningKernel (n + 2) (α + 1)⁻¹ d =
      wSubmodule α hα (n + 2) ⊓ gradingWN (n + 2) d := by
~~~

Source: [VOA/Examples/MiuraScreeningKernel.lean](../VOA/Examples/MiuraScreeningKernel.lean)

~~~lean
/-- **The dimension of the kernel of the screening operators** in the weight `d`, at a
parameter that is not exceptional: the number of ordered monomials of weight `d` in the
creation modes of `N − 1` fields of weights `2, …, N`. -/
theorem finrank_screeningKernel_eq_card (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ)
    (hβ : (α + 1)⁻¹ ∉ exceptional (n + 2)) (d : ℕ) :
    Module.finrank ℂ (screeningKernel (n + 2) (α + 1)⁻¹ d) = Nat.card (TraceParts n d) := by
~~~

**Dictionary.**

* `pairCharge r s` is $1$ on the boson `Fin.rev r` $=N-1-r$ and $-1$ on
  the boson `Fin.rev s`. For `i'.val = i.val + 1` it is the charge
  $e_b-e_{b+1}$ of the text with $b=N-1-i$, so the pairs `(i', i)`
  give the $N-1$ operators $S^\beta_b$.
* `screeningKernel N β d` is $K_\beta(d)$. `Miura.sumDerivN N m` is
  $\sum_a\partial/\partial x_{m,a}$; the polynomials it kills for every
  $m$ are those that commute with the sum of the bosons $W^{(1)}$.
* `scrCharge i i'` is the same charge, written with the coefficients
  `theta` of the Miura images of the diagonal hatted currents of the
  Drinfeld–Sokolov complex; `scrCharge_eq_pairCharge` identifies the
  two.
* `wSubmodule α hα N` is $W_N$ as a space of polynomials: the image of
  `ModeCommutant.commutant (Miura.algebra α hα N) {Miura.genS α hα N 1}`,
  the carrier of `Miura.wAlgebra`, under the inclusion of the Miura
  algebra in `FockN N`.
* `exceptional N` is $E_N$. `exceptionalAt N d` is the set of $\beta$
  with $\dim K_\beta(d)>\dim K_1(d)$, and `exceptionalUpTo N D` the
  union of these sets over $d\le D$, which is finite.
* The parameter of the screening operators is written `(α + 1)⁻¹`. The
  statements are for $N=n+2$. `TraceParts n d` is the index set of the
  ordered monomials, as in the coset statements, sections 6–7.

**Status.** That the image of the Miura map is the joint kernel of the
screening operators at a generic level is due to Feigin and Frenkel;
Arakawa, Creutzig and Linshaw prove it for levels that are not rational
([note, section 2](TypeACosetReduction.md)). Here part 1 holds for every
$\alpha\ne-1$. Part 3 holds outside the countable set $E_N$, which is
**not** made explicit. No irrational parameter lies in it
([WeylModuleReduction](WeylModuleReduction.md), section 2); of the
rational ones only $1$ is shown to lie outside it. The hypothesis of
part 3 holds at $\alpha=0$; witness `screening_level_one`.

## 5. The map from the coset to the bosons

**Mathematics.** Let $N\ge2$ and let $k$ be a level. Let $C^k$ be the
coset of $V^k(\mathfrak{sl}_N)\otimes L_1(\mathfrak{sl}_N)$ by the
diagonal currents, the vertex operator algebra of the
[coset statements](CosetStatements.md), sections 6–7. There is a linear
map $w$ from $C^k$ to the polynomials in $N$ bosons such that:

1. $w(\mathbf 1)=1$;
2. $w(u_{(m)}v)=w(u)_{(m)}w(v)$ for all $u,v\in C^k$ and $m\in\mathbb Z$,
   where the product on the right is that of the bosons at level
   $\alpha+1$;
3. if $u\in C^k$ has weight $d$, then $w(u)\in K_\beta(d)$.

**Lean.**

Source: [VOA/Examples/TypeACosetComplex.lean](../VOA/Examples/TypeACosetComplex.lean)

~~~lean
/-- The currents of `L₁(𝔰𝔩_N)`. -/
def l1Cur : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 (l1VOA n).vacuum :=
  simple (slD n) 1 (levelOne_shift (Fin (n + 2)))
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The parameter of the Miura algebra of the coset**: `α = −1/(k + N + 1)`. -/
def cosetAlpha : ℂ := -(k.val + ((n + 2 : ℕ) : ℂ) + 1)⁻¹
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- The parameter of the screening operators: `1/(α + 1) = 1 + 1/(k + N)`. -/
theorem cosetAlpha_inv :
    (cosetAlpha k + 1)⁻¹ = 1 + (k.val + ((n + 2 : ℕ) : ℂ))⁻¹ := by
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`** as a vertex operator algebra:
`(universalFactor k).algebra`. -/
def cosetVOA :
    VertexOperatorAlgebra ((universal (slD n) k.val).tensor (l1Cur n)).invariants :=
  (universalFactor k).algebra
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The polynomial of a vector of the coset**, in the bosons at level
`α + 1 = (k + N)/(k + N + 1)`. -/
def cosetW : ((universal (slD n) k.val).tensor (l1Cur n)).invariants →ₗ[ℂ] FockN (n + 2) :=
  cosetPhi n k.val (traceLevel_shift k) (traceLevel_shift_one k)
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- The polynomial of the vacuum is `1`. -/
theorem cosetW_vacuum : cosetW k (cosetVOA k).vacuum = 1 :=
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The polynomial of a product is the product of the polynomials.** -/
theorem cosetW_smul (u : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ)
    (v : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) :
    cosetW k ((cosetVOA k).smul u m v) =
      mode ((FV (cosetAlpha k) (cosetAlpha_ne k) (n + 2)).Y (cosetW k u)) m (cosetW k v) :=
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The polynomial of a vector of weight `d` lies in the kernel of the screening operators in
weight `d`.** -/
theorem cosetW_mem_screeningKernel {d : ℕ}
    {u : ((universal (slD n) k.val).tensor (l1Cur n)).invariants}
    (hu : u ∈ (cosetVOA k).grading d) :
    cosetW k u ∈ screeningKernel (n + 2) (cosetAlpha k + 1)⁻¹ d :=
~~~

**Dictionary.**

* `l1Cur n` are the currents of LeanVOA's simple affine vertex
  operator algebra `simpleVOA (slD n) 1 _`, that is $L_1(\mathfrak{sl}_N)$.
* `cosetAlpha k` is $\alpha$, and `cosetAlpha_inv` says that
  $1/(\alpha+1)=1+1/\kappa=\beta$.
* `cosetVOA k` is LeanVOA's `(universalFactor k).algebra`, the coset
  $C^k$ with its vacuum, products, grading and conformal vector.
* `cosetW k` is $w$. It is `cosetPhi` of `TypeACosetRelative`: for
  $u\in C^k$, the vector $u$ tensored with the vacuum of the charged
  fermions is closed for the differential of the complex of the tensor
  product at the zero character, its Miura image is
  $P(\varphi')(1\otimes\mathbf 1)$ for a unique polynomial $P$ without
  the sum of the bosons, with $\varphi'$ the relative bosons of the
  [note, section 4](TypeACosetReduction.md), and `cosetW k u` is $P$.
* `FV α hα N` is the vertex algebra of $N$ bosons at level $\alpha+1$,
  the ambient algebra of `Miura.algebra`. So
  `mode ((FV …).Y p) m q` is the product $p_{(m)}q$ of the bosons.
* `cosetW_smul` holds for every `m : ℤ`.

**Status.** This is the map $\psi_k$ of Arakawa, Creutzig and Linshaw,
with the Miura map of the Drinfeld–Sokolov complex in place of the
Wakimoto realization ([note, section 5](TypeACosetReduction.md)). It is
not claimed here to be injective; see section 6. The hypotheses are
those of `TraceLevel`; witnesses `coset_generic` and
`coset_reduction_generic` use it at a level of `TraceLevel n` for every
$N\ge2$.

## 6. The coset is W_N

**Mathematics.** In the setting of section 5, consider the hypotheses

* (H1) $w$ is injective on the vectors of $C^k$ of weight at most $N$;
* (H2) $1+1/(k+N)\notin E_{N,\le N}$, the finite set of $\beta$ with
  $\dim K_\beta(d)>\dim K_1(d)$ for some $d\le N$.

1. Under (H1) and (H2), $w$ is a linear isomorphism of $C^k$ onto $W_N$
   at the parameter $\alpha$. It preserves the vacuum, all the products,
   the conformal weights and the conformal vector.
2. (H1) holds if $C^k$ is simple. It also holds if $k+N+1$ is not a
   rational number $\le0$ and, in every weight $d\le N$, the ordered
   monomials in the trace fields form a basis of $C^k_d$ that the vacuum
   projection maps bijectively onto the singlets of weight $d$ of
   $L_1(\mathfrak{sl}_N)$. This basis exists for every $d\le N$ unless
   $k$ is one of finitely many levels.
3. The levels $k$ that violate (H2) are finitely many.
4. Hence the conclusion of part 1 holds at every level $k$ with
   $k+N+1\notin\mathbb Q_{\le0}$, outside two finite sets of levels. In
   particular it holds at every level with $\operatorname{Re}(k+N+1)>0$
   outside the two sets, and at every level that is not rational
   outside the second set.
5. Let $\ell\in\mathbb C$ with $(\ell+N)(k+N+1)=k+N$, so that
   $\alpha=\ell+N-1$. Under (H1) and (H2) there is a linear isomorphism
   from $C^k$ onto the principal Drinfeld–Sokolov reduction of
   $V^\ell(\mathfrak{sl}_N)$ of the
   [Drinfeld–Sokolov statements](DrinfeldSokolovStatements.md),
   section 2, that preserves the vacuum and all the products.

**Lean.**

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The map is injective on the vectors of weight at most `N`.**  This is the hypothesis of
the theorem; it holds when the coset is simple (`lowInjective_of_simple`), and at the levels
without resonance where the trace fields give a basis in the weights up to `N`
(`lowInjective_of_complete`). -/
def LowInjective : Prop :=
  ∀ d : ℕ, d ≤ n + 2 → ∀ u : ((universal (slD n) k.val).tensor (l1Cur n)).invariants,
    u ∈ (cosetVOA k).grading d → cosetW k u = 0 → u = 0
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is `W_N`**: the linear isomorphism from the coset onto
the commutant of `W^(1)` in the Miura algebra at `α = −1/(k + N + 1)`, when the map to the
bosons is injective in the weights up to `N` and the parameter of the screening operators is not
exceptional in these weights. -/
def cosetEquivW (hinj : LowInjective k)
    (hβ : (cosetAlpha k + 1)⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2)) :
    ((universal (slD n) k.val).tensor (l1Cur n)).invariants ≃ₗ[ℂ]
    ModeCommutant.commutant (Miura.algebra (cosetAlpha k) (cosetAlpha_ne k) (n + 2))
      {Miura.genS (cosetAlpha k) (cosetAlpha_ne k) (n + 2) 1} :=
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- The isomorphism is the polynomial of a vector of the coset. -/
theorem coe_cosetEquivW (hinj : LowInjective k)
    (hβ : (cosetAlpha k + 1)⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2))
    (u : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) :
    ((cosetEquivW k hinj hβ u :
      (Miura.subalgebra (cosetAlpha k) (cosetAlpha_ne k) (n + 2)).carrier) : FockN (n + 2)) =
        cosetW k u := rfl
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Miura algebra `W_N`**, `N = n + 2`,
at `α = −1/(k + N + 1)`: when the map to the bosons is injective in the weights up to `N` and
`1 + 1/(k + N)` is not an exceptional parameter of the screening operators in these weights,
there is a linear isomorphism from the coset onto the commutant of `W^(1)` in the Miura algebra
that preserves the vacuum, all the products, the conformal weights and the conformal vector.
The parameter `α` is given with a proof of `α (k + N + 1) = −1`. -/
theorem exists_cosetEquivW (hinj : LowInjective k)
    (hβ : 1 + (k.val + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2))
    (α : ℂ) (hα : α + 1 ≠ 0) (h : α * (k.val + ((n + 2 : ℕ) : ℂ) + 1) = -1) :
    ∃ e : ((universal (slD n) k.val).tensor (l1Cur n)).invariants ≃ₗ[ℂ]
        ModeCommutant.commutant (Miura.algebra α hα (n + 2)) {Miura.genS α hα (n + 2) 1},
      e (cosetVOA k).vacuum = (Miura.wAlgebra α hα (n + 2) (by omega)).vacuum ∧
      (∀ u m v, e ((cosetVOA k).smul u m v) =
        (Miura.wAlgebra α hα (n + 2) (by omega)).smul (e u) m (e v)) ∧
      (∀ (j : ℤ) u, u ∈ (cosetVOA k).grading j →
        e u ∈ (Miura.wAlgebra α hα (n + 2) (by omega)).grading j) ∧
      e (cosetVOA k).conformalVector =
        (Miura.wAlgebra α hα (n + 2) (by omega)).conformalVector := by
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
theorem lowInjective_of_simple (hs : (cosetVOA k).IsSimple) : LowInjective k :=
~~~

Source: [VOA/Examples/MatrixEnergyNonresonant.lean](../VOA/Examples/MatrixEnergyNonresonant.lean)

~~~lean
/-- **The levels without resonance**: `−2 z m` is not a natural number for any natural number
`m ≥ 1`; that is, `z` is not a rational number `≤ 0`.  Here `z` is the shifted level. -/
def Nonresonant (z : ℂ) : Prop := ∀ m : ℕ, 0 < m → ∀ p : ℕ, -(2 * z * (m : ℂ)) ≠ (p : ℂ)
~~~

Source: [VOA/Examples/MatrixEnergyNonresonant.lean](../VOA/Examples/MatrixEnergyNonresonant.lean)

~~~lean
/-- A level whose shift has positive real part has no resonance. -/
theorem nonresonant_of_re_pos {z : ℂ} (hz : 0 < z.re) : Nonresonant z := by
~~~

Source: [VOA/Examples/MatrixEnergyNonresonant.lean](../VOA/Examples/MatrixEnergyNonresonant.lean)

~~~lean
/-- A level whose shift is not rational has no resonance. -/
theorem nonresonant_of_nonrational {z : ℂ} (hz : ∀ a : ℚ, z ≠ a) : Nonresonant z := by
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The map is injective in the weights up to `N`** at a level without resonance where the
trace fields give a basis that projects isomorphically in these weights. -/
theorem lowInjective_of_complete
    (hp : Nonresonant (k.val + 1 + (Fintype.card (Fin (n + 2)) : ℂ)))
    (hc : ∀ d : ℕ, d ≤ n + 2 → (universalFactor k).Complete d) : LowInjective k :=
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The levels at which the basis of the trace fields is not established in some weight up to
`N`**: the resonances of `Examples.HorizontalProjection` in these weights. -/
def lowResonances (n : ℕ) : Set ℂ :=
  ⋃ d ∈ Finset.range (n + 3), resonances (data (Fin (n + 2)))
    (simpleVOA (data (Fin (n + 2))) 1 (levelOne_shift (Fin (n + 2))))
    (simple (data (Fin (n + 2))) 1 (levelOne_shift (Fin (n + 2)))) d
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- These levels are finitely many. -/
theorem lowResonances_finite (n : ℕ) : (lowResonances n).Finite :=
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The levels excluded by the exceptional parameters are finitely many.** -/
theorem exceptionalLevels_finite (n : ℕ) :
    {z : ℂ | 1 + (z + ((n + 2 : ℕ) : ℂ))⁻¹ ∈ exceptionalUpTo (n + 2) (n + 2)}.Finite :=
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Miura algebra `W_N`**, at every level
`k` such that `k + N + 1` is not a rational number `≤ 0`, outside two finite sets of levels: the
resonances in the weights up to `N` (`lowResonances_finite`), and the levels for which
`1 + 1/(k + N)` is a parameter of the screening operators exceptional in the weights up to `N`
(`exceptionalLevels_finite`).  The theorem does not assume that the coset is simple. -/
theorem exists_cosetEquivW_of_nonresonant
    (hp : Nonresonant (k.val + 1 + (Fintype.card (Fin (n + 2)) : ℂ)))
    (hr : k.val ∉ lowResonances n)
    (hβ : 1 + (k.val + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2))
    (α : ℂ) (hα : α + 1 ≠ 0) (h : α * (k.val + ((n + 2 : ℕ) : ℂ) + 1) = -1) :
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

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Miura algebra `W_N`**, at every level
`k` with the real part of `k + N + 1` positive, outside the two finite sets of
`exists_cosetEquivW_of_nonresonant`: in particular at all the positive integral levels but
finitely many. -/
theorem exists_cosetEquivW_of_re_pos
    (hp : 0 < (k.val + 1 + (Fintype.card (Fin (n + 2)) : ℂ)).re)
    (hr : k.val ∉ lowResonances n)
    (hβ : 1 + (k.val + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2))
    (α : ℂ) (hα : α + 1 ≠ 0) (h : α * (k.val + ((n + 2 : ℕ) : ℂ) + 1) = -1) :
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

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Miura algebra `W_N`**, at every level
`k` that is not rational, except those for which `1 + 1/(k + N)` is one of the finitely many
parameters of the screening operators exceptional in the weights up to `N`.  Every complex
number that is not rational is a level of `TraceLevel n` (`TraceFactor.nonrational_basis`). -/
theorem exists_cosetEquivW_of_nonrational (hz : ∀ a : ℚ, k.val ≠ a)
    (hβ : 1 + (k.val + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2))
    (α : ℂ) (hα : α + 1 ≠ 0) (h : α * (k.val + ((n + 2 : ℕ) : ℂ) + 1) = -1) :
    ∃ e : ((universal (slD n) k.val).tensor (l1Cur n)).invariants ≃ₗ[ℂ]
        ModeCommutant.commutant (Miura.algebra α hα (n + 2)) {Miura.genS α hα (n + 2) 1},
      e (cosetVOA k).vacuum = (Miura.wAlgebra α hα (n + 2) (by omega)).vacuum ∧
      (∀ u m v, e ((cosetVOA k).smul u m v) =
        (Miura.wAlgebra α hα (n + 2) (by omega)).smul (e u) m (e v)) ∧
      (∀ (j : ℤ) u, u ∈ (cosetVOA k).grading j →
        e u ∈ (Miura.wAlgebra α hα (n + 2) (by omega)).grading j) ∧
      e (cosetVOA k).conformalVector =
        (Miura.wAlgebra α hα (n + 2) (by omega)).conformalVector := by
~~~

Source: [VOA/Examples/TypeACosetWAlgebra.lean](../VOA/Examples/TypeACosetWAlgebra.lean)

~~~lean
/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Drinfeld–Sokolov reduction of
`V^ℓ(𝔰𝔩_N)`**, `N = n + 2`, at the level `ℓ` with `(ℓ + N)(k + N + 1) = k + N`, given with a
proof of `ℓ + N ≠ 0`: under the hypotheses of `exists_cosetEquivW` there is a linear isomorphism
from the coset onto the cohomology of the complex of `Examples.DSSlnAffine` that preserves the
vacuum and all the products.  Both are the Miura algebra `W_N` at
`α = ℓ + N − 1 = −1/(k + N + 1)`. -/
theorem exists_cosetEquivDS (hinj : LowInjective k)
    (hβ : 1 + (k.val + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2))
    (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)
    (h : (ℓ + ((n + 2 : ℕ) : ℂ)) * (k.val + ((n + 2 : ℕ) : ℂ) + 1) =
      k.val + ((n + 2 : ℕ) : ℂ)) :
    ∃ e : ((universal (slD n) k.val).tensor (l1Cur n)).invariants ≃ₗ[ℂ]
        (dsDifferential n ℓ hℓ).Coh,
      e (cosetVOA k).vacuum = (dsDifferential n ℓ hℓ).vacuum ∧
      ∀ u m v, e ((cosetVOA k).smul u m v) = (dsDifferential n ℓ hℓ).smul (e u) m (e v) :=
~~~

**Dictionary.**

* `LowInjective k` is (H1), with the weights $d\le N$ written
  `d ≤ n + 2`. (H2) is the hypothesis
  `1 + (k.val + ((n + 2 : ℕ) : ℂ))⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2)`.
* `cosetEquivW k hinj hβ` is the isomorphism of part 1, onto the carrier
  of `Miura.wAlgebra` at `cosetAlpha k`. Its hypothesis `hβ` is (H2)
  with the parameter written `(cosetAlpha k + 1)⁻¹`, which equals
  $1+1/\kappa$ by `cosetAlpha_inv`. By `coe_cosetEquivW` it is
  `cosetW k` followed by the inclusions.
* `exists_cosetEquivW` states part 1 for any parameter `α` given with a
  proof of `α * (k + N + 1) = -1`, so that it can be applied without
  rewriting the parameter. Its four clauses are the vacuum, the products
  for every `m : ℤ`, the grading for every `j : ℤ`, and the conformal
  vector; on the right they are those of `Miura.wAlgebra`, that is of
  $W_N$ as in the Drinfeld–Sokolov statements, section 1.
* `Nonresonant z` says that $-2zm$ is not a natural number for any
  natural number $m\ge1$, that is, $z\notin\mathbb Q_{\le0}$. It is
  applied to $z=k+1+N$, written with `Fintype.card (Fin (n + 2))` as in
  LeanVOA's `simple_coset`.
* `(universalFactor k).Complete d` is LeanVOA's condition of part 2 in
  the weight $d$: the ordered monomials in the trace fields form a
  basis, for every ordering, and the vacuum projection is a bijection
  onto the singlets. `lowResonances n` is the union over $d\le N$ of
  LeanVOA's `resonances` of `HorizontalProjection` for the level-one
  factor: outside it, `Complete d` holds for every $d\le N$
  (`DSSln.complete_of_notMem_lowResonances`).
* `exceptionalLevels_finite` is part 3: the complex numbers $z$ with
  $1+1/(z+N)\in E_{N,\le N}$ form a finite set.
* `exists_cosetEquivW_of_nonresonant` takes the hypotheses `hp`
  ($k+N+1\notin\mathbb Q_{\le0}$), `hr` ($k$ outside the first finite
  set) and `hβ` ($k$ outside the second). `exists_cosetEquivW_of_re_pos`
  replaces `hp` by $\operatorname{Re}(k+N+1)>0$, and
  `exists_cosetEquivW_of_nonrational` replaces `hp` and `hr` by
  "`k.val` is not rational"; every complex number that is not rational
  is the value of a level (LeanVOA's `TraceFactor.nonrational_basis`).
  The variants `exists_cosetEquivW_of_arithmetic`, with the explicit
  condition $2q(k+N)\notin\mathbb N$ for $q=1,\ldots,N$ in place of
  `hr`, and `exists_universalFactor_equivW`, the statement for
  `(universalFactor k).algebra`, are not quoted.
* In `exists_cosetEquivDS`, `dsDifferential n ℓ hℓ` is the complex of
  the Drinfeld–Sokolov statements, section 2, and `Coh`, `vacuum` and
  `smul` are its cohomology with the vacuum and the products. The
  hypothesis `hℓ : ℓ + (slD n).h ≠ 0`, that is $\ell+N\ne0$, follows
  from the relation and $k+N\ne0$; it is an argument because
  `dsDifferential` takes it.

**Status.** For simply laced $\mathfrak g$ and
$k+h^\vee\notin\mathbb Q_{\le0}$, Arakawa, Creutzig and Linshaw prove
that the universal coset is isomorphic to $W^\ell(\mathfrak g)$ (Main
Theorem 2, conjectured by B. Feigin;
[note, section 6](TypeACosetReduction.md)). Here
$\mathfrak g=\mathfrak{sl}_N$. The ranges of levels differ in both
directions: the Lean theorems apply at all but finitely many of the
levels with $k+N$ a rational number in $(-1,0)$, which their theorem
excludes, while they exclude the levels $k+N=N/d$, $d\ge1$, of
`TraceLevel` and two finite sets of levels that are **not** made explicit.
The theorems hold at every irrational level
([CosetModulesStatements](CosetModulesStatements.md), section 1).
None of the theorems assumes that $C^k$ is simple. Nothing is claimed
about the simple quotient or about other Lie algebras, and the
isomorphism is not claimed to be unique. Modules are treated in the
[statements on modules](CosetModulesStatements.md). Witnesses:
`coset_generic`, which is `exists_cosetEquivW_of_nonrational` at a
level that is not rational and lies outside the finite set of part 3,
for every $N\ge2$; and `coset_reduction_generic`, which is
`exists_cosetEquivDS` at the same level, with (H1) from
`lowInjective_of_complete`. The level is chosen by a cardinality
argument, so neither witness names a specific level.
