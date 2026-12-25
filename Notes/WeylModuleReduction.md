# Drinfeld–Sokolov reductions of Weyl modules of affine 𝔰𝔩_N

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This guide pairs the main Lean declarations with their mathematical
antecedents. **Reference** identifies earlier results or methods.
**Proof in Lean** describes the argument implemented here. The
comparisons identify specific proof steps for further review. They
make no claim of priority.

Throughout, $N=n+2\ge2$, $\ell$ is a level with $\ell+N\ne0$,
$\kappa=\ell+N$ and $\alpha=\kappa-1$, so that the principal
Drinfeld–Sokolov reduction of $V^\ell(\mathfrak{sl}_N)$ is $W_N$ at the
parameter $\alpha$ ([DrinfeldSokolovReduction](DrinfeldSokolovReduction.md)).
The Fock modules $F_p$ of $W_N$, its modules $T_\nu$ defined by shifted
screening operators and $T_{\nu,\nu'}$ with two labels are those of
[WNModules](WNModules.md), and the Weyl modules $V^\ell(E)$ of
representations $E$ of $\mathfrak{sl}_N$ those of
[AffineModules](AffineModules.md). In this note **matrix indices and the
entries of weights are numbered from $0$ to $N-1$**, as in Lean; so
$\nu\in\mathbb Z^N$ is dominant if $\nu_0\ge\cdots\ge\nu_{N-1}$, and
$\nu^*_a=-\nu_{N-1-a}$. The headline statements are quoted verbatim in
[WeylModuleReductionStatements](WeylModuleReductionStatements.md).

## 1. The complex with a shifted character

**Reference.** Arakawa and E. Frenkel (AF),
[Quantum Langlands duality of representations of W-algebras](https://arxiv.org/abs/1807.01536),
Compos. Math. 155 (2019) 2235–2262, section 2: for a coweight
$\check\mu$ they replace the character of the principal reduction by its
image under the spectral flow, and let the $W$-algebra act on the
cohomology through the spectral flow of the complex, with Li's operator.
The functor was studied before by E. Frenkel and Gaitsgory, [Local
geometric Langlands correspondence and affine Kac–Moody
algebras](https://arxiv.org/abs/math/0508382), Progr. Math. 253 (2006)
69–260, section 18. That these reductions of Weyl modules are irreducible
for generic levels, and that duality exchanges the two weights, was
conjectured by Creutzig and Gaiotto, [Vertex algebras for
S-duality](https://arxiv.org/abs/1708.00875), Comm. Math. Phys. 379 (2020)
785–845, Conjecture 1.5, and proved by AF.

**Proof in Lean.** The complex $C$ is the product of
$V^\ell(\mathfrak{sl}_N)$ with the ghosts $b_{ij}$, $c^{ij}$, $i<j$. Let
$Q_0$ be its differential for the zero character. For numbers $f_r\ge0$,
$0\le r\le N-2$, the differential with the shifted character is
$Q=Q_0+\sum_rc^{r,r+1}_{(f_r)}$ (`DSSln.Data.Qt`, `DSSln.Data.Qt_sq` in
[DSSlnTwisted](../VOA/Examples/DSSlnTwisted.lean)); for $f=0$ it is the
differential of the principal reduction. A dominant weight $\nu$ gives
$f_r=\nu_{N-2-r}-\nu_{N-1-r}$ (`DSSln.charModes`).

Let $\eta_t=\nu_{N-1-t}$, so that $f_r=\eta_{r+1}-\eta_r$, and let
$h=\sum_t\eta_t\hat J_{tt}$ be the current of this coweight, made of the
hatted diagonal currents of the complex. The states $a$ of the complex
act by the twisted modes $\sum_j(E_ja)_{(m+q-j)}$, where $q$ is the charge
of $a$ and the $E_j$ are Li's operators of $h$
([AffineModules](AffineModules.md), section 4). They act on the complex
itself, and in the same way on the complex of a module, which enters
through a homomorphism of complexes $C\to C'$
([DSSlnHom](../VOA/Examples/DSSlnHom.lean)). The twisted modes satisfy the
Jacobi identity (`DSSln.Data.Hom.twMode_jacobi`), and the commutator of
$Q$ with a twisted mode of $a$ is the twisted mode of the image of $a$
under the differential of the reduction (`DSSln.Data.Hom.Qt_twMode` in
[DSSlnTwistedAction](../VOA/Examples/DSSlnTwistedAction.lean)). So the
reduction acts on the cohomology of $Q$.

The elimination of the ghosts $b$ of
[DrinfeldSokolovReduction](DrinfeldSokolovReduction.md), section 3, goes
through for every $f$. The cohomology in ghost number zero is the space
of closed vectors of ghost number zero in the span of the monomials in
the hatted currents of the lower triangular matrices and the ghosts $c$
(`DSSln.Data.hatCohEquiv` in
[DSSlnGhostNumber](../VOA/Examples/DSSlnGhostNumber.lean)).

## 2. The joint kernels of the shifted screening operators

**Reference.** For $\nu=0$, Feigin and E. Frenkel at generic levels (see
[TypeACosetReduction](TypeACosetReduction.md), section 2), and Arakawa,
Creutzig and Linshaw,
[W-algebras as coset vertex algebras](https://arxiv.org/abs/1801.03822),
Proposition 5.5, at irrational ones. AF, formula (3.16) in section 3,
prove for all dominant weights and irrational $\kappa$ that the
reductions of Weyl modules are joint kernels of screening operators in
Fock modules, with resolutions by Wakimoto modules; this section is the
case of the vacuum module.

**Proof in Lean.** Let $\nu$ be a dominant weight. The operators
$\Lambda$ of [TypeACosetReduction](TypeACosetReduction.md), section 2,
read the coefficients of the ghosts of the simple roots. They kill the
image of $Q_0$, and take $c^{r,r+1}_{(m)}v$ to the mode $V_{(m)}$ of the
vertex operator on the Miura image of $v$. So the Miura image of a closed
vector for $Q$ in the span of the hatted monomials, the span of section 1,
lies in $T_\nu$ (`DSSln.Data.miura_mem_degenerate` in
[DSSlnTwistedMiura](../VOA/Examples/DSSlnTwistedMiura.lean)).

The hatted monomials are graded by the *depth*, the principal grading, in
which the current $\hat J_{ij}$, $i\ge j$, has the depth $i-j$ and the
ghost $c^{ij}$, $i<j$, the depth $j-i$. The differential $Q_0$ preserves
it, and the character raises it by one.

Let $\ell$ be irrational. On the closed vectors for $Q_0$ the energy is,
up to exact vectors, the Sugawara operator of the diagonal hatted
currents, bosons at level $\kappa$ with a background charge
([DSSlnEnergy](../VOA/Examples/DSSlnEnergy.lean)). The energy is a natural
number, and the part of the Sugawara operator from the zero modes has
eigenvalues in $\frac1{2\kappa}\mathbb Z$. Since $\kappa$ is irrational, it
follows that, up to exact vectors, the creation modes of these currents
generate all closed vectors from closed vectors of energy zero
(`DSSln.Data.Stress.closed_le` in
[DSSlnGhostOne](../VOA/Examples/DSSlnGhostOne.lean)). So for every shift
the Miura map is injective on the closed vectors of ghost number zero in
this span (`DSSln.Data.Stress.eq_zero_of_miura`), and a vector of
ghost number one that is closed for $Q_0$ is exact for $Q_0$ if its depth
is different from one, or if the operators $\Lambda$ kill it. Given
$P\in T_\nu$, the vector
$P(\hat J)$ can then be corrected step by step to a closed vector for $Q$
with the Miura image $P$ (`DSSln.Data.Stress.exists_closed_of_degenerate`
in [DSSlnScreeningLift](../VOA/Examples/DSSlnScreeningLift.lean)). So at
every irrational level $T_\nu$ is the cohomology in ghost number zero of
the complex of $V^\ell(\mathfrak{sl}_N)$ with the shifted character.

The dimensions of this cohomology are independent of the level (section
3). By [WNModules](WNModules.md), section 3, those of $T_\nu$ at a generic
parameter are those at $\alpha=0$, for dominant $\nu$; so they are the
same at every irrational parameter
(`Miura.finrank_degenerate_of_irrational` in
[DSSlnShiftedCount](../VOA/Examples/DSSlnShiftedCount.lean)).

For $\nu=0$ this says that no irrational parameter is exceptional in
[TypeACosetReduction](TypeACosetReduction.md), section 2: at every
irrational parameter $W_N$ is the joint kernel of the screening operators
on the polynomials without the sum of the bosons
(`Miura.screeningKernel_eq_wSubmodule_of_irrational`).

## 3. Weyl modules: concentration and characters

**Reference.** The cohomology vanishes outside ghost number zero, and its
character is an alternating sum over the Weyl group. For $\nu=0$: E. Frenkel
and Ben-Zvi, *Vertex algebras and algebraic curves*, 2nd ed., section 15.2,
for the vacuum module, after de Boer and Tjin; Kac and Wakimoto, [Quantum
reduction and representation theory of superconformal
algebras](https://arxiv.org/abs/math-ph/0304011), Adv. Math. 185 (2004)
400–458, Theorem 6.2, for generalized Verma modules, which include the
Weyl modules; see also Arakawa,
[arXiv:1004.1554](https://arxiv.org/abs/1004.1554), section 4. For all
dominant weights $\nu$: AF, Theorem 2.1 and formula (4.19). These theorems
hold for every simple Lie algebra and every level.

The argument below is that of AF, section 4.2, which generalizes the one
of Frenkel and Ben-Zvi; the spectral sequence is replaced by the part of
highest depth of a vector.

**Proof in Lean.** Let $E$ be an irreducible finite-dimensional
representation of highest weight $\mu$. The Weyl module enters through the
square-zero extension of $V^\ell(\mathfrak{sl}_N)$ by it
([DSSlnWeylComplex](../VOA/Examples/DSSlnWeylComplex.lean)), so that the
calculus of the complex for vertex algebras applies. Since a Weyl module
is a sum of copies of the vacuum module for the creation modes, its
complex is that of an *induced module* with the bottom $E$: there is a map
$R_u$ from the complex of the algebra for every $u\in E$, with
$w\mathbf 1\mapsto wu$ for the words $w$ in the creation modes
(`DSSln.Data.Induced` in
[DSSlnInduced](../VOA/Examples/DSSlnInduced.lean)). The elimination of the
ghosts $b$ is carried over with these maps.

On the span of the hatted monomials the character
$\sum_rc^{r,r+1}_{(f_r)}$ takes, up to lower order, the current
$\hat J_{j-1,i\,(-m-f_{j-1}-1)}$, $i<j$, to the ghost $c^{ij}_{(-m-1)}$,
and all other letters to zero
([DSSlnShiftedLetters](../VOA/Examples/DSSlnShiftedLetters.lean),
[DSSlnShiftedMonomials](../VOA/Examples/DSSlnShiftedMonomials.lean)). So
its cohomology vanishes outside ghost number zero, and there it has a
basis labelled by the monomials in the letters without a partner: the
$\hat J_{j-1,i\,(-m-1)}$ with $m<f_{j-1}$, and the
$\hat J_{N-1,s\,(-m-1)}$, $s\le N-2$, of the last row
([DSSlnShiftedKernel](../VOA/Examples/DSSlnShiftedKernel.lean)). The
same holds for $Q$, by the part of highest depth of a vector
([DepthFiltration](../VOA/Core/DepthFiltration.lean),
[DSSlnInducedVanishing](../VOA/Examples/DSSlnInducedVanishing.lean)).

This gives the vanishing of the cohomology outside ghost number zero, for
every level $\ell\ne-N$ and all numbers $f_r\ge0$
(`DSSln.weylCx_concentrated` in
[DSSlnWeylCharacter](../VOA/Examples/DSSlnWeylCharacter.lean)).

*The character.* Let $\nu$ be dominant, and let
$m_t=\sum_{i<t}(f_i+1)$. The differential commutes with the operator
$$
 D=\omega_{(1)}+\sum_{t=0}^{N-1}m_t\,\hat J_{tt\,(0)},
$$
where $\omega$ is the Sugawara vector minus $\sum_{i<j}b_{ij}\partial
c^{ij}$. On the reduction of $V^\ell(E)$ with the label $\nu$ the operator
$D$ is diagonalizable with the eigenvalues $h+m$, $m\in\mathbb N$, and
finite-dimensional eigenspaces, where
$$
 h=\frac{(\mu,\mu+2\rho)}{2\kappa}-(\mu,\nu^*+\rho)
$$
for the traceless part of $\mu$. The dimensions of the eigenspaces are the
coefficients of the series with the two labels $\nu$ and
$\nu'=\mu^*$ of [WNModules](WNModules.md), section 4
(`DSSln.weylReduction_character`). There is no condition on the level
except $\ell\ne-N$.

## 4. The action of W_N, and the Miura map

**Reference.** AF, sections 2 and 3.

**Proof in Lean.** Let $\nu$ be a dominant weight. By section 1 the closed
states of the complex of $V^\ell(\mathfrak{sl}_N)$ act on the reduction of
a Weyl module by their twisted modes, and exact states act by zero
(`DSSln.weylAct` in
[DSSlnWeylReduction](../VOA/Examples/DSSlnWeylReduction.lean)); for
$\nu=0$ these are the modes. The classes of the closed states of ghost
number zero are the states of $W_N$, by the Miura map
(`DSSln.reductionToW` in [DSSlnStress](../VOA/Examples/DSSlnStress.lean)).
So the reduction is a module of $W_N$, for every level $\ell\ne-N$
(`DSSln.weylReductionModule`; `DSSln.Data.Induced.reductionModule` in
[DSSlnReductionModule](../VOA/Examples/DSSlnReductionModule.lean)).

The Miura map of the module is the Miura map of the algebra on the
component along the highest weight vector of $E$. It intertwines the
twisted modes with the modes on the Fock module of momentum
$\kappa\nu-\mu^*$
([DSSlnInducedMiura](../VOA/Examples/DSSlnInducedMiura.lean)), and at an
irrational level it is injective on the closed vectors of ghost number zero
in the span of the hatted monomials
(`DSSln.Data.Induced.eq_zero_of_miuraX` in
[DSSlnInducedInjective](../VOA/Examples/DSSlnInducedInjective.lean)).

Let $T$ be an irreducible submodule of $F_{\kappa\nu-\mu^*}$ that contains
the vector $1$; then $T=T_{\nu,\mu^*}$. If its dimensions are at least the
coefficients of the series with two labels, then the reduction is an
irreducible module of $W_N$, isomorphic to $T$
(`DSSln.weylReductionModule_of`).

*In the notation of AF* the label $\nu$ is the coweight
$\check\mu=\nu^*$, and the reduction of $V^\ell(E)$ with the label $\nu$
is $T^\kappa_{\mu,\nu^*}$.

At every level $\ell\ne-N$ the reduction with the label $\nu$ is spanned
by products of closed states for the shifted character with closed vectors
of the principal reduction of the Weyl module
(`DSSln.Data.Induced.exists_generators` in
[DSSlnReductionGeneration](../VOA/Examples/DSSlnReductionGeneration.lean)).
For $\nu=0$ it follows that the Miura image of the principal reduction of
$V^\ell(E)$ is spanned by $\dim E$ vectors modulo the products
$u_{(-k)}y$, $k\ge1$, with the states $u$ of $W_N$ of positive weight
([DSSlnReductionImage](../VOA/Examples/DSSlnReductionImage.lean)).

## 5. Irreducibility at every irrational level

**Reference.** AF, Theorem 2.3: the reductions of Weyl modules with
shifted characters are irreducible at irrational levels. Their proof uses
the irreducibility theorem of Arakawa,
[Representation theory of W-algebras](https://arxiv.org/abs/math/0506056),
Invent. Math. 169 (2007) 219–320.

**Proof in Lean.** Let $E$ be a fundamental representation, with
$\binom Nr$ weights of multiplicity one. By section 4 the Miura image of
the principal reduction of $V^\ell(E)$ is a submodule of $F_{-\omega_r}$
that satisfies the bound of [WNModules](WNModules.md), section 7, and by
the selection rule it is $T_{0,\omega_r}$. So the bound holds at every
irrational level (`Miura.fundamentalBound` in
[WNFundamental](../VOA/Examples/WNFundamental.lean)). By
[WNModules](WNModules.md), section 7, for all dominant weights $\nu$,
$\mu$ and every irrational parameter

* every nonzero submodule of $F_{\kappa\nu-\mu}$ that consists of
  polynomials without the sum of the bosons contains the vector $1$
  (`Miura.one_mem_of_irrational`);
* the module $T_{\nu,\mu}$ is irreducible
  (`Miura.twoLabelModule_irreducible_of_irrational`);
* the products of the vectors of $T_{0,\mu}$ with those of $T_{\nu,0}$
  lie in $T_{\nu,\mu}$ (`Miura.tInt_families_mem` in
  [WNTwoLabelProducts](../VOA/Examples/WNTwoLabelProducts.lean)).

The hypothesis on the dimensions in section 4 is proved in
[CosetModules](CosetModules.md), section 3. So at every irrational level
the reductions of the Weyl modules are the modules $T_{\nu,\mu^*}$
([CosetModules](CosetModules.md), section 6).

## What is not proved

* The structure of the reductions at rational levels. Only the vanishing
  theorem, the characters, the action of $W_N$ and the generation by
  products are proved there.
* That the grading by $D$ in section 3 is that by $L_0$ of $W_N$ up to a
  shift. AF, (5.6), give $L_0$ of the highest weight vector.
* That the cohomology with the shift by a coweight that is not dominant
  vanishes in ghost number zero.
* The critical level, other nilpotent elements and other Lie algebras.
* The reduction as a functor, and its exactness.
