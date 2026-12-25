# Modules of W_N on free fields

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This guide pairs the main Lean declarations with their mathematical
antecedents. **Reference** identifies earlier results or methods.
**Proof in Lean** describes the argument implemented here. The
comparisons identify specific proof steps for further review. They
make no claim of priority.

Throughout, $N=n+2\ge2$, and $W_N$ is the algebra of
[DrinfeldSokolovReduction](DrinfeldSokolovReduction.md), section 1, at a
parameter $\alpha\ne-1$: the quantum Miura transformation generates a
vertex operator algebra $W_N\times$Heisenberg in $N$ free bosons
$J^{[1]},\ldots,J^{[N]}$ at level $\kappa=\alpha+1$, and $W_N$ is the
commutant of the Heisenberg current $\sum_aJ^{[a]}$ in it. Weights are
elements $\nu\in\mathbb Z^N$, and $\nu$ is *dominant* if
$\nu_1\ge\cdots\ge\nu_N$. The dual weight is
$\nu^*_a=-\nu_{N+1-a}$. The vectors $e_1,\ldots,e_N$ are the standard
basis of $\mathbb C^N$. The headline statements are quoted verbatim in
[WNModulesStatements](WNModulesStatements.md).

This note constructs modules of $W_N$ and computes their highest weights,
for every $\alpha\ne-1$. Irreducibility and characters are proved here at
$\alpha=0$, outside a countable set of parameters, or under a hypothesis
on finitely many modules.

## 1. Fock modules and their screening operators

**Reference.** Feigin and E. Frenkel, *Integrals of motion and quantum
groups*, Lecture Notes in Math. 1620 (1996) 349–418,
[arXiv:hep-th/9310022](https://arxiv.org/abs/hep-th/9310022), for the
algebra $W_N$, and Arakawa, Creutzig and Linshaw (ACL),
[W-algebras as coset vertex algebras](https://arxiv.org/abs/1801.03822),
sections 4 and 7, for Fock modules: screening operators that commute with
$W_N$. For general momenta they are integrals of products of several
vertex operators over the cycles of Tsuchiya and Kanie, *Fock space
representations of the Virasoro algebra. Intertwining operators*, Publ.
RIMS 22 (1986) 259–327.

**Proof in Lean.** The Fock module $F_p$ of momentum $p\in\mathbb C^N$ is
the space of polynomials in the creation modes with the zero modes
$J^{[a]}_{(0)}=p_a$. It is defined as the shift of the algebra of the
bosons by the current $\sum_a(p_a/\kappa)J^{[a]}$, as in section 4 of
[AffineModules](AffineModules.md), so the fields of all states act on it
(`Miura.fock` in [MiuraFock](../VOA/Examples/MiuraFock.lean)). The modes
$V_{q,(j)}$ of the vertex operator of charge $q$, from
[TypeACosetReduction](TypeACosetReduction.md), section 1, map $F_p$ to
$F_{p+q}$. If $q=e_a-e_{a+1}$ and $p_a-p_{a+1}=\kappa m$ with an integer
$m$, the mode $V_{q,(m)}$ commutes with all modes of all states of $W_N$
(`Miura.screening_intertwines`). Only this case, with one vertex
operator, is used.

The states whose modes commute with $V_{q,(m)}$ contain the vacuum and
are closed under all products. They contain the currents orthogonal to
$q$, and, with $Q=J^{[a]}-J^{[a+1]}$ and the translation operator
$\partial$, the state $Q_{(-1)}Q-2\alpha\,\partial Q$. This is the only
computation with infinite sums; it uses the formula for the derivative of
a vertex operator. So they contain the coefficients of the product of the
two factors of the Miura operator that belong to $a$ and $a+1$, and hence
$W_N$.

## 2. The degenerate modules and their highest weights

**Reference.** Fateev and Lukyanov, *The models of two-dimensional
conformal quantum field theory with $Z_n$ symmetry*, Internat. J. Modern
Phys. A 3 (1988) 507–520, and Bouwknegt and Schoutens,
[W symmetry in conformal field theory](https://arxiv.org/abs/hep-th/9210010),
Phys. Rep. 223 (1993) 183–276: the degenerate modules of $W_N$, labelled
by two dominant weights, and their highest weights in free fields. ACL,
Proposition 7.2: at a generic level the irreducible modules with two
labels are joint kernels of screening operators. The modules $T_\nu$ of
this section are those with one label equal to zero.

**Proof in Lean.** For a weight $\nu$ let $T_\nu$ be the space of the
polynomials in $F_{\kappa\nu}$ that do not contain the sum of the bosons
and are killed by the operators $V_{q,(\nu_a-\nu_{a+1})}$,
$q=e_a-e_{a+1}$, for $a=1,\ldots,N-1$ (`Miura.degenerate` in
[WNDegenerate](../VOA/Examples/WNDegenerate.lean)). By section 1 it is a
module of $W_N$ (`Miura.degenerateModule`). For $\nu=0$ it contains
$W_N$, and it is $W_N$ outside a countable set of parameters
([TypeACosetReduction](TypeACosetReduction.md), section 2). If $\nu$ is
dominant, it contains the vector $1$.

*Highest weights.* Let $W^{(1)},\ldots,W^{(N)}$ be the generators of
$W_N\times$Heisenberg. Written with the derivatives on the right, they are
the coefficients in
$$
 (\alpha\partial+J^{[N]})\cdots(\alpha\partial+J^{[1]})
 =\sum_{r=0}^NW^{(r)}(\alpha\partial)^{N-r}.
$$
On the vector $1$ of $F_p$ the zero mode of $W^{(r)}$, the mode of index
$r-1$, is a scalar $c_{N-r}$, the modes that lower the degree are zero, and
$$
 \sum_{j=0}^Nc_j\,x(x-\alpha)\cdots(x-(j-1)\alpha)
 =\prod_{a=1}^N\bigl(x+p_a-(a-1)\alpha\bigr)
$$
(`Miura.gen_top_mode`, `Miura.sum_hwCoeff`). The generators of $W_N$ are
obtained by removing the sum of the bosons; for them the formula is the
same with $p_a-\frac1N\sum_bp_b$ in place of $p_a$ (`Miura.hwChar_gen` in
[WNHighestWeight](../VOA/Examples/WNHighestWeight.lean)). So the highest
weight of $F_p$ as a module of $W_N$ determines the numbers
$p_a-(a-1)\alpha$ up to a permutation and a common shift, and is
determined by them (`Miura.hwChar_eq_iff`).

*Energy.* On the vectors of degree $d$ that do not contain the sum of the
bosons $L_0$ of $W_N$ is $h(p)+d$, with an explicit quadratic function
$h(p)$ (`Miura.confWeight` in
[WNConformalWeight](../VOA/Examples/WNConformalWeight.lean),
`Miura.conformal_mode_centred` in
[WNTwoLabelGeneration](../VOA/Examples/WNTwoLabelGeneration.lean)). So
the grading of $T_\nu$ by the degree is that by $L_0$, and its graded
dimensions are its character up to the power $q^{h(\kappa\nu)}$.

## 3. The parameter $\alpha=0$, and generic parameters

**Reference.** I. Frenkel and Kac, *Basic representations of affine Lie
algebras and dual resonance models*, Invent. Math. 62 (1980/81) 23–66: at
$\kappa=1$ the bosons and the vertex operators of the roots realize
$L_1(\mathfrak{sl}_N)$. That the invariants of a vertex operator algebra
under a compact group act irreducibly on the multiplicity spaces is due to
Dong, Li and Mason, [Compact automorphism groups of vertex operator
algebras](https://arxiv.org/abs/q-alg/9608009), Internat. Math. Res.
Notices 1996, no. 18, 913–921. For $N$ bosons at $\kappa=1$ the
multiplicity spaces and their characters are in E. Frenkel, Kac, Radul and
Wang, Comm. Math. Phys. 170 (1995) 337–358,
[arXiv:hep-th/9405121](https://arxiv.org/abs/hep-th/9405121), section 6.
Feigin and E. Frenkel, as in section 1, compare the kernels of screening
operators at a generic parameter with a limit of the parameter.

**Proof in Lean.** At $\alpha=0$ the algebra $W_N$ is the algebra of the
states of $L_1(\mathfrak{sl}_N)$ that are killed by all zero modes of the
currents, the *singlets*. The equations for $T_\nu$ say that a vector of a
spectral flow of $L_1(\mathfrak{sl}_N)$ is killed by the zero modes of the
strictly lower triangular matrices. The singlets act irreducibly on the
space of the vectors with this property of a given weight
([AffineModules](AffineModules.md), section 4). So every nonzero vector
of $T_\nu$ generates $T_\nu$ at $\alpha=0$
(`Miura.exists_modes_degenerate_zero` in
[WNLevelOne](../VOA/Examples/WNLevelOne.lean)). If $\nu$ is dominant,
$T_\nu$ is irreducible; for the other weights it is zero
(`Miura.degenerate_zero_eq_bot`).

The matrix elements of the screening operators and of the modes of the
words in the generators of $W_N$ are rational functions of $\alpha$,
regular at $\alpha=0$
([FockFamilies](../VOA/Examples/FockFamilies.lean)). In each degree the
dimension of $T_\nu$ is at most that at $\alpha=0$, and the vectors that
$W_N$ generates from $1$ span at least a space of this dimension, for all
but finitely many $\alpha$. So for a dominant weight $\nu$ and for
$\alpha$ outside a countable set, which depends on $\nu$ and does not
contain $0$, the module $T_\nu$ is irreducible, and its graded dimensions
are those at $\alpha=0$ (`Miura.exists_countable_irreducible` in
[WNGeneric](../VOA/Examples/WNGeneric.lean)).

## 4. Characters

**Reference.** Weyl's character formula; see Humphreys, *Introduction to
Lie algebras and representation theory*, section 24. Arakawa and
E. Frenkel (AF),
[Quantum Langlands duality of representations of W-algebras](https://arxiv.org/abs/1807.01536),
Compos. Math. 155 (2019) 2235–2262, formula (4.19), for the series with
two labels, as the character of the reductions of Weyl modules. For the
modules of the minimal models, where the sum is over the affine Weyl
group, E. Frenkel, Kac and Wakimoto, *Characters and fusion rules for
W-algebras via quantized Drinfeld–Sokolov reduction*, Comm. Math. Phys.
147 (1992) 295–328.

**Proof in Lean.** Let $\nu$ be a dominant weight and $\mu=\nu^*$, so
$\nu_a=-\mu_{N+1-a}$. By section 3 the vectors of $T_\nu$ at $\alpha=0$
are counted by highest weight vectors of weight $\mu$ in a module of level
one, whose spaces of vectors of a given weight are Fock spaces of $N-1$
bosons ([LevelOneHighest](../VOA/Examples/LevelOneHighest.lean)). Let $V$
be the irreducible representation of $\mathfrak{gl}_N$ of highest weight
$\mu$, and $V[\eta]$ the space of its vectors of weight
$\eta\in\mathbb Z^N$. Weyl's formula for the multiplicity of a highest
weight as an alternating sum of the dimensions of weight spaces gives, at
$\alpha=0$,
$$
 \sum_d\dim(T_\nu)_d\,q^d=
 \frac{\sum_{\sigma\in S_N}\operatorname{sgn}(\sigma)\,q^{\sum_i(i-\mu_i)(i-\sigma(i))}}
 {\prod_{j\ge1}(1-q^j)^{N-1}}
 =\prod_{s=2}^N\prod_{j\ge s}\frac1{1-q^j}\cdot\sum_\eta\dim V[\eta]\,
 q^{\sum_ii(\eta_i-\mu_i)}
$$
(`Miura.finrank_degenerate_zero`, `Miura.finrank_degenerate_eq_character`
in [WNCharacter](../VOA/Examples/WNCharacter.lean)). The first factor on
the right is the character of $W_N$ at $\alpha=0$. By section 3 the
formulas hold outside a countable set of parameters.

The representation theory is proved here for operators with the relations
of the matrix units: the symmetry of the weight multiplicities
([MatrixWeylSymmetry](../VOA/Representation/MatrixWeylSymmetry.lean)), the
formula for the multiplicity of a highest weight, by the cyclicity of the
trace of the Casimir operator
([MatrixWeylMultiplicity](../VOA/Representation/MatrixWeylMultiplicity.lean)),
and Weyl's character formula for $\mathfrak{gl}_N$
(`TypeAWeyl.Action.Irreducible.sum_character_fun` in
[MatrixCharacter](../VOA/Representation/MatrixCharacter.lean)), which is
used at the specialization by a coweight. No decomposition into
irreducible representations is used.

For dominant weights $\nu$, $\nu'$ let $A_i=\nu_{N+1-i}+i$ and
$B_i=\nu'_{N+1-i}+i$.
[WNTwoLabelCount](../VOA/Examples/WNTwoLabelCount.lean) defines the series
$$
 \frac{\sum_{\tau\in S_N}\operatorname{sgn}(\tau)\,
 q^{\sum_iA_i(B_i-B_{\tau(i)})}}{\prod_{j\ge1}(1-q^j)^{N-1}},
$$
proves its symmetry under the exchange of $\nu$ and $\nu'$
(`Miura.twoLabelCount_comm`), and shows that it is the product of the
character of $T_\nu$ at $\alpha=0$ and of $\sum_\eta\dim
V[\eta]\,q^{\sum_iA_i(\eta_i-\mu_i)}$, where $V$ is the irreducible
representation of highest weight $\mu=\nu'^*$ (`Miura.sum_degenerate_eq`).

## 5. Feigin–Frenkel duality and the second family

**Reference.** Feigin and E. Frenkel, *Duality in W-algebras*, Internat.
Math. Res. Notices 1991, no. 6, 75–82; ACL, Theorem 5.6. For
$\mathfrak{sl}_N$, by scaling the bosons, as here: Arakawa,
[Introduction to W-algebras and their representation theory](https://arxiv.org/abs/1605.00138),
Corollaries 5.20 and 5.21.

**Proof in Lean.** Let $\alpha^\vee=-\alpha/(\alpha+1)$, so that
$(\alpha+1)(\alpha^\vee+1)=1$. The scaling $J^{[a]}\mapsto cJ^{[a]}$ with
$c=-1/(\alpha+1)$ takes bosons at level $\alpha^\vee+1$ to bosons at level
$\alpha+1$ and the factors of the Miura operator at $\alpha^\vee$ to $c$
times those at $\alpha$. So it is an isomorphism of $W_N$ at
$\alpha^\vee$ with $W_N$ at $\alpha$, with the vacuum, all products and the
conformal vector (`Miura.dualEquiv`, `Miura.dualEquiv_isVOAHom`,
`Miura.dualEquiv_conformalVector` in
[MiuraDuality](../VOA/Examples/MiuraDuality.lean)). This holds for every
$\alpha\ne-1$. Screening operators do not enter the proof.

The scaling takes the module $T_\nu$ at $\alpha^\vee$ to a second family
of modules $T^\vee_\nu$ of $W_N$ at $\alpha$: the polynomials without the
sum of the bosons in the Fock module of momentum $-\nu$ that the dual
screening operators kill (`Miura.dualDegenerateModule`,
`Miura.dualDegenerateEquiv`).

## 6. Modules with two labels

**Reference.** As in section 2. AF define modules of $W^k(\mathfrak g)$
with two labels by the Drinfeld–Sokolov reduction, and show at irrational
levels that they are irreducible and that duality exchanges the labels.

**Proof in Lean.** For two weights $\nu$, $\nu'$ the module $T_{\nu,\nu'}$
is the submodule of the Fock module of momentum $\kappa\nu-\nu'$ that the
vector $1$ generates (`Miura.twoLabelModule` in
[WNTwoLabels](../VOA/Examples/WNTwoLabels.lean)). With this definition it
is immediate that duality exchanges the labels
(`Miura.scaleN_mem_twoLabel`). Let $\nu$ be dominant. If $T_\nu$ is
irreducible, it is $T_{\nu,0}$, and if $T^\vee_\nu$ is irreducible, it is
$T_{0,\nu}$ (`Miura.twoLabelSub_zero_right`,
`Miura.twoLabelSub_zero_left`).

*Labels in the literature.* With $\kappa=k+h^\vee$ the module
$T_{\nu,\nu'}$ here corresponds to the module $T^\kappa_{\nu'^*,\nu^*}$ of
AF and to $\mathbf L_k(\chi_{\nu'^*-\kappa\nu^*})$ of ACL. There the first
label is the highest weight of a Weyl module and the second one the shift
of the character of the reduction; in both notations the momentum is, up
to the order of the bosons, the first label minus $\kappa$ times the
second one. The family $T_\nu$ of section 2 is $T_{\nu,0}$, and the
reductions of the Weyl modules with the unshifted character are the
$T_{0,\nu'}$.

## 7. Fusion with a fundamental module, and irreducibility

**Reference.** For intertwining operators, I. Frenkel, Huang and
Lepowsky, *On axiomatic approaches to vertex operator algebras and
modules*, Mem. Amer. Math. Soc. 104 (1993), no. 494. Nahm,
[Quasi-rational fusion products](https://arxiv.org/abs/hep-th/9402039),
Internat. J. Modern Phys. B 8 (1994) 3693–3702, bounds fusion products by
the dimension of a module modulo the products $u_{(-k)}b$, $k\ge1$.
Fateev and Lukyanov, as in section 2, for the fusion of the degenerate
fields of $W_N$ with the fundamental ones.

**Proof in Lean.** *Intertwining operators.*
[WeakIntertwiner](../VOA/Modules/WeakIntertwiner.lean) defines
intertwining operators $b\mapsto b(z)=\sum_kb_{(k)}z^{-k-1}$ between weak
modules by the Jacobi identity alone. For all momenta there is one of type
$\binom{F_{p+q}}{F_q\ F_p}$, in which the vector $1$ of $F_q$ acts by the
vertex operator of charge $q$ (`Miura.fockInt`, `Miura.fockInt_one` in
[FockIntertwiner](../VOA/Examples/FockIntertwiner.lean)). It is
constructed as the product in the square-zero extension of the algebra by
the module $F_q$ ([SquareZero](../VOA/Modules/SquareZero.lean)), twisted
by Li's operators of the current of $p$
([LiProducts](../VOA/Examples/LiProducts.lean)). For $W_N$ a common shift
of the momentum does not matter, so the target may be any $F_r$ with
$r=p+q$ up to a common shift (`Miura.wInt`).

*Three-point functions.* Let $T$ be a module of $W_N$, let $b\mapsto b(z)$
be an intertwining operator from it, $v$ a highest weight vector and $v'$ a
linear form that is a highest weight vector for the transposed modes. The
linear form $f(b)=\langle v',b(1)v\rangle$ on $T$ satisfies linear
relations that contain only the module $T$ and the highest weights of $v$,
the *highest weight at zero*, and of $v'$, the *highest weight at
infinity*. A linear form on $T$ with these relations is called a
three-point function ([ThreePoint](../VOA/Modules/ThreePoint.lean),
`WeakModule.Rel`). If one of the two highest weights is given, $f$ is
determined by its values on vectors that span $T$ modulo the products
$u_{(-k)}b$, $k\ge1$, with the states $u$ of $W_N$ of positive weight.

*The selection rule.* Let $\omega_r=(1,\ldots,1,0,\ldots,0)$ with $r$
entries $1$, let $T$ be a submodule of $F_{-\omega_r}$ that contains $1$,
and let $p$ be a momentum. For every set $S$ of $r$ indices, with the
indicator $e_S$, there is a three-point function on $T$ with the highest
weight of $F_p$ at zero and that of $F_{p-e_S}$ at infinity
(`Miura.exists_solution` in [WNFusion](../VOA/Examples/WNFusion.lean)): the
constant term of $b(1)1$, for the intertwining operator from
$F_{\tilde p}$, where $\tilde p$ is the momentum whose numbers
$\tilde p_a-(a-1)\alpha$ are those of $p$, permuted such that the ones with
$a\in S$ come first. These are $\binom Nr$ solutions. If $T$ is spanned
modulo the products $u_{(-k)}b$ by at most $\binom Nr$ vectors, and if the
highest weights of the $F_{p-e_S}$ are different, there are no others up to
linear combinations. So if $L_0$ acts at infinity by a scalar on a
three-point function $f\ne0$ on $T$ with the highest weight of $F_p$ at
zero, the scalar is one of the $h(p-e_S)$ (`Miura.fusion_right`); with zero
and infinity exchanged it is one of the $h(p+e_S)$ (`Miura.fusion_left`).

*Irreducibility.* Let $\nu$, $\mu$ be dominant weights and $\alpha$ an
irrational parameter, that is, not a rational number, and suppose that the
bound of the last paragraph holds for the modules $T_{0,\omega_r}$,
$1\le r\le N-1$ (`Miura.FundamentalBound`).

1. The products of the vectors of $T_{0,\omega_r}$ with those of
   $T_{\nu,\mu}$, for the intertwining operator from
   $F_{\kappa\nu-\mu}$ to $F_{\kappa\nu-\mu-\omega_r}$, lie in
   $T_{\nu,\mu+\omega_r}$ (`Miura.tInt_mem_of_bound` in
   [WNTwoLabelGeneration](../VOA/Examples/WNTwoLabelGeneration.lean)).
2. Every nonzero submodule of $F_{\kappa\nu-\mu}$ that consists of
   polynomials without the sum of the bosons contains the vector $1$
   (`Miura.one_mem_of_ne_bot`), and $T_{\nu,\mu}$ is irreducible
   (`Miura.twoLabelModule_irreducible` in
   [WNTwoLabelIrreducible](../VOA/Examples/WNTwoLabelIrreducible.lean)).

The proof of the second statement takes a counterexample with a vector of
the lowest degree, for all $\mu$ at once. The products with
$T_{0,\omega_r}$ give a counterexample for $\mu+\omega_r$, and the highest
mode of the vertex operator of charge $-\omega_r$ lowers the degree,
unless the vector does not depend on the bosons in this direction. The
bound itself is proved in [WeylModuleReduction](WeylModuleReduction.md),
section 5.

## What is not proved

* The countable set of exceptional parameters in section 3 is not made
  explicit.
* Irreducibility and characters are not claimed at a given rational
  parameter $\alpha\ne0$. At every irrational parameter they are proved in
  [CosetModules](CosetModules.md), section 4.
* No joint kernel of screening operators is given for the modules with
  two nonzero labels. This would need the integrals over the cycles of
  Tsuchiya and Kanie.
* The selection rule restricts the fusion with a fundamental module; the
  fusion rules are not computed, and products of two intertwining
  operators are not treated.
