# The coset construction of the modules of W_N, and the comparison with the reductions

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This guide pairs the main Lean declarations with their mathematical
antecedents. **Reference** identifies earlier results or methods.
**Proof in Lean** describes the argument implemented here. The
comparisons identify specific proof steps for further review. They
make no claim of priority.

Throughout, $N=n+2\ge2$, and
$C^k\subset V^k(\mathfrak{sl}_N)\otimes L_1(\mathfrak{sl}_N)$ is the
commutant of the diagonal currents, as in
[TypeACosetReduction](TypeACosetReduction.md). The level $k$ is
irrational, except where another condition is given. Put
$$
 \alpha=-\frac1{k+N+1},\qquad (\ell+N)(k+N+1)=k+N,\qquad
 \alpha+1=\ell+N .
$$
The notation for the modules of $W_N$ is that of
[WNModules](WNModules.md), and that for the reductions of Weyl modules is
from [WeylModuleReduction](WeylModuleReduction.md). For an integral weight
$w$ let $M_w$ be the spectral flow of $L_1(\mathfrak{sl}_N)$ by $w$
([AffineModules](AffineModules.md), section 4), in which the vacuum
vector has the weight $w$; $M_0$ is $L_1(\mathfrak{sl}_N)$
(`AffineGeneral.MatrixCurrent.flowModule_zero`). For a dominant weight $\lambda$ let
$F_\lambda$ be the irreducible representation of $\mathfrak{sl}_N$ of
highest weight $\lambda$, and let $\lambda^*_a=-\lambda_{N+1-a}$. The
headline statements are quoted verbatim in
[CosetModulesStatements](CosetModulesStatements.md).

The modules $T_{\mu^*,\lambda^*}$ of this note are, in the notation of
Arakawa and E. Frenkel (AF),
[Quantum Langlands duality of representations of W-algebras](https://arxiv.org/abs/1807.01536),
Compos. Math. 155 (2019) 2235–2262, the modules $T^\kappa_{\lambda,\mu}$ of
$W^\ell(\mathfrak{sl}_N)$, $\kappa=\ell+N$, and in that of Arakawa,
Creutzig and Linshaw (ACL),
[W-algebras as coset vertex algebras](https://arxiv.org/abs/1801.03822),
Invent. Math. 218 (2019) 145–195, the modules
$\mathbf L_\ell(\chi_{\lambda-(\ell+N)\mu})$: the first label here belongs to
the diagonal currents, or to the shift of the character, and the second
one to the Weyl module.

## 1. The coset is W_N at every irrational level

**Reference.** ACL, Theorem 8.7, for simply laced Lie algebras and every
level $k$ with $k+h^\vee\notin\mathbb Q_{\le0}$.

**Proof in Lean.** [TypeACosetReduction](TypeACosetReduction.md), section
6, proves this under the hypothesis that a parameter is not exceptional
for the screening operators. No irrational parameter is
([WeylModuleReduction](WeylModuleReduction.md), section 2), so the coset is
$W_N$ at $\alpha$, by the Miura map, and the Drinfeld–Sokolov reduction of
$V^\ell(\mathfrak{sl}_N)$, at every irrational level
(`DSSln.exists_cosetEquivW_of_irrational`,
`DSSln.exists_cosetEquivDS_of_irrational` in
[TypeACosetIrrational](../VOA/Examples/TypeACosetIrrational.lean)). The
labels of modules below refer to this isomorphism. For $N\ge3$ they depend
on the choice: $J^{[a]}\mapsto-J^{[N+1-a]}$ gives an automorphism of $W_N$
that exchanges $T_{\nu,\nu'}$ with $T_{\nu^*,\nu'^*}$ (this remark is not
used and not proved in Lean).

## 2. The multiplicity spaces and their Miura image

**Reference.** Goddard, Kent and Olive, *Virasoro algebras and coset space
models*, Phys. Lett. B 152 (1985) 88–92, and *Unitary representations of
the Virasoro and super-Virasoro algebras*, Comm. Math. Phys. 103 (1986)
105–119, for $N=2$. ACL, sections 8 and 11, map the multiplicity spaces to
Fock modules of $W_N$ through the semi-infinite cohomology of the upper
triangular loop algebra and Wakimoto modules.

**Proof in Lean.** Let $F$ be an irreducible finite-dimensional
representation of highest weight $\lambda$. The states of
$V^k(\mathfrak{sl}_N)\otimes L_1(\mathfrak{sl}_N)$ act on
$V^k(F)\otimes M_w$ by the products
$(x\otimes y)_{(m)}(u\otimes v)=\sum_jx_{(-j-1)}u\otimes y_{(m+j)}v$. These
are products in the tensor product of the square-zero extensions of
$V^k(\mathfrak{sl}_N)$ by $V^k(F)$ and of $L_1(\mathfrak{sl}_N)$ by $M_w$
([TypeACosetWeylMultiplicity](../VOA/Examples/TypeACosetWeylMultiplicity.lean)).
So $V^k(F)\otimes M_w$ is a module of $C^k$, at every level at which the
library defines $C^k$ as a vertex operator algebra: $k+N+1\ne0$ and
$d(k+N)\notin\{0,N\}$ for every integer $d\ge1$ (`DSSln.cosetWeylModule`
in [TypeACosetWeylModule](../VOA/Examples/TypeACosetWeylModule.lean)). The
*multiplicity space* of a weight $\mu$ is the space of the highest weight
vectors of weight $\mu$ of the diagonal currents of $V^k(F)\otimes M_w$.
It is a submodule for $C^k$, which commutes with the diagonal currents.

A highest weight vector is closed in the Drinfeld–Sokolov complex for the
zero character. The Miura map takes it to the bosons at the level $k+N$
tensored with $M_w$, and the value is a polynomial $P$ in the relative
bosons at the level $\alpha+1$ on $1\otimes v$, where $v$ is an *extremal
vector* of $M_w$, a vector of the lowest energy in its weight space. The
map $u\mapsto P$ intertwines $C^k$ with $W_N$ on the Fock module of
momentum $(\alpha+1)\mu^*-\lambda^*$
([TypeACosetWeylPolynomial](../VOA/Examples/TypeACosetWeylPolynomial.lean)).

At an irrational level this map is injective. A vector with vanishing
Miura image is exact, and an exact vector without ghosts is a sum of images
of the creation modes of the diagonal currents
([GhostAugmentation](../VOA/Examples/GhostAugmentation.lean)). The vectors
killed by the positive modes do not meet the sum of these images: on them
the energy has eigenvalues that are rational after multiplication by
$2(k+N+1)$, and on the images the eigenvalues are such numbers plus
positive integers
([MatrixSingularVectors](../VOA/Examples/MatrixSingularVectors.lean)). For
the same reason the multiplicity space has the graded dimension of the
space of the highest weight vectors of $F\otimes M_w$ for the zero modes,
since $F\otimes M_w$ is another complement of these images
([TypeACosetWeylCount](../VOA/Examples/TypeACosetWeylCount.lean)). By
Weyl's formula it is given by the series with the two labels $\mu^*$ and
$\lambda^*$ of [WNModules](WNModules.md), section 4
([WNTwoLabelHighest](../VOA/Examples/WNTwoLabelHighest.lean)).

## 3. The dimensions of the modules with two labels

**Reference.** The contravariant form of Shapovalov, *On a bilinear form
on the universal enveloping algebra of a complex semisimple Lie algebra*,
Funct. Anal. Appl. 6 (1972) 307–312; I. Frenkel, Huang and Lepowsky, *On
axiomatic approaches to vertex operator algebras and modules*, Mem. Amer.
Math. Soc. 104 (1993), no. 494, for contragredient modules. The formula
for the dimensions is AF, (4.19).

**Proof in Lean.** The image of the multiplicity space contains the vector
$1$, and so the module $T_{\mu^*,\lambda^*}$ that $1$ generates. That it is
not larger is shown with a pairing. The Chevalley involution gives
contravariant pairings of the Weyl modules
([WeylPairing](../VOA/AffineGeneral/WeylPairing.lean),
[ChevalleyDual](../VOA/Examples/ChevalleyDual.lean)) and of $M_w$ with
itself, for every $w$
([LevelOneFlowPairing](../VOA/Examples/LevelOneFlowPairing.lean)), and so
of the multiplicity space with itself. This pairing is nondegenerate
([TypeACosetWeylPairing](../VOA/Examples/TypeACosetWeylPairing.lean)). The
annihilator of the preimage of $T_{\mu^*,\lambda^*}$ is stable under $C^k$.
If it were not zero, it would contain the preimage of $1$, by the theorem
on submodules of Fock modules in
[WeylModuleReduction](WeylModuleReduction.md), section 5
(`Miura.one_mem_of_irrational`). But this vector also lies in the preimage
of $T_{\mu^*,\lambda^*}$, and it has a nonzero pairing with itself, since
it spans the piece of the lowest degree. So the annihilator is zero, and
the image is $T_{\mu^*,\lambda^*}$.

Every irrational parameter $\alpha$ comes from an irrational level $k$, so
at every irrational parameter and for all dominant weights $\nu$, $\nu'$ the
graded dimensions of $T_{\nu,\nu'}$ are the coefficients of the series
with two labels (`Miura.finrank_twoLabelSub` in
[TypeACosetTwoLabelDimension](../VOA/Examples/TypeACosetTwoLabelDimension.lean)).

## 4. The joint kernels at every irrational parameter

**Reference.** ACL, Proposition 7.2, and AF, (3.16) and Theorem 4.3: at
irrational levels the irreducible modules with two labels are joint
kernels of screening operators in Fock modules. (For the algebra itself, at
generic levels, Feigin and E. Frenkel, *Integrals of motion and quantum
groups*, Lecture Notes in Math. 1620 (1996) 349–418,
[arXiv:hep-th/9310022](https://arxiv.org/abs/hep-th/9310022).)

**Proof in Lean.** For a dominant weight $\nu$ the module $T_{\nu,0}$ is
contained in $T_\nu$, the module of the polynomials without the sum of the
bosons that the screening operators with the modes shifted by $\nu$ kill.
The dimensions of $T_{\nu,0}$ are known from section 3 and those of
$T_\nu$ from the reduction with the shifted character
([WeylModuleReduction](WeylModuleReduction.md), section 2), and they
agree. So $T_\nu=T_{\nu,0}$, and this module is irreducible
(`Miura.twoLabelSub_eq_degenerate`,
`Miura.degenerateModule_irreducible_of_irrational` in
[WNJointKernel](../VOA/Examples/WNJointKernel.lean)). By duality
$T^\vee_\nu=T_{0,\nu}$ is irreducible as well. The characters are
restated in [WNDualCharacter](../VOA/Examples/WNDualCharacter.lean): for
both families they are the product of the character of $W_N$ and of the
principal specialization of the character of the irreducible
representation of highest weight $\nu^*$.

## 5. The coset construction and the decomposition

**Reference.** ACL, Theorem 11.1: at an irrational level, for simply laced
$\mathfrak g$, the product of a Weyl module of level $k$ with an
irreducible module of $L_1(\mathfrak g)$ is the direct sum of the Weyl
modules of level $k+1$ tensored with irreducible modules of
$W^\ell(\mathfrak g)$, given by their highest weights, which are joint
kernels of screening operators.

**Proof in Lean.** Let $\lambda$, $\mu$ be dominant weights with
$\sum_i\mu_i=\sum_i\lambda_i+\sum_iw_i$. By sections 2 and 3 the
multiplicity space of $\mu$ in $V^k(F_\lambda)\otimes M_w$ is an
irreducible module of $C^k=W_N$, isomorphic to $T_{\mu^*,\lambda^*}$
(`DSSln.cosetWeylMultModule_irreducible`, `DSSln.nonempty_cosetWeylEquiv`
in [TypeACosetTwoLabels](../VOA/Examples/TypeACosetTwoLabels.lean)). With
the complete reducibility of [AffineModules](AffineModules.md), section 5,
$$
 V^k(F_\lambda)\otimes M_w\cong
 \bigoplus_\mu V^{k+1}(F_\mu)\otimes T_{\mu^*,\lambda^*},
$$
the sum over these $\mu$, as a module of the affine Lie algebra at the
level $k+1$ and of $C^k=W_N$ (`DSSln.exists_cosetWeylDecomposition`). For
$\lambda=0$ the Weyl module is $V^k(\mathfrak{sl}_N)$, and the modules are
the $T_{\mu^*}$ of section 4. The file
[TypeACosetWNModules](../VOA/Examples/TypeACosetWNModules.lean) states both
results for $V^k(\mathfrak{sl}_N)\otimes M_w$
(`DSSln.nonempty_cosetMultEquiv`, `DSSln.exists_cosetDecomposition`).

## 6. The reductions of Weyl modules at every irrational level

**Reference.** AF, Theorem 2.3 and section 4.1 (Theorem 4.3), with the
irreducibility theorem of Arakawa,
[Representation theory of W-algebras](https://arxiv.org/abs/math/0506056),
Invent. Math. 169 (2007) 219–320. The statement was conjectured by Creutzig
and Gaiotto, [Vertex algebras for
S-duality](https://arxiv.org/abs/1708.00875), Comm. Math. Phys. 379 (2020)
785–845, Conjecture 1.5.

**Proof in Lean.** Let $\ell$ be irrational. The dimensions of section 3
are what the criterion of
[WeylModuleReduction](WeylModuleReduction.md), section 4, asks for. So the
reduction of the Weyl module $V^\ell(F_\lambda)$ with a dominant label
$\nu$ is an irreducible module of $W_N$, isomorphic to $T_{\nu,\lambda^*}$
(`DSSln.weylReductionModule_twoLabel` in
[DSSlnTwoLabels](../VOA/Examples/DSSlnTwoLabels.lean)). For $\nu=0$ this is
the joint kernel $T^\vee_{\lambda^*}$ of the dual screening operators
(`DSSln.weylReductionModule_dual`), and for $\lambda=0$ it is $T_\nu$
(`DSSln.shiftedReductionModule_irreducible_and_equiv` in
[DSSlnDegenerate](../VOA/Examples/DSSlnDegenerate.lean)). The Miura map,
along a linear form on $F_\lambda$ with the value $1$ on the highest weight
vector, is a linear isomorphism of the space of the closed vectors of ghost
number zero in the span of the hatted monomials onto $T_{\nu,\lambda^*}$
(`DSSln.exists_miura_weylReduction`).

## 7. Comparison, and duality

**Reference.** Feigin and E. Frenkel, *Duality in W-algebras*, Internat.
Math. Res. Notices 1991, no. 6, 75–82; AF, Theorem 2.2.

**Proof in Lean.** Let $\lambda$, $\mu$ be dominant weights.

* Let $\sum_i\mu_i=\sum_i\lambda_i+\sum_iw_i$. The multiplicity space of
  $\mu$ in $V^k(F_\lambda)\otimes M_w$ and the reduction of
  $V^\ell(F_\lambda)$ with the label $\mu^*$ are isomorphic, compatibly
  with the identification of the coset and of the reduction of
  $V^\ell(\mathfrak{sl}_N)$ with $W_N$ by the Miura maps
  (`DSSln.exists_multiplicity_equiv_weylReduction` in
  [TypeACosetTwoLabelReduction](../VOA/Examples/TypeACosetTwoLabelReduction.lean)).
* Let $(\ell+N)(\ell'+N)=1$. The reductions of $V^\ell(\mathfrak{sl}_N)$
  and $V^{\ell'}(\mathfrak{sl}_N)$ are isomorphic, by the scaling
  $J\mapsto-J/(\ell+N)$ of the bosons (`DSSln.exists_dsDualEquiv` in
  [DSSlnDuality](../VOA/Examples/DSSlnDuality.lean)). If $\ell$ is
  irrational, then under this isomorphism the reduction of
  $V^\ell(F_\lambda)$ with the label $\mu^*$ corresponds to the reduction
  of $V^{\ell'}(F_\mu)$ with the label $\lambda^*$
  (`DSSln.exists_weylReduction_duality` in
  [DSSlnWeylDuality](../VOA/Examples/DSSlnWeylDuality.lean)).

The second statement is Theorem 2.2 of AF for $\mathfrak{sl}_N$. AF give
two proofs. The first writes both sides as joint kernels of screening
operators and compares the kernels for one simple root at a time (section
3). The second (section 4.1) has the form of the proof here: both
reductions are irreducible modules with given highest weights (Theorem
4.3), and the scaling of the bosons exchanges the weights (Lemma 4.2). AF
obtain Theorem 4.3 from resolutions by Wakimoto modules and Arakawa's
irreducibility theorem; here it comes from the dimensions of section 3 and
the bound for the fundamental modules.

## What is not proved

* Rational levels, apart from the constructions and the duality of the
  algebras (`DSSln.exists_dsDualEquiv`). AF, section 4.4, show that duality
  does not exchange the labels of the modules at some rational levels,
  already for $\mathfrak{sl}_2$. The minimal models, with the simple
  quotients at admissible levels, are not treated.
* That the modules $M_w$ are all the irreducible modules of
  $L_1(\mathfrak{sl}_N)$.
* A description of $T_{\nu,\nu'}$ as a joint kernel of screening operators
  if both labels are not zero.
* Other simply laced Lie algebras.
* The decomposition as an extension of vertex algebras, fusion rules, and
  the tensor categories of modules.
