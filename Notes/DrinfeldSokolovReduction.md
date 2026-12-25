# The Drinfeld–Sokolov reduction of affine 𝔰𝔩_N and the Miura algebra

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This guide pairs the main Lean declarations with their mathematical
antecedents. **Reference** identifies earlier results or methods.
**Proof in Lean** describes the argument implemented here. The
comparisons identify specific proof steps for further review. They
make no claim of priority.

Throughout, $N=n+2\ge2$, the level $\ell$ satisfies $\ell+N\ne0$, and
$\alpha=\ell+N-1$, so that $\alpha+1=\ell+N\ne0$. The headline
statements are quoted verbatim in
[DrinfeldSokolovStatements](DrinfeldSokolovStatements.md).

## 1. The Miura algebra and W_N

**Reference.** Fateev and Lukyanov, *The models of two-dimensional
conformal quantum field theory with Z_n symmetry*, Int. J. Mod. Phys.
A 3 (1988), 507–520, construct $W_N$ in free bosons through the quantum
Miura transformation. Their boson has $N-1$ components, along the
weights of the vector representation of $\mathfrak{sl}_N$.

**Proof in Lean.** Take $N$ free bosons $J^{[1]},\dots,J^{[N]}$ at
level $\alpha+1$; in Lean, $J^{[a]}$ is the boson `a - 1 : Fin N`.
They are not rescaled, so no square root of the level appears. [MiuraGenerators](../VOA/Examples/MiuraGenerators.lean)
defines the coefficients $W^{(r)}$ of
$$
 (\alpha\partial-J^{[1]})\cdots(\alpha\partial-J^{[N]})
 =\sum_{r=0}^{N}(-1)^r(\alpha\partial)^{N-r}W^{(r)},
$$
expanded with the derivatives on the left, as polynomials in the
oscillators, by appending one boson at a time. The vertex operator
subalgebra they generate, `Miura.algebra`, is the definition of
$W_N\times$Heisenberg used here. The background charge `Miura.lam` is
chosen so that the conformal vector of the bosons is a combination of
$W^{(1)}W^{(1)}$, $\partial W^{(1)}$ and $W^{(2)}$
(`Miura.conformalVector_eq` in
[MiuraWAlgebra](../VOA/Examples/MiuraWAlgebra.lean)), so the conformal
vector adds nothing to what the $W^{(r)}$ generate.

The current $W^{(1)}=\sum_a J^{[a]}$ is primary, of level
$N(\alpha+1)$. By the coset construction of
[CosetVOA](../VOA/Core/CosetVOA.lean), with the Heisenberg denominator
of [HeisenbergDenominator](../VOA/Core/HeisenbergDenominator.lean), its
commutant is a vertex operator algebra of central charge
$$
 c=(N-1)\Bigl(1-\frac{N(N+1)\alpha^2}{\alpha+1}\Bigr).
$$
This commutant, `Miura.wAlgebra`, is the definition of $W_N$ used here:
the $N$ bosons add the Heisenberg current $W^{(1)}$ to the $N-1$
components of Fateev and Lukyanov, and the commutant removes it.
That the $W^{(r)}$ strongly generate, and that the Miura algebra is the
tensor product of $W_N$ with a Heisenberg algebra, are not proved.

## 2. The Drinfeld–Sokolov complex

**Reference.** Feigin and Frenkel, *Quantization of the
Drinfeld–Sokolov reduction*, Phys. Lett. B 246 (1990), 75–81, define
$W_N$ as the BRST cohomology of $V^\ell(\mathfrak{sl}_N)$ tensored with
one pair of charged fermions for every positive root, with the
principal character. Kac, Roan and Wakimoto,
[Quantum reduction for affine superalgebras](https://arxiv.org/abs/math-ph/0302015)
(2003), give the complex in general.

**Proof in Lean.** [DSSlnComplex](../VOA/Examples/DSSlnComplex.lean)
works with data in any `SuperVertexAlgebra` with a translation operator
under which every field is covariant: currents $J_{rs}$ with the
products of $\mathfrak{sl}_N$ at level $\ell$, and charged fermions
$b_{rs}$ of weight one and $c^{rs}$ of weight zero, $r<s$, that commute
with them. Matrix indices run from $0$ to $N-1$, as in
Lean's `Fin N`. For a number $\chi$, put $\chi_{r,r+1}=\chi$ and $\chi_{rs}=0$ otherwise. The BRST current is
$$
 q=\sum_{r<s}(J_{rs}+\chi_{rs})\,c^{rs}-\sum_{i<j<k}c^{ij}c^{jk}b_{ik},
$$
and its zero mode $Q$ squares to zero (`DSSln.Data.Q_sq`).
[BRSTDifferential](../VOA/Core/BRSTDifferential.lean) takes the
cohomology of an odd derivation of all products of square zero. Unlike
`BRST.BRSTComplex`, it does not ask the differential to preserve the
conformal weight grading: the Drinfeld–Sokolov differential does not.
The cohomology gets a vacuum and products. A linear map that
intertwines two differentials induces a map of the cohomologies, which
preserves the vacuum and the products when the map does. The cohomology
is not given the structure of a vertex algebra.

[DSSlnAffine](../VOA/Examples/DSSlnAffine.lean) realizes the data in
$V^\ell(\mathfrak{sl}_N)\otimes(bc)^{N(N-1)/2}$, built from
`AffineGeneral.MatrixCurrent.data` and `ComplexFermion.fock`, and
`DSSln.dsDifferential` is the differential at $\chi=1$.

## 3. The cohomology

**Reference.** De Boer and Tjin,
[The relation between quantum W algebras and Lie algebras](https://arxiv.org/abs/hep-th/9302006),
Commun. Math. Phys. 160 (1994), 317–332, compute the cohomology by
pairing generators of the complex with their differentials. Arakawa and
Molev,
[Explicit generators in rectangular affine W-algebras of type A](https://arxiv.org/abs/1403.1017),
Lett. Math. Phys. 107 (2017), 47–59, give generators as the
coefficients of a column determinant.

**Proof in Lean.** [DSSlnWords](../VOA/Examples/DSSlnWords.lean)
replaces the currents $J_{rs}$, $r\ge s$, by their sums along the
diagonals: the partial sums $\sum_{s\le i}J_{s+p,s}$, $p\ge0$,
$i+p\le N-2$, and the full sums $\sum_sJ_{s+p,s}$, $p\ge1$. When the
diagonal currents add up to zero, these span the same space. The
complex is *freely generated* (`DSSln.Data.Free` in
[DSSlnKoszul](../VOA/Examples/DSSlnKoszul.lean)) when the diagonal
currents add up to zero and the ordered monomials in the creation modes
of the currents $J_{ij}$, $i<j$, of these sums and of the charged
fermions are a basis. [DSSlnFree](../VOA/Examples/DSSlnFree.lean)
proves this for $V^\ell(\mathfrak{sl}_N)\otimes(bc)^{N(N-1)/2}$ at every
level $\ell\ne-N$, from the PBW basis of the vacuum module and
[ComplexFermionGeneration](../VOA/Examples/ComplexFermionGeneration.lean).

The *hatted currents* of [DSSlnHat](../VOA/Examples/DSSlnHat.lean) are
$$
 \hat J_{rs}=J_{rs}+\sum_k b_{rk\,(-1)}c^{sk}-\sum_i b_{is\,(-1)}c^{ir}.
$$
[DSSlnGenerators](../VOA/Examples/DSSlnGenerators.lean) defines the
column determinants: `Dseq i` is the determinant of the rows and columns
$i,\dots,N-1$ of the matrix with $\sigma+\hat J_{ii}$ on the diagonal,
the hatted currents $\hat J_{ji}$ below it and $-1$ just above it,
where $\sigma=\alpha\tau$ and $\tau v=\partial v+v\tau$, expanded along
the first column as a polynomial in $\sigma$. Its differential
is a combination of the smaller determinants, so the coefficients of
the full determinant are closed (`DSSln.Data.Q_Dseq_zero`).

[DSSlnKoszul](../VOA/Examples/DSSlnKoszul.lean) shows that, for a freely
generated complex, the ordered monomials in the creation modes of the
coefficients of $\sigma^{N-2},\dots,\sigma^0$ in the full determinant
are linearly independent and that their classes are a basis of the
cohomology (`DSSln.Data.wState_li`, `DSSln.Data.cohEquiv`). Two triangular
changes of basis
([TriangularBasis](../VOA/Core/TriangularBasis.lean),
[DSSlnLeading](../VOA/Examples/DSSlnLeading.lean)) bring the complex to
a form in which the differential pairs letters exactly
([KoszulSlots](../VOA/Core/KoszulSlots.lean)). First it pairs each
$b_\lambda$ with its differential, and reduces the problem to the span
of the monomials in the hatted currents of the lower triangular
matrices and the ghosts $c$. There it pairs the remaining hatted
currents with their differentials, and the coefficients of the column
determinant are left over. The leading terms are compared through the
filtration by the rank of creation words
([RankedWords](../VOA/Examples/RankedWords.lean)). No condition on the
level is needed for this step.

## 4. The Miura map

**Reference.** Feigin and Frenkel (1990, above) map the reduction to
free bosons by the Miura map. See also Arakawa,
[Representation theory of W-algebras](https://arxiv.org/abs/math/0506056),
Invent. Math. 169 (2007), 219–320.

**Proof in Lean.** [DSSlnMiura](../VOA/Examples/DSSlnMiura.lean)
defines the Miura map on the span of the hatted monomials. The diagonal
hatted current $\hat J_{tt}$, $0\le t\le N-1$, goes to the centred boson
$$
 Y_{N-t}=J^{[N-t]}-\frac1N\sum_bJ^{[b]}.
$$
A monomial in the creation modes of the sums $\sum_{t\le i}\hat J_{tt}$
goes to the same monomial in the creation modes of their images, and
every other hatted monomial goes to zero. The span of the hatted
monomials is stable under the differential, and the Miura map kills the
differential of each of its elements (`DSSln.Data.miura_Q`), by the
principal grading of [DSSlnGrading](../VOA/Examples/DSSlnGrading.lean).
It takes the coefficient of $\sigma^{N-k}$ in the column determinant to
the coefficient $U_k$ of $t^{N-k}$ in
$$
 (t+\alpha\partial+Y_N)\cdots(t+\alpha\partial+Y_1)\,1
$$
(`DSSln.Data.miura_Wgen` in
[DSSlnMiuraImage](../VOA/Examples/DSSlnMiuraImage.lean), with
[MiuraStep](../VOA/Core/MiuraStep.lean)).

On the cohomology the map preserves the vacuum and all the products
(`DSSln.Data.miuraCoh_vacuum`, `DSSln.Data.miuraCoh_smul` in
[DSSlnMiuraProducts](../VOA/Examples/DSSlnMiuraProducts.lean)): it
intertwines the modes of the diagonal hatted currents with those of the
bosons ([DSSlnMiuraDiag](../VOA/Examples/DSSlnMiuraDiag.lean)), and the
property passes to normally ordered products
([IntertwinedOnSubspaces](../VOA/Examples/IntertwinedOnSubspaces.lean)).
It is injective (`DSSln.Data.miuraCoh_injective` in
[DSSlnMiuraInjective](../VOA/Examples/DSSlnMiuraInjective.lean)): the
leading symbols of the $U_k$ are, up to nonzero factors, the elementary
symmetric functions of the centred jets
([DSSlnMiuraSymbols](../VOA/Examples/DSSlnMiuraSymbols.lean)), whose
coefficients are algebraically independent
([ElementarySymmetricJets](../VOA/Commutative/ElementarySymmetricJets.lean)).
Only $\ell+N\ne0$ is used.

## 5. The image is W_N

**Proof in Lean.** [DSSlnMiuraCommutant](../VOA/Examples/DSSlnMiuraCommutant.lean)
identifies the image $A$ of the cohomology with `Miura.wAlgebra`. The
$U_k$ commute with $W^{(1)}$, because the centred bosons do. Writing
each boson as its centred part plus the mean of the bosons expresses
the Miura generators through the $U_k$ and polynomials in the modes of
the mean, and conversely
([MiuraStep](../VOA/Core/MiuraStep.lean),
[DSSlnMiuraGen](../VOA/Examples/DSSlnMiuraGen.lean)). So $A$ lies in
$W_N$. For the other inclusion, let $B$ be the span of the products of
a polynomial in the modes of the mean with an element of $A$. The modes
of $W^{(1)}$ and of the elements of $A$ preserve $B$, and the Miura
generators are sums of products of such states, so the whole Miura
algebra lies in $B$ ([ModeStabilizer](../VOA/Core/ModeStabilizer.lean)).
An element of $B$ that commutes with $W^{(1)}$ is fixed by the
retraction onto the centred bosons, which maps $B$ to $A$
([MiuraSumBoson](../VOA/Examples/MiuraSumBoson.lean),
[PartialDerivatives](../VOA/Commutative/PartialDerivatives.lean)).
Hence $W_N$ lies in $A$.

[DSSlnWAlgebra](../VOA/Examples/DSSlnWAlgebra.lean) assembles the
headline: for $N=n+2$ and $\ell+N\ne0$, the Miura map induces a linear
isomorphism from the cohomology of `DSSln.dsDifferential` onto
`Miura.wAlgebra` at $\alpha=\ell+N-1$ that preserves the vacuum and all
the products (`DSSln.dsCohEquivW`, `DSSln.exists_dsCohEquivW`).

## What is not proved

* A vertex algebra structure on the cohomology itself: the conformal
  vector, the grading and locality are not transported. They are those
  of $W_N$ through the isomorphism.
* That the $W^{(r)}$ strongly generate $W_N\times$Heisenberg, and the
  splitting of the Miura algebra as $W_N$ tensored with a Heisenberg
  algebra.
* The critical level $\ell=-N$. The characterization of $W_N$ by
  screening operators is in
  [TypeACosetReduction](TypeACosetReduction.md), section 2, outside a
  countable set of parameters, and in
  [WeylModuleReduction](WeylModuleReduction.md), section 2, at every
  irrational one.
* Other nilpotents and other Lie algebras. (The reductions of Weyl
  modules are in [WeylModuleReduction](WeylModuleReduction.md).)
