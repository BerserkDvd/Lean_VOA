# Commutants and diagonal cosets

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This guide pairs the main Lean declarations with their mathematical
antecedents. **Reference** identifies earlier results or methods.
**Proof in Lean** describes the argument implemented here. The
comparisons identify specific proof steps for further review. They
make no claim of priority.

## 1. Commutants and conformal restriction

**Reference.** Goddard, Kent and Olive,
[Virasoro algebras and coset space models](https://doi.org/10.1016/0370-2693(85)91145-1)
(1985), give the difference of stress tensors. Frenkel and Zhu,
*Vertex operator algebras associated to representations of affine and
Virasoro algebras*, Duke Math. J. 66 (1992), 123–168, give the VOA
commutant construction. See also Creutzig and Linshaw,
[Cosets of affine vertex algebras inside larger structures](https://arxiv.org/abs/1407.8512),
sections 1–2.

**Proof in Lean.** Start with a set of states `S`.
[ModeCommutant](../VOA/Core/ModeCommutant.lean) identifies vanishing of
nonnegative products with commutation of all modes.
`commutant_iterProdSpan` allows testing on generators alone.
[CosetVOA](../VOA/Core/CosetVOA.lean) separates this vertex subalgebra
from the choice of conformal vector. Given a Virasoro vector in the
bicommutant whose difference from the ambient stress tensor lies in the
commutant, `Denominator.coset` constructs the VOA and computes its
charge. The inclusion preserves the vertex products. Its source uses
the difference stress tensor.

For example, equality of singular products on the test set suffices
to obtain a coset of the expected charge.

~~~lean
import VOA.Core.CosetVOA

open VOA VOA.ModeCommutant

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {S : Set V} {d : V} {c : ℂ}

example (hd : d ∈ iterProdSpan W S) (hv : IsVirasoroVector W d c)
    (h : ∀ a ∈ S, ∀ n : ℤ, 0 ≤ n →
      W.smul d n a = W.smul W.conformalVector n a) :
    ∃ C : VertexOperatorAlgebra (commutant W S),
      C.centralCharge = W.centralCharge - c ∧
      IsVOAHom C W (commutant W S).subtype := by
  have D := Denominator.of_generators hd hv h
  exact ⟨D.coset, D.centralCharge, D.isVOAHom_subtype⟩
~~~

For a concrete test, [HeisenbergCoset](../VOA/Examples/HeisenbergCoset.lean)
removes one boson and calculates the products of the surviving currents.
The [classification comparison](../VOA/Classification/COne/HeisenbergCoset.lean)
and [subalgebra comparison](../VOA/Modularity/SubalgebraRestriction.lean)
connect this construction to the existing definitions.

## 2. Reconstruction from vacuum moments

**Reference.** Gaberdiel and Goddard,
[Axiomatic conformal field theory](https://arxiv.org/abs/hep-th/9810019),
sections 2 and 4, construct state spaces from amplitudes, quotient
out vectors invisible to all amplitudes and discuss equivalence of
theories. The approach here uses algebraic mode coefficients, with
no analytic completion. For reconstruction of fields from mutually
local generators see Kac, *Vertex Algebras for Beginners*, 2nd ed.,
§4. The word pairing below has a separate
linear-algebra precedent in the Hankel matrix of a noncommutative
series, as in Berstel and Reutenauer, *Noncommutative Rational Series
with Applications*. No finite Hankel rank is assumed here.

**Proof in Lean.** For an existing VOA with marked states, record the
vacuum coefficient of each word of integer modes. The column indexed
by a word $v$ has entries $m(uv)$ for all prefixes $u$. Equality of
the scalar data identifies the column spaces. The VOA step in
[MomentQuotient](../VOA/Core/MomentQuotient.lean) shows that the
kernel of all probes is the maximal graded ideal when the marks are
cyclic in the simple quotient. `reconstruct_quotients` gives the unique
marked isomorphism. Preserving the conformal vector requires the
corresponding mark or a separate argument.

[MomentFamily](../VOA/Core/MomentFamily.lean) allows different carriers
and a different determining set for each word. The [charge-zero example](../VOA/Examples/VirasoroMoments.lean)
shows why the quotient matters. All probes miss the nonzero stress
tensor of the universal charge-zero Virasoro VOA.

## 3. The diagonal Virasoro theorem

Write $C^k$ and $C_k$ for the diagonal nonnegative-current kernels in
$V^k(\mathfrak g)\otimes L_1(\mathfrak g)$ and
$L_k(\mathfrak g)\otimes L_1(\mathfrak g)$ respectively.

**Reference.** For $\mathfrak g=\mathfrak{sl}_2$, see Goddard, Kent and
Olive, [Unitary representations of the Virasoro and super-Virasoro
algebras](https://doi.org/10.1007/BF01464283) (1986), and Kac and
Wakimoto, *Branching functions for winding subalgebras and tensor
products*, Acta Appl. Math. 21 (1990), 3–39, for admissible branching.
Arakawa, Creutzig and Linshaw (ACL),
[W-algebras as coset vertex algebras](https://arxiv.org/abs/1801.03822),
Main Theorems 1 and 2, give the simple admissible and universal
simply laced identifications. See ACL, sections 2 and 12, and
[Creutzig and Linshaw, §8](https://arxiv.org/abs/1407.8512) for the
energy and quotient arguments.

**Proof in Lean.** For $k+2\ne0$ and $k+3\notin\mathbb Q_{\le0}$,
[Sl2VirasoroCoset](../VOA/Examples/Sl2VirasoroCoset.lean) identifies
$C^k$ with the universal Virasoro VOA and $C_k$ with its simple
quotient at $c=1-6/((k+2)(k+3))$. The universal condition here differs
from ACL's $k+2\notin\mathbb Q_{\le0}$. For example, at $k=-5/2$
the first shift is $-1/2$ and the diagonal shift is $1/2$. The Lean
theorem applies at this level and gives $c=25$. This comparison is
specific to the stated hypotheses of ACL Main Theorem 2. The Lean
statements concern vacuum VOAs. They do not classify modules.

The upper bound uses diagonal coinvariants and cancellation between
two Cartan charges. The lower bound detects leading symbols of
Sugawara words using [Li's filtration](https://arxiv.org/abs/math/0409140).
[Sl2CosetSimplicity](../VOA/Examples/Sl2CosetSimplicity.lean) gets
the vacuum into a nonzero ideal by projecting the span of field
coefficients, then splitting inputs by diagonal energy.

## 4. The normalized cubic in the diagonal sl₃ coset

**Reference.** Zamolodchikov,
[Infinite additional symmetries in two-dimensional conformal quantum
field theory](https://doi.org/10.1007/BF01036128) (1985), gives the
$W_3$ products. See Bais, Bouwknegt, Surridge and Schoutens,
[Coset construction for extended Virasoro algebras](https://doi.org/10.1016/0550-3213(88)90632-3)
(1988), and [Bouwknegt and Schoutens, Chapter 7](https://arxiv.org/abs/hep-th/9210010)
for the Casimir construction. [Arakawa and Jiang](https://doi.org/10.1007/s11425-017-9161-7)
treat the simple $\mathfrak{sl}_3$ coset at positive integral levels.

**Proof in Lean.** The invariant cubic is constructed inside the tensor
product. [SpinThreeProducts](../VOA/Examples/SpinThreeProducts.lean)
recognizes the normalized singular products from Ward identities and
a low-weight dimension bound. [Sl3CosetVOA](../VOA/Examples/Sl3CosetVOA.lean)
distinguishes the products from the all-grade ordered basis.
`exists_presentation` has a countable exceptional set. In particular
the normalized formula cannot be specialized through $22+5c=0$.

## 5. Corrected currents and fermions

**Reference.** The Casimir approach predates the uniform coset
theorem. For explicit higher-spin calculations see, for example,
[Ahn's spin-four coset calculation](https://arxiv.org/abs/1111.0091).
For explicit highest-weight vectors in rank-one GKO branching see
[Bershtein, Feigin and Trufanov](https://arxiv.org/abs/2404.14350).
[Creutzig and Linshaw](https://arxiv.org/abs/1407.8512), sections 6–7, explain
the passage from deformable affine cosets to invariant algebras at
large level.

**Proof in Lean.** [AffineMatrixLift](../VOA/Examples/AffineMatrixLift.lean)
solves a recursion for the nonnegative modes.
[MatrixEndpointPair](../VOA/Examples/MatrixEndpointPair.lean) contracts
two dual matrix families. The unwanted diagonal-current terms cancel.
The output is a specified field in each weight, including a multiple of
the coset stress tensor in weight two. This is a choice of generators,
with its own denominators.

[FermionSimpleQuotient](../VOA/Examples/FermionSimpleQuotient.lean)
relates the corrected fermion bilinears to those fields. Mode
intertwining holds on the current-generated subspace. The extension to
the rest of Fock space is a linear extension. The comparison at infinite
level is coefficientwise.

These constructions use the matrix model `MatrixCurrent.data` of
$\mathfrak{sl}_N$, while the cubic of the previous section uses `sl3Data`.
[Sl3ModelComparison](../VOA/Examples/Sl3ModelComparison.lean) proves that
the two universal affine vertex operator algebras for $N=3$ are equal and
that their simple quotients are identified by a conformal isomorphism.
The two diagonal cosets and their generators of spin three are not
compared.

## 6. Level-one singlets

**Reference.** Frenkel, Kac, Radul and Wang,
[$W_{1+\infty}$ and $W(\mathfrak{gl}_N)$ with central charge $N$](https://arxiv.org/abs/hep-th/9405121),
sections 4–5, already identify the horizontal invariants of the basic
module and compute the free character in the traceless case.
The trace direction accounts for the difference between the
$\mathfrak{gl}_N$ and $\mathfrak{sl}_N$ counts.

**Proof in Lean.** The [multiplicity formula](../VOA/Representation/MatrixMultiplicity.lean)
is the trivial-representation case of Weyl character extraction.
The implementation pairs a trace recurrence with the Vandermonde
polynomial and inverts the Casimir on its image.
[CartanSectors](../VOA/Examples/CartanSectors.lean) counts actual
oscillators above each momentum ground. The count and the independent
leading-symbol bound meet in
[FreeSingletBasis](../VOA/Examples/FreeSingletBasis.lean).
The resulting basis uses the specified trace words with any fixed
choice of order for each multiset.

## 7. Type A generators and the quotient

**Reference.** In [ACL](https://arxiv.org/abs/1801.03822), the
principal reduction level $\ell$ and the first affine level $k$ obey
$\ell+N=(k+N)/(k+N+1)$. Main Theorem 2 identifies the universal
coset for $k+N\notin\mathbb Q_{\le0}$. Main Theorem 1 identifies
the simple coset for admissible $k$. The first-vacuum coefficient
test is related to the highest-weight coefficient argument for
intertwiners in [Etingof and Schiffmann, §2.1](https://arxiv.org/abs/math/9908064).

**Proof in Lean.** For $N=n+2$, the type `TraceLevel n` requires
$k+1+N\ne0$ and $m(k+N)\notin\{0,N\}$ for all positive integers $m$.
[TracePositiveDescent](../VOA/Examples/TracePositiveDescent.lean)
proves a free ordered basis in $C^k$, strong generation of $C_k$ and
a surjection preserving the spins $2,\ldots,N$. The proof compares
leading terms of actual trace words with the singlet count. The
kernel is detected by taking the first vacuum coefficient.
[TraceSimplicity](../VOA/Examples/TraceSimplicity.lean) also proves
simplicity of $C_k$ and the scalar word test for the maximal ideal
when $\operatorname{Re}(k+1+N)>0$.

The level conditions apply to this choice of currents. The two cosets
are defined intrinsically. These statements leave comparison with a
separately constructed Drinfeld–Sokolov reduction open in Lean.

## 8. The first relation at positive integral level

**Reference.** Creutzig and Linshaw,
[Trialities of W-algebras](https://arxiv.org/abs/2005.10234), §3,
Lemma 3.3 and Corollary 3.7(2) in the arXiv text, give the lowest
singular weight $(u-N+1)(v-N+1)$ for the universal principal algebra
at $\ell+N=u/v$ with $u,v\ge N$ coprime. The proof applies exact
reduction to the affine ideal and describes the reduced ideal as
generated by a highest-weight vector. With $u=k+N$ and $v=k+N+1$
this gives $(k+1)(k+2)$.
The weight and single-generator conclusion therefore have prior
representation-theoretic explanations.

For explicit singular vectors see Ridout, Siu and Wood,
[Singular vectors for the $W_N$ algebras](https://arxiv.org/abs/1711.10804).
They use screening operators and Jack symmetric functions in Fock
modules. The question addressed here is how to express the vacuum
relation in the chosen generators of a diagonal coset.

A close precedent for the **proof strategy** is the passage from an
affine ideal to a parafermion ideal in
[Dong, Lam, Wang and Yamada, Theorem 4.2(1)](https://arxiv.org/abs/0904.2758)
and [Dong and Wang, Proposition 4.4 in the arXiv version](https://arxiv.org/abs/0909.3872).
Their commutant removes a Heisenberg algebra. They use a zero-weight
representative of the affine root string, generate the ambient ideal,
then restrict to the commutant. The cyclic span by single modes also
appears in Dong and Mason, *On quantum Galois theory*, Corollary 4.2.

**Proof in Lean.** In the diagonal coset the corresponding representative
uses the second factor and the diagonal energy operator. For $q=k+1$,
choose a matrix root $e$ and its opposite $f$. Set
$$
 y_q=e_{-1}^{q} f_{-(2q-1)}\cdots f_{-3}f_{-1}\mathbf1.
$$
[MatrixGroundProbe](../VOA/Examples/MatrixGroundProbe.lean) evaluates
$\langle0|L_2 L_4\cdots L_{2q} y_q\rangle=q!$.
[TraceRootNormalization](../VOA/Examples/TraceRootNormalization.lean)
shows the invariant representative of $\mathbf1\otimes y_q$ is
independent of the ordered root pair, including its scalar.
[TraceNullFormula](../VOA/Examples/TraceNullFormula.lean) expresses it
in any ordered trace basis by finite determinants.

[TraceIdeal](../VOA/Examples/TraceIdeal.lean) recovers the affine
generator inside the ambient field image and projects inputs along
the image of diagonal energy. The full kernel is the span of integer
trace-mode words on this vector. The normalization, the coefficient
extraction and the return from the tensor ideal to diagonal invariants
are the specific steps to compare with earlier constructions.

## 9. Admissible parameters and exceptional cases

**Reference.** Write $k+N=p/r$ in lowest terms with $p\ge N$ and
$r>0$. Then $(u,v)=(p,p+r)$ in the principal formula above.
For the affine input see [Kac and Wakimoto, Corollary 1](https://doi.org/10.1073/pnas.85.14.4956)
and [Arakawa, Proposition 6.14](https://arxiv.org/abs/1207.4276).
For the orbit restriction behind the weight test see
[Kac and Kazhdan](https://doi.org/10.1016/0001-8708(79)90066-5).
For the Lee–Yang coincidence, [Linshaw, Theorem 9.2](https://arxiv.org/abs/1710.02275)
gives the isomorphism between simple principal algebras of different
ranks. Taking matrix sizes $3$ and $2$ gives shifted reduction levels
$3/5$ and $2/5$. By ACL the corresponding diagonal affine levels
are $-3/2$ and $-4/3$.

**Proof in Lean.** For $p>N$,
[TraceAdmissible](../VOA/Examples/TraceAdmissible.lean) proves
regularity, the conformal quotient, simplicity and the central charge.
Put $a=p-N+1$, $d=a(a+r)$. Given a generator of the affine ideal of
grade $ar$ and weight $a$ times a root, the
[sector bound](../VOA/Examples/TraceIdealBounds.lean) gives
$$
 J_m=0\quad(m<d),\qquad
 \dim J_{d+t}\le [x^t]\prod_{j\ge1}(1-x^j)^{-(N-1)} .
$$
Here $J$ denotes the maximal graded ideal of $C^k$.
[AdmissibleIdeal](../VOA/Examples/AdmissibleIdeal.lean) proves
`admissible_presentation` **assuming** `RootGenerator` and `GroundTest`.
The latter asks for recovery of the nonzero affine generator as a right
coefficient of a projected tensor at degree $d$. Neither input is
instantiated in Lean, at any level, and the second is not a statement
from the literature. For $r=1$ the conclusion is proved without them
in `admissible_presentation_one`, from the integral theorem of the
previous section. The arithmetic lemma `LinkedTranslation.energy` alone
does not establish linkage.

At $p=N$ the normalized recursion has a pole in its defining scalar
inverse. [Sl3LeeYang](../VOA/Examples/Sl3LeeYang.lean) handles the
specific level $k=-3/2$ by computing the projected weight-four relation
$(5L_{-2}^2-3L_{-4})\mathbf1=0$. It identifies the simple coset
with the Lee–Yang VOA and the corresponding $\mathfrak{sl}_2$ coset
at $-4/3$. The calculation also proves directly that the cubic vanishes
in the simple coset. This agrees with the principal first-null weight
three at $(u,v)=(3,5)$.
