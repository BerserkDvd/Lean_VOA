# Headline statements

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

LeanVOA documents each result by its mathematical statement, the Lean
declaration copied verbatim, and a dictionary between the two. This
file does the same for the headline results on commutants and diagonal
cosets. It accompanies the literature note and serves as review material
for a book chapter.

Each entry has four parts.

* **Mathematics.** The statement in ordinary notation.
* **Lean.** The declarations, quoted verbatim from the named file up to
  the start of the proof. Each quotation is checked against its source.
* **Dictionary.** What each Lean term means and where the Lean statement
  is stronger, weaker or differently phrased.
* **Status.** The comparison with the literature, what is not claimed,
  and where the hypotheses are instantiated. Witness names refer to
  [the non-vacuity probe](../scripts/audit/CosetHeadlineNonVacuity.lean).

Section numbers follow the literature note, and sections 6 and 7
are treated together. Every declaration quoted here is in the axiom
audit and depends on `propext`, `Classical.choice` and `Quot.sound` only.

## Conventions

* `VertexOperatorAlgebra V` is LeanVOA's vertex operator algebra of CFT
  type on the complex vector space `V`: an integer grading with finite
  dimensional pieces, $V_n=0$ for $n<0$, $V_0=\mathbb C\mathbf 1$, and a
  conformal vector with central charge `centralCharge`. A term of this
  type carries all of these properties.
* `W.smul a n b` is the product $a_{(n)}b$ and `mode (W.Y a) n` is the
  operator $a_{(n)}$. `W.L n` is $\omega_{(n+1)}$.
* `IsVOAHom V T φ` says that the linear map `φ` sends the vacuum to the
  vacuum and intertwines all products. It does **not** include the
  conformal vector. Whenever a map is conformal, the statement has a
  separate clause for it.
* `W.IsIdeal I` is closure under $u_{(n)}$ for all $u$ and $n$.
  `W.IsSimple` says $W\ne0$ and the only ideals are $0$ and $W$.
  `maxGradedIdeal W` is the largest graded ideal without the vacuum and
  `maxQuotientVOA W` is the quotient by it.
* A statement of the form `∃! e : A ≃ₗ[ℂ] B, …` gives a linear
  isomorphism with the listed properties and its uniqueness among linear
  isomorphisms with those properties.

## 1. Commutants and the coset VOA

**Mathematics.** Let $W$ be a vertex operator algebra with conformal
vector $\omega$ and central charge $c_W$, and let $S\subset W$ be any
set. Put
$$
 C(S)=\{x\in W\mid a_{(n)}x=0\text{ for all }a\in S,\ n\ge0\}.
$$
Let $d\in W$ and $c\in\mathbb C$ be such that $d$ lies in the span of
the iterated products $s^1_{(-m_1)}\cdots s^r_{(-m_r)}\mathbf 1$ with
$s^i\in S$ and $m_i\ge1$, the operators $d_{(n+1)}$ satisfy the Virasoro
relations of central charge $c$, and $d_{(n)}a=\omega_{(n)}a$ for all
$a\in S$ and $n\ge0$. Then $C(S)$, with the vacuum and products of $W$,
the grading $C(S)\cap W_n$ and the conformal vector $\omega-d$, is a
vertex operator algebra of central charge $c_W-c$. The inclusion
$C(S)\to W$ preserves the vacuum and all products.

**Lean.**

Source: [VOA/Core/ModeCommutant.lean](../VOA/Core/ModeCommutant.lean)

~~~lean
/-- States whose OPE with every member of `S` is regular. -/
def commutant : Submodule ℂ V where
  carrier := {x | ∀ a ∈ S, ∀ n : ℤ, 0 ≤ n → W.smul a n x = 0}
~~~

Source: [VOA/Core/CosetVOA.lean](../VOA/Core/CosetVOA.lean)

~~~lean
/-- The vector `d` plays the role of the subalgebra stress tensor in a coset.
It may be any Virasoro vector with the stated commutation properties. -/
structure Denominator (W : VertexOperatorAlgebra V) (S : Set V) (d : V) (c : ℂ) : Prop where
  commutes : d ∈ commutant W (commutant W S : Set V)
  virasoro : IsVirasoroVector W d c
  difference_mem : W.conformalVector - d ∈ commutant W S
~~~

Source: [VOA/Core/CosetVOA.lean](../VOA/Core/CosetVOA.lean)

~~~lean
/-- It suffices to check the singular products on a generating set. -/
theorem of_generators (generated : d ∈ iterProdSpan W S) (virasoro : IsVirasoroVector W d c)
    (agreement : ∀ a ∈ S, ∀ n : ℤ, 0 ≤ n → W.smul d n a = W.smul W.conformalVector n a) :
    Denominator W S d c := by
~~~

Source: [VOA/Core/CosetVOA.lean](../VOA/Core/CosetVOA.lean)

~~~lean
/-- The conformal coset with the inherited grading and state-field map. -/
noncomputable def coset : VertexOperatorAlgebra (commutant W S) :=
~~~

Source: [VOA/Core/CosetVOA.lean](../VOA/Core/CosetVOA.lean)

~~~lean
@[simp] theorem centralCharge : h.coset.centralCharge = W.centralCharge - c := rfl
~~~

Source: [VOA/Core/CosetVOA.lean](../VOA/Core/CosetVOA.lean)

~~~lean
/-- The inclusion preserves the vacuum and all products. -/
theorem isVOAHom_subtype : IsVOAHom h.coset W (commutant W S).subtype :=
~~~

Source: [VOA/Core/CosetVOA.lean](../VOA/Core/CosetVOA.lean)

~~~lean
theorem grading_eq (n : ℤ) : h.coset.grading n = (W.grading n).comap (commutant W S).subtype := rfl
~~~

**Dictionary.**

* `commutant W S` is $C(S)$ as a subspace. `iterProdSpan W S` is
  LeanVOA's span of iterated products with strictly negative modes.
* `IsVirasoroVector W d c` is the commutation relation
  $[d_{(m+1)},d_{(n+1)}]=(m-n)d_{(m+n+1)}+\delta_{m+n,0}\frac{m^3-m}{12}c$
  for operators on all of $W$.
* `Denominator W S d c` is the hypothesis that the construction uses:
  $d\in C(C(S))$, the Virasoro relations, and $\omega-d\in C(S)$.
  Theorem `of_generators` derives it from the three conditions above.
  So the construction applies in slightly greater generality than the
  displayed statement.
* The conclusion is a term `h.coset : VertexOperatorAlgebra (commutant W S)`.
  It therefore includes $C(S)_0=\mathbb C\mathbf 1$, finite dimensional
  graded pieces and the $L_0$ grading for the new conformal vector. The
  central charge, conformal vector and grading are the stated ones by
  `rfl`.
* The inclusion is an `IsVOAHom`. It is not conformal: the conformal
  vector of the coset is $\omega-d$.

**Status.** This is the coset construction of Goddard, Kent and Olive
and of Frenkel and Zhu ([note, section 1](CommutantsAndCosets.md)).
The Lean statement differs in form. It does not start from a vertex
subalgebra with its own conformal vector. It takes a test set $S$ and a
vector $d$ with the listed properties. It does not claim that $C(S)$ is
simple, nor that $C(C(S))$ is generated by $S$. The hypothesis bundle is
instantiated by `HeisenbergCoset.denominator`; witness `heisenberg_coset`.

## 2. Reconstruction from vacuum moments

**Mathematics.** Let $W$ and $T$ be vertex operator algebras with
nonzero vacua and with marked states $g_i\in W$, $f_i\in T$ indexed by
the same set. For a word $w=((i_1,n_1),\ldots,(i_r,n_r))$ with
$n_j\in\mathbb Z$ let
$$
 m_W(w)=\langle 0|\,g_{i_1,(n_1)}\cdots g_{i_r,(n_r)}\mathbf 1\rangle,
$$
where $\langle0|$ is the projection to $W_0=\mathbb C\mathbf 1$. Let
$\overline W$ and $\overline T$ be the quotients by the maximal graded
ideals. If the images of the marked states generate $\overline W$ and
$\overline T$ from the vacuum under all modes, and $m_W(w)=m_T(w)$ for
every word, then there is a unique linear isomorphism
$\overline W\to\overline T$ that preserves the vacuum and all products
and sends the class of $g_i$ to the class of $f_i$. Under the same
generation hypothesis the joint kernel of the functionals
$x\mapsto\langle0|g_{i_1,(n_1)}\cdots g_{i_r,(n_r)}x\rangle$ is the
maximal graded ideal.

**Lean.**

Source: [VOA/Core/VacuumMoments.lean](../VOA/Core/VacuumMoments.lean)

~~~lean
/-- The states generated from the vacuum span the carrier. -/
def Cyclic : Prop :=
  Submodule.span ℂ (Set.range fun w => act W g w W.vacuum) = ⊤
~~~

Source: [VOA/Core/VacuumMoments.lean](../VOA/Core/VacuumMoments.lean)

~~~lean
/-- A coefficient of the vacuum correlator of the marked fields. -/
def moment (hv : W.vacuum ≠ 0) (w : Word ι) : ℂ :=
  probe W g hv W.vacuum w
~~~

Source: [VOA/Core/MomentQuotient.lean](../VOA/Core/MomentQuotient.lean)

~~~lean
/-- Equal moments determine a unique marked isomorphism of simple quotients.
Cyclicity of the initial algebras suffices by `Cyclic.quotient`. -/
theorem reconstruct_quotients (hv : W.vacuum ≠ 0) (ht : T.vacuum ≠ 0)
    (hg : Cyclic (maxQuotientVOA W) (quotientGen W g))
    (hf : Cyclic (maxQuotientVOA T) (quotientGen T f))
    (he : ∀ w, moment W g hv w = moment T f ht w) :
    ∃! e : (V ⧸ maxGradedIdeal W) ≃ₗ[ℂ] (U ⧸ maxGradedIdeal T),
      IsVOAHom (maxQuotientVOA W) (maxQuotientVOA T) e.toLinearMap ∧
      ∀ i, e (quotientGen W g i) = quotientGen T f i := by
~~~

Source: [VOA/Core/MomentQuotient.lean](../VOA/Core/MomentQuotient.lean)

~~~lean
/-- The invisible states are precisely the maximal ideal. Only the quotient
has to be cyclic. -/
theorem ker_probe_eq_maxGradedIdeal (hv : W.vacuum ≠ 0)
    (hg : Cyclic (maxQuotientVOA W) (quotientGen W g)) :
    LinearMap.ker (probe W g hv) = maxGradedIdeal W := by
~~~

**Dictionary.**

* `Word ι` is a list of pairs of an index and an integer mode. `act W g w`
  applies the modes of a word, rightmost first. `Cyclic W g` says that
  the vectors `act W g w W.vacuum` span the whole space. All integer
  modes are allowed, so this is weaker than strong generation.
* `bra W hv` is the functional $\langle0|$: project to degree zero and
  read the coefficient of the vacuum. `probe W g hv x` is the family of
  numbers $\langle0|\,\mathrm{act}(w)\,x\rangle$ and `moment W g hv w` is
  its value at the vacuum.
* `quotientGen W g i` is the class of $g_i$ in the simple quotient.
* The isomorphism is unique among linear isomorphisms that are
  `IsVOAHom` and respect the marks. The statement has no conformal
  clause. `reconstruct_conformal` adds one when the stress tensor is
  among the marked states.

**Status.** Recovering a theory from its vacuum amplitudes, after
quotienting by the vectors invisible to all amplitudes, is in Gaberdiel
and Goddard, and reconstruction from mutually local generating fields
is in Kac's book ([note, section 2](CommutantsAndCosets.md)).
The Lean statement is purely algebraic: correlation functions are
replaced by their coefficients, and no convergence is involved.
Cyclicity is required only of the quotients. The version for simple
algebras, `reconstruct`, is instantiated by
`HeisenbergCoset.reconstruct_coset`; witness `heisenberg_reconstruction`.
The quotient version is instantiated, through its family form, by the
central charge zero example of the audit file.

## 3. The diagonal Virasoro realizations

**Mathematics.** Let $k\in\mathbb C$ with $k+2\ne0$ and
$p+q(k+3)\ne0$ for all integers $p\ge0$, $q\ge1$. Let
$$
 c(k)=1-\frac6{(k+2)(k+3)} .
$$
Let $C^k$ be the commutant of the diagonal $\widehat{\mathfrak{sl}}_2$
currents in $V^k(\mathfrak{sl}_2)\otimes L_1(\mathfrak{sl}_2)$, with
conformal vector the difference of the Sugawara vectors, and let $C_k$
be the same for $L_k(\mathfrak{sl}_2)\otimes L_1(\mathfrak{sl}_2)$.

1. An explicit linear map from the universal Virasoro vertex operator
   algebra of central charge $c(k)$ to $C^k$ is bijective, preserves the
   vacuum and all products, and is conformal.
2. There is a unique linear isomorphism from the simple Virasoro vertex
   operator algebra of central charge $c(k)$ to $C_k$ that is compatible
   with the map of part 1 and the projection $C^k\to C_k$. It preserves
   the vacuum and all products and is conformal.
3. If $k+2=p/r$ with positive integers $p,r$, then $C_k$ is isomorphic,
   by a conformal isomorphism, to the simple Virasoro vertex operator
   algebra of central charge $1-6r^2/(p(p+r))$.
4. For $k=-4/3$ the coset $C_k$ is the simple Virasoro vertex operator
   algebra of central charge $-22/5$, by a unique conformal isomorphism.

**Lean.**

Source: [VOA/Examples/Sl2SugawaraKernel.lean](../VOA/Examples/Sl2SugawaraKernel.lean)

~~~lean
/-- The shifted level excludes the nonpositive rational numbers. -/
def Nonresonant (k : ℂ) : Prop :=
  ∀ p q : ℕ, q ≠ 0 → (p : ℂ) + q * (k + 2) ≠ 0
~~~

Source: [VOA/Examples/Sl2VirasoroCoset.lean](../VOA/Examples/Sl2VirasoroCoset.lean)

~~~lean
/-- The central charge of the diagonal coset with second level one. -/
def diagonalCharge (k : ℂ) : ℂ := 1 - 6 / ((k + 2) * (k + 3))
~~~

Source: [VOA/Examples/Sl2VirasoroCoset.lean](../VOA/Examples/Sl2VirasoroCoset.lean)

~~~lean
/-- Conformal isomorphism at every noncritical first level with
nonresonant diagonal level, on the full universal vacuum modules. -/
theorem universal_realization :
    Function.Bijective φ ∧
      IsVOAHom (virasoroVOA (diagonalCharge k)) (universalCoset k hk hr) φ ∧
      φ (virasoroVOA (diagonalCharge k)).conformalVector =
        (universalCoset k hk hr).conformalVector :=
~~~

Source: [VOA/Examples/Sl2VirasoroCoset.lean](../VOA/Examples/Sl2VirasoroCoset.lean)

~~~lean
/-- The unique compatible conformal equivalence after passage to the simple
first factor. The source is the simple Virasoro VOA at the computed charge. -/
theorem simple_realization :
    ∃! e : (VirUniv (diagonalCharge k) ⧸ maxIdealVir (diagonalCharge k)) ≃ₗ[ℂ] cosetSubspace C₁,
      (∀ x, e ((maxIdealVir (diagonalCharge k)).mkQ x) = levelOneProjection k hk (φ x)) ∧
      IsVOAHom (virasoroSimple (diagonalCharge k)) (simpleCoset k hk hr) e.toLinearMap ∧
      e (virasoroSimple (diagonalCharge k)).conformalVector =
        (simpleCoset k hk hr).conformalVector := by
~~~

Source: [VOA/Examples/Sl2VirasoroCoset.lean](../VOA/Examples/Sl2VirasoroCoset.lean)

~~~lean
/-- The rank-one minimal-model theorem for positive rational shifted level.
Take p at least two and p,r coprime for the usual minimal-model labels. -/
theorem minimalModel_realization (hp : 0 < p) (hr' : 0 < r) (h : k + 2 = (p : ℂ) / r) :
    ∃ e : (VirUniv c ⧸ maxIdealVir c) ≃ₗ[ℂ] cosetSubspace C₁,
      IsVOAHom (virasoroSimple c)
        (simpleCoset k hk (nonresonant_succ_of_fraction k hp hr' h)) e.toLinearMap ∧
      e (virasoroSimple c).conformalVector =
        (simpleCoset k hk (nonresonant_succ_of_fraction k hp hr' h)).conformalVector := by
~~~

Source: [VOA/Examples/LeeYangCosetIdentification.lean](../VOA/Examples/LeeYangCosetIdentification.lean)

~~~lean
/-- Identification of the full diagonal commutant, with uniqueness. -/
theorem existsUnique_cosetEquiv :
    ∃! e : CosetSpace ≃ₗ[ℂ] LeeYangSpace,
      IsVOAHom cosetVOA (virasoroSimple leeYangC) e.toLinearMap ∧
      e cosetVOA.conformalVector = (virasoroSimple leeYangC).conformalVector := by
~~~

**Dictionary.**

* The variables of the file are `(k : ℂ) (hk : k + 2 ≠ 0)` and
  `(hr : Nonresonant (k + 1))`. Unfolding `Nonresonant (k + 1)` gives
  $p+q(k+3)\ne0$ for all natural numbers $p$ and $q\ne0$, that is,
  $k+3\notin\mathbb Q_{\le0}$.
* `universalCoset k hk hr` and `simpleCoset k hk hr` are the vertex
  operator algebras $C^k$ and $C_k$. They are built on LeanVOA's existing
  affine $\mathfrak{sl}_2$ algebras `universal k hk` and `simple k hk`,
  with second factor `simple 1 one_ne_critical`.
* `φ` is `descendantMap`, the explicit map on ordered Virasoro words.
  `virasoroVOA c` and `virasoroSimple c` are LeanVOA's universal and
  simple Virasoro algebras; `VirUniv c ⧸ maxIdealVir c` is the carrier
  of the latter. `cosetSubspace C₁` is the carrier of $C_k$.
* In `minimalModel_realization`, `c` is `minimalCentralCharge p (p + r)`,
  LeanVOA's rational number $1-6(p-q)^2/(pq)$ at $q=p+r$, cast to
  $\mathbb C$. The theorem does not require $p\ge2$ or
  $\gcd(p,r)=1$. Without them the number is still the central charge of
  the coset, but $(p,p+r)$ are not minimal model labels.
* In `existsUnique_cosetEquiv`, `cosetVOA` is LeanVOA's existing
  diagonal commutant on `CosetSpace`, for the levels $-4/3$ and $1$, and
  `leeYangC` is $-22/5$.

**Status.** Parts 1 to 3 are the rank-one case of the coset realization
of the Virasoro minimal series; the
[note, section 3](CommutantsAndCosets.md) compares the statement
with Goddard–Kent–Olive, Kac–Wakimoto and Arakawa–Creutzig–Linshaw.
The Lean statement covers every complex level outside the stated
exclusions, in both the universal and the simple form. The note records
that the exclusion $k+3\notin\mathbb Q_{\le0}$ differs from the
hypothesis $k+2\notin\mathbb Q_{\le0}$ of the universal statement of
Arakawa–Creutzig–Linshaw. The Lean statement makes no claim about
unitarity or about modules. Part 4 closes the input that
LeanVOA v1.1 marked as open in `LeeYangTransferAssemblySimple`:
`cosetIdentification` constructs the structure `CosetIdentification`
from this theorem. Witnesses: `sl2_universal`, `sl2_simple` and
`sl2_ising`, all at $k=1$. Part 4 has no hypotheses.

## 4. The cubic generator of the diagonal sl₃ coset

**Mathematics.** Let $k\in\mathbb C$ with $k\ne-3,-4$, and let $C^k$ be
the commutant of the diagonal currents in
$V^k(\mathfrak{sl}_3)\otimes L_1(\mathfrak{sl}_3)$, with central charge
$c=2-24/((k+3)(k+4))$. Let $w=r\,C_3$, where $C_3$ is the cubic state
built from the invariant symmetric cubic form and the two sets of
currents, and
$r^2=\bigl(2400(2k+3)(2k+11)(k+3)^2(k+4)^2\bigr)^{-1}$. Outside a
countable set of levels, $w$ is primary of weight three, its products
with itself are those of the $W_3$ algebra in Zamolodchikov's
normalization, and in every weight the ordered monomials in the modes
of $\omega$ and $w$ form a basis of $C^k$.

**Lean.**

Source: [VOA/Examples/Sl3CosetVOA.lean](../VOA/Examples/Sl3CosetVOA.lean)

~~~lean
def presentationExceptions : Set ℂ := singularCharges ∪ ⋃ n, exceptional n
~~~

Source: [VOA/Examples/Sl3CosetVOA.lean](../VOA/Examples/Sl3CosetVOA.lean)

~~~lean
theorem presentationExceptions_countable : presentationExceptions.Countable :=
~~~

Source: [VOA/Examples/Sl3CosetVOA.lean](../VOA/Examples/Sl3CosetVOA.lean)

~~~lean
/-- The normalized W₃ presentation of the universal diagonal current
coset. Both choices of sign give a basis in every grade. -/
theorem presentation (he : k ∉ presentationExceptions) {r : ℂ} (hr : r ^ 2 = scaleSquare k) :
    Relations (wThree k hk hd) (spinThree k hk hd r) ∧
    ∀ n : ℕ, OrderedBasis (wThree k hk hd) (spinThree k hk hd r) n := by
~~~

Source: [VOA/Examples/Sl3CosetVOA.lean](../VOA/Examples/Sl3CosetVOA.lean)

~~~lean
/-- Existence without any choice of normalization as input. -/
theorem exists_presentation (he : k ∉ presentationExceptions) :
    ∃ w, Relations (wThree k hk hd) w ∧ ∀ n : ℕ, OrderedBasis (wThree k hk hd) w n :=
~~~

Source: [VOA/Examples/SpinThreeRestriction.lean](../VOA/Examples/SpinThreeRestriction.lean)

~~~lean
/-- The generator relations internal to an ordinary VOA. -/
structure Relations (V : VertexOperatorAlgebra M) (w : M) : Prop where
  primary : PrimaryThree V.toPreVertexAlgebra.toSuper V.conformalVector w
  products : Products (voaTranslation V) V.conformalVector w V.centralCharge
~~~

Source: [VOA/Examples/SpinThreeProducts.lean](../VOA/Examples/SpinThreeProducts.lean)

~~~lean
/-- Singular part of W(z)W(w), in the normalization of central term c/3. -/
structure Products (H : TranslationCovariant U) (ω w : M) (c : ℂ) : Prop where
  high : ∀ j : ℕ, 6 ≤ j → mode (U.Y w) j w = 0
  sixth : mode (U.Y w) 5 w = (c / 3) • U.vacuum
  fifth : mode (U.Y w) 4 w = 0
  fourth : mode (U.Y w) 3 w = (2 : ℂ) • ω
  third : mode (U.Y w) 2 w = H.T ω
  second : mode (U.Y w) 1 w =
    (32/(22 + 5 * c)) • quasiPrimary H ω + (3/10 : ℂ) • H.T (H.T ω)
  first : mode (U.Y w) 0 w =
    (16/(22 + 5 * c)) • H.T (quasiPrimary H ω) + (1/15 : ℂ) • H.T (H.T (H.T ω))
~~~

**Dictionary.**

* The variables of the file are `(k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)`.
  `wThree k hk hd` is the coset as a vertex operator algebra and
  `spinThree k hk hd r` is the state $r\,C_3$. They are built on
  LeanVOA's `sl3Data`.
* `Relations` has two fields. `PrimaryThree` says
  $L_0w=3w$ and $L_nw=0$ for $n>0$. `Products` lists the singular
  products: $w_{(n)}w=0$ for $n\ge6$, $w_{(5)}w=\frac c3\mathbf 1$,
  $w_{(4)}w=0$, $w_{(3)}w=2\omega$, $w_{(2)}w=T\omega$,
  $w_{(1)}w=2\beta\Lambda+\frac3{10}T^2\omega$ and
  $w_{(0)}w=\beta\,T\Lambda+\frac1{15}T^3\omega$ with
  $\beta=16/(22+5c)$. `quasiPrimary H ω` is
  $\Lambda=\omega_{(-1)}\omega-\frac3{10}T^2\omega$.
* `OrderedBasis Z w n` gives a basis of the weight $n$ space, indexed by
  the multisets of letters of total weight $n$ (`Partitions n`), whose
  members are the creation words in $\omega$ and $w$, ordered first by
  field and then by derivative order.
* `singularCharges` is $\{0,-7,-3/2,-11/2\}$, the levels with $c=0$ or
  $22+5c=0$. `exceptional n` is a finite set of levels singled out by a
  Casimir eigenvalue test in weight $n$. Membership is necessary for the
  projection argument to fail there, not sufficient. The union over $n$
  is countable. So the exclusions are not shown to be necessary, and no
  explicit description of the union is proved.

**Status.** The products are those of Zamolodchikov's $W_3$ algebra. The
[note, section 4](CommutantsAndCosets.md) gives the references for
the Casimir construction of the cubic and for the simple coset at
positive integral levels. The Lean statement is for the universal first
factor and gives the relations together with a basis, outside a
countable set that is not made explicit. It does not identify the coset with an independently defined
$W_3$ vertex algebra or with a Drinfeld–Sokolov reduction. Non-vacuity
is by cardinality only: witness `sl3_cubic_presentation` uses that the
exceptional set is countable, and no explicit level is exhibited. The
simple coset at $k=-3/2$ is treated in section 9.

## 5. Two models of affine sl₃

**Mathematics.** The Lie algebra $\mathfrak{sl}_3$ with its trace form
is described in LeanVOA by `sl3Data`, with a Chevalley basis, and in
this series by `MatrixCurrent.data (Fin 3)`, with the basis used for all
$\mathfrak{sl}_N$. For every level $k\ne-3$ the two universal affine
vertex operator algebras are the same structure on the same vector
space, and the two simple quotients are canonically isomorphic by a
conformal isomorphism.

**Lean.**

Source: [VOA/Examples/Sl3ModelComparison.lean](../VOA/Examples/Sl3ModelComparison.lean)

~~~lean
/-- The two universal affine `sl₃` vertex operator algebras are the same
structure on the common vacuum module. -/
theorem affineVOA_eq : affineVOA D₁ k hk = affineVOA D₂ k hk' :=
~~~

Source: [VOA/Examples/Sl3ModelComparison.lean](../VOA/Examples/Sl3ModelComparison.lean)

~~~lean
/-- The canonical identification of the two simple quotients. -/
noncomputable def simpleEquiv :
    (Vacuum D₁ k ⧸ maxIdeal D₁ k hk) ≃ₗ[ℂ] (Vacuum D₂ k ⧸ maxIdeal D₂ k hk') :=
~~~

Source: [VOA/Examples/Sl3ModelComparison.lean](../VOA/Examples/Sl3ModelComparison.lean)

~~~lean
/-- The canonical map between the two simple quotients is a conformal
isomorphism of vertex operator algebras. -/
theorem simpleVOA_equiv :
    IsVOAHom (simpleVOA D₁ k hk) (simpleVOA D₂ k hk') (simpleEquiv k hk hk').toLinearMap ∧
    simpleEquiv k hk hk' (simpleVOA D₁ k hk).conformalVector =
      (simpleVOA D₂ k hk').conformalVector ∧
    (simpleVOA D₁ k hk).centralCharge = (simpleVOA D₂ k hk').centralCharge :=
~~~

**Dictionary.**

* `D₁` is `sl3Data` and `D₂` is `MatrixCurrent.data (Fin 3)`. The two
  hypotheses `hk` and `hk'` both say $k+3\ne0$; they are stated with the
  dual Coxeter number of each structure.
* `affineVOA_eq` is an equality of terms of type
  `VertexOperatorAlgebra (Vacuum D₁ k)`. The two vacuum modules are the
  same type by definition. Equality of structures means equal gradings,
  fields, vacua, conformal vectors and central charges.
* `simpleEquiv` is the identity on representatives. The quotients are
  taken by two ideals that are equal but not syntactically the same, so
  the statement is an isomorphism and not an equality.

**Status.** This is a consistency statement internal to the library,
with no counterpart in the literature. It does not compare the two
diagonal cosets of sections 4 and 6, and it does not relate the cubic
$C_3$ to the trace generator of spin three. The $N=2$ case of the
matrix model is not compared with the algebra of section 3. Witness:
`sl3_models`, at level one.

## 6–7. Diagonal cosets of type A: basis, generation, quotient, simplicity

**Mathematics.** Let $N\ge2$ and let $k\in\mathbb C$ be *regular*:
$k+N+1\ne0$ and $m(k+N)\notin\{0,N\}$ for every integer $m\ge1$. Let
$C^k$ and $C_k$ be the commutants of the diagonal currents in
$V^k(\mathfrak{sl}_N)\otimes L_1(\mathfrak{sl}_N)$ and
$L_k(\mathfrak{sl}_N)\otimes L_1(\mathfrak{sl}_N)$. There are explicit
states $U_2,\ldots,U_N\in C^k$ of weights $2,\ldots,N$, with images in
$C_k$, such that:

1. In every weight $d$, for every choice of an ordering of each
   multiset, the ordered monomials $U_{s_1,(-m_1)}\cdots U_{s_t,(-m_t)}\mathbf 1$
   of total weight $d$ form a basis of $C^k_d$.
2. $C_k$ is strongly generated by the images of $U_2,\ldots,U_N$.
3. There is exactly one linear map $C^k\to C_k$ with all of the
   following properties: it preserves the vacuum and products, is
   surjective and conformal, sends each $U_s$ to its image, intertwines
   the two vacuum projections to $L_1$, and has the same kernel as the
   vacuum projection of $C^k$.
4. If $\operatorname{Re}(k+N+1)>0$, then $C_k$ is simple, and the kernel
   of the map in part 3 is the maximal graded ideal of $C^k$.

**Lean.**

Source: [VOA/Examples/MatrixTraceTensor.lean](../VOA/Examples/MatrixTraceTensor.lean)

~~~lean
/-- The exceptional set for the recursion, independent of the target module. -/
def Regular (ι : Type*) [Fintype ι] (k : ℂ) : Prop :=
  ∀ d : ℕ, 0 < d → d * (k + (Fintype.card ι : ℂ)) ≠ 0 ∧
    d * (k + (Fintype.card ι : ℂ)) - Fintype.card ι ≠ 0
~~~

Source: [VOA/Examples/ProjectedTraceWords.lean](../VOA/Examples/ProjectedTraceWords.lean)

~~~lean
/-- The levels where the matrix recursion and the two Sugawara vectors exist. -/
abbrev TraceLevel (n : ℕ) :=
  {k : ℂ // Regular (Fin (n + 2)) k ∧ k + 1 + (Fintype.card (Fin (n + 2)) : ℂ) ≠ 0}
~~~

Source: [VOA/Examples/TracePositiveBasis.lean](../VOA/Examples/TracePositiveBasis.lean)

~~~lean
/-- The free character and arbitrary ordered bases, without a projection hypothesis. -/
structure Free : Prop where
  count : ∀ d : ℕ, Module.finrank ℂ (C.algebra.grading d) = Nat.card (TraceParts n d)
  basis : ∀ (d : ℕ) (w : Ordering n d),
    ∃ b : Module.Basis (TraceParts n d) ℂ (C.algebra.grading d),
      ∀ p, (b p).val = C.word (w p).val
~~~

Source: [VOA/Examples/TracePositiveDescent.lean](../VOA/Examples/TracePositiveDescent.lean)

~~~lean
/-- Strong generation, with the ordinary negative-mode definition. -/
def Strong {M : Type*} [AddCommGroup M] [Module ℂ M] (F : TraceFactor n k M) : Prop :=
  iterProdSpan F.algebra (Set.range F.generator) = ⊤
~~~

Source: [VOA/Examples/TracePositiveDescent.lean](../VOA/Examples/TracePositiveDescent.lean)

~~~lean
/-- The conformal quotient map on the entire cosets. -/
def FullDescent : Prop :=
  ∃! e : (C.A.tensor B).invariants →ₗ[ℂ] (E.A.tensor B).invariants,
    IsVOAHom C.algebra E.algebra e ∧ Function.Surjective e ∧
    (∀ i, e (C.generator i) = E.generator i) ∧
    e C.algebra.conformalVector = E.algebra.conformalVector ∧
    (∀ x, E.projection (e x) = C.projection x) ∧ LinearMap.ker e = LinearMap.ker C.projection
~~~

Source: [VOA/Examples/TraceSimplicity.lean](../VOA/Examples/TraceSimplicity.lean)

~~~lean
/-- Two tests for membership of the maximal graded ideal. -/
def NullTests : Prop :=
  LinearMap.ker C.projection = maxGradedIdeal C.algebra ∧
    LinearMap.ker (probe C.algebra C.generator C.vacuum_ne_zero) = LinearMap.ker C.projection
~~~

Source: [VOA/Examples/TracePositiveDescent.lean](../VOA/Examples/TracePositiveDescent.lean)

~~~lean
/-- On the entire domain of the normalized recursion and both Sugawara
vectors, the universal coset has the free character and arbitrary ordered bases. -/
theorem universal_basis (k : TraceLevel n) : (universalFactor k).Free := by
~~~

Source: [VOA/Examples/TracePositiveDescent.lean](../VOA/Examples/TracePositiveDescent.lean)

~~~lean
/-- Strong generation of the full diagonal kernel with simple first factor. -/
theorem simple_generation (k : TraceLevel n) : (simpleFactor k).Strong := by
~~~

Source: [VOA/Examples/TracePositiveDescent.lean](../VOA/Examples/TracePositiveDescent.lean)

~~~lean
/-- The full projection-kernel presentation, with no spectral exclusion. -/
theorem quotient (k : TraceLevel n) :
    (universalFactor k).FullDescent (simpleFactor k) :=
~~~

Source: [VOA/Examples/TraceSimplicity.lean](../VOA/Examples/TraceSimplicity.lean)

~~~lean
/-- Simplicity of the actual current kernel, including all positive integral levels. -/
theorem simple_coset (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) :
    (simpleFactor k).algebra.IsSimple :=
~~~

Source: [VOA/Examples/TraceSimplicity.lean](../VOA/Examples/TraceSimplicity.lean)

~~~lean
theorem universal_null_tests (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) :
    (universalFactor k).NullTests :=
~~~

**Dictionary.**

* The Lean index is `n = N - 2`, and the Lie algebra is
  $\mathfrak{sl}$ of `Fin (n + 2)`. `Regular (Fin (n + 2)) k` is the
  condition on $m(k+N)$, and `TraceLevel n` is the type of regular
  levels with $k+1+N\ne0$. A term `k : TraceLevel n` therefore carries
  the hypotheses of parts 1 to 3.
* `universalFactor k` and `simpleFactor k` package the first tensor
  factor, $V^k$ or $L_k$, with its currents. For such a factor `C`,
  `C.algebra` is the coset as a vertex operator algebra and
  `C.generator i` is $U_{i+2}$ for `i : Fin (n + 1)`.
* `TraceParts n d` is the set of multisets of pairs (generator, mode)
  of total weight $d$, and `Ordering n d` chooses an ordered list for
  each multiset. `Free` gives the dimension of each weight space and a
  basis of ordered words for *every* ordering. `Strong` is LeanVOA's
  strong generation, `iterProdSpan … = ⊤`.
* `FullDescent` is the existence and uniqueness of the map of part 3.
  `C.projection` is the vacuum projection of the first factor, with
  values in the level-one module. The last clause identifies the kernel
  of the map with the kernel of the projection.
* `NullTests` identifies that kernel with the maximal graded ideal, and
  with the joint kernel of the vacuum moments of section 2.
* `N` in the hypotheses of `simple_coset` and `universal_null_tests` is
  the number `Fintype.card (Fin (n + 2))` as a complex number.

**Status.** The count of level-one singlets is due to Frenkel, Kac,
Radul and Wang. The identification of these cosets with principal
$W$-algebras, universal for $k+N\notin\mathbb Q_{\le0}$ and simple for
admissible $k$, is due to Arakawa, Creutzig and Linshaw
([note, sections 6 and 7](CommutantsAndCosets.md)). The
Lean statement fixes specific generators and names the excluded levels.
It works entirely inside the coset: the identification with the
principal $W$-algebra $W^\ell(\mathfrak{sl}_N)$ is **not** formalized.
For non-regular levels nothing is claimed. Simplicity is proved only
for $\operatorname{Re}(k+N+1)>0$. Witness: `trace_positive`, which is
`positive_model` for $N=3$ at $k=1$; every level with
$\operatorname{Re}k>0$ is covered by `positive_model`.

## 8. The first relation at positive integral level

**Mathematics.** Let $N\ge2$ and let $k$ be a positive integer. Then:

1. In every weight below $(k+1)(k+2)$ the ordered monomials are a basis
   of $C^k$ and of $C_k$, for every ordering.
2. The maximal graded ideal $J$ of $C^k$ has $J_{(k+1)(k+2)}$ of
   dimension one, and $\dim (C_k)_{(k+1)(k+2)}$ is one less than the
   number of ordered monomials of that weight.
3. Any nonzero $\chi\in J_{(k+1)(k+2)}$ is singular and generates $J$
   as an ideal. Moreover $J$ is the span of the vectors
   $U_{s_1,(m_1)}\cdots U_{s_t,(m_t)}\chi$ with arbitrary integer modes,
   and $J$ is the kernel of the conformal surjection $C^k\to C_k$.

**Lean.**

Source: [VOA/Examples/TraceMultiplicity.lean](../VOA/Examples/TraceMultiplicity.lean)

~~~lean
/-- For every matrix size r + 2 and positive integral level κ the first
null space is a line and exactly one ordered word is lost in dimension. -/
theorem integral_multiplicity (r κ : ℕ) (hk : 0 < κ) :
    let k := positiveLevel r κ (by simpa using hk)
    let d := (κ + 1) * (κ + 2)
    finrank ℂ (nullSpace (universalFactor k).algebra d) = 1 ∧
      finrank ℂ ((simpleFactor k).algebra.grading d) + 1 = Nat.card (TraceParts r d) :=
~~~

Source: [VOA/Examples/TraceIdeal.lean](../VOA/Examples/TraceIdeal.lean)

~~~lean
/-- The kernel of the full conformal quotient is the span of words of
integer trace modes on the normalized relation. -/
def OneRelation (q : ℕ) : Prop :=
  C.NullFormula q ∧
  ∃ e : (C.A.tensor B).invariants →ₗ[ℂ] (F.A.tensor B).invariants,
    IsVOAHom C.algebra F.algebra e ∧ Function.Surjective e ∧
    (∀ i, e (C.generator i) = F.generator i) ∧
    e C.algebra.conformalVector = F.algebra.conformalVector ∧
    ∃ x : C.algebra.grading (↑(q * (q + 1) : ℕ)),
      (∀ i j : I, i ≠ j → C.Represents x.val (rootState i j q)) ∧ x ≠ 0 ∧
      nullSpace C.algebra (↑(q * (q + 1) : ℕ)) = ℂ ∙ x ∧
      LinearMap.ker e = Submodule.span ℂ (Set.range fun w => act C.algebra C.generator w x.val)
~~~

Source: [VOA/Examples/TraceIdeal.lean](../VOA/Examples/TraceIdeal.lean)

~~~lean
theorem integral_presentation (r κ : ℕ) (hk : 0 < κ) :
    let k := positiveLevel r κ (by simpa using hk)
    (universalFactor k).OneRelation (simpleFactor k) (κ + 1) :=
~~~

Source: [VOA/Examples/TracePresentation.lean](../VOA/Examples/TracePresentation.lean)

~~~lean
/-- The first null is singular, spans its grade in the kernel, and
generates every relation under integer modes of the marked currents. -/
def PresentationAt (d : ℕ) : Prop :=
  (∀ t < d, Both k t) ∧
  Module.finrank ℂ (F.algebra.grading d) + 1 = Nat.card (TraceParts n d) ∧
  ∃ e : (C.A.tensor B).invariants →ₗ[ℂ] (F.A.tensor B).invariants,
    IsVOAHom C.algebra F.algebra e ∧ Function.Surjective e ∧
    (∀ i, e (C.generator i) = F.generator i) ∧
    e C.algebra.conformalVector = F.algebra.conformalVector ∧
    ∃ x : C.algebra.grading d, x ≠ 0 ∧ nullSpace C.algebra d = ℂ ∙ x ∧
      (∀ (l m : ℤ) (a : C.algebra.grading l), l ≤ m → C.algebra.smul a.val m x.val = 0) ∧
      FieldImage.span (C.algebra.Y x.val) = maxGradedIdeal C.algebra ∧
      LinearMap.ker e = Submodule.span ℂ (Set.range fun w => act C.algebra C.generator w x.val)
~~~

Source: [VOA/Examples/TracePresentation.lean](../VOA/Examples/TracePresentation.lean)

~~~lean
theorem integral_presentation_at (r κ : ℕ) (hk : 0 < κ) :
    let k := positiveLevel r κ (by simpa using hk)
    (universalFactor k).PresentationAt (simpleFactor k) ((κ + 1) * (κ + 2)) :=
~~~

**Dictionary.**

* `positiveLevel r κ _` is the level $\kappa$ as a term of
  `TraceLevel r`, so the matrix size is $N=r+2$ and the level is the
  natural number `κ`, cast to $\mathbb C$. The hypothesis is `0 < κ`.
* `nullSpace Z d` is the weight $d$ part of the maximal graded ideal.
* `PresentationAt F d`, for the universal factor `C` and the simple
  factor `F`, collects: bases of both cosets below $d$; the dimension
  drop by one at $d$; the conformal surjection respecting the marked
  generators; a nonzero $x$ spanning the null space at $d$; $x$ is
  annihilated by $a_{(m)}$ for $a$ of weight $l\le m$; the fields of $x$
  span the maximal graded ideal; and the kernel of the surjection is the
  span of words `act C.algebra C.generator w x`.
* `OneRelation F q` is the earlier form of the same conclusion at
  $d=q(q+1)$. It also records a normalization of $x$ through classes
  `rootState i j q` in the level-one module, and the formula
  `NullFormula q`, which expresses $x$ in any ordered basis by Cramer's
  rule for an invertible choice of probe rows. Such a choice is proved to
  exist and is not exhibited.
* `FieldImage.span (Z.Y x)` is the span of all $x_{(m)}y$.

**Status.** The weight $(k+1)(k+2)$ and the generation of the ideal by
one vector follow from results of Creutzig and Linshaw on principal
$W$-algebras, and the passage from an affine ideal to a coset ideal has
a precedent for parafermion algebras
([note, section 8](CommutantsAndCosets.md)). The Lean
statement is proved directly in the coset for all $N\ge2$ and all
$k\ge1$. It gives no closed formula for $\chi$ in terms of the
generators. The only hypothesis is $k\ge1$. Witnesses:
`trace_integral` and `trace_integral_at`, for $N=3$ at $k=1$, where the
weight is six.

## 9. Admissible levels and the second Lee–Yang realization

**Mathematics.** Let $N\ge2$ and $k+N=p/r$ with coprime positive
integers $p,r$ and $p>N$.

1. The level $k$ is regular and $\operatorname{Re}(k+N+1)>0$, so all of
   sections 6–7 applies. The central charge of $C_k$ is
   $(N-1)\bigl(1-N(N+1)r^2/(p(p+r))\bigr)$.
2. For $N=3$ and $p\in\{4,5,7\}$, in every weight below
   $(p-2)(p+r-2)$ the ordered monomials are bases of $C^k$ and $C_k$.
3. **Conditional.** Put $a=p-N+1$. Suppose there is a vector
   $s\in V^k(\mathfrak{sl}_N)$ of weight $ar$ and charge $a$ times a
   root that generates the maximal ideal of $V^k(\mathfrak{sl}_N)$ under
   nonpositive current modes, and that $s$ can be recovered as a
   coefficient of a specific projected tensor. Then the conclusion
   `PresentationAt` of section 8 holds for $C^k\to C_k$ at weight
   $a(a+r)$.
4. For $r=1$ the conclusion of part 3 holds without these hypotheses.
5. For $N=3$ and $k=-3/2$, where $p=N$, the coset $C_k$ is the simple
   Virasoro vertex operator algebra of central charge $-22/5$, and it is
   isomorphic to the $\mathfrak{sl}_2$ coset of section 3 at $k=-4/3$,
   in both cases by a unique conformal isomorphism.

**Lean.**

Source: [VOA/Examples/TraceAdmissible.lean](../VOA/Examples/TraceAdmissible.lean)

~~~lean
/-- Shifted level p/r in the domain of the trace recursion. -/
def fractionalLevel (n p r : ℕ) (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    TraceLevel n := by
~~~

Source: [VOA/Examples/TraceAdmissible.lean](../VOA/Examples/TraceAdmissible.lean)

~~~lean
/-- The two cosets, their full descent and the two tests for the null ideal. -/
theorem simple_fractional (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    let k := fractionalLevel n p r hp hr hc
    (universalFactor k).Free ∧ (simpleFactor k).Strong ∧
      (simpleFactor k).algebra.IsSimple ∧
      (universalFactor k).FullDescent (simpleFactor k) ∧ (universalFactor k).NullTests := by
~~~

Source: [VOA/Examples/TraceAdmissible.lean](../VOA/Examples/TraceAdmissible.lean)

~~~lean
/-- The minimal series central charge of the coset with simple first factor. -/
theorem charge_fractional (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    let k := fractionalLevel n p r hp hr hc
    let N : ℂ := ↑(n + 2 : ℕ)
    (simpleFactor k).algebra.centralCharge =
      (N - 1) * (1 - N * (N + 1) * r^2 / ((p : ℂ) * (p + r))) := by
~~~

Source: [VOA/Examples/Sl3AdmissibleBound.lean](../VOA/Examples/Sl3AdmissibleBound.lean)

~~~lean
/-- Projection isomorphisms, dimensions and ordered bases below the bound. -/
theorem sl3_admissible_basis (hp : p = 4 ∨ p = 5 ∨ p = 7) (hr : 0 < r) (hc : Nat.Coprime p r)
    (hd : d < (p - 2) * (p + r - 2)) :
    Both (fractionalLevel 1 p r (by omega) hr hc) d :=
~~~

Source: [VOA/Examples/TraceIdealBounds.lean](../VOA/Examples/TraceIdealBounds.lean)

~~~lean
/-- OPEN input: no instance is constructed in this library, at any level.
A hypothesis entirely in the affine vacuum, with the sign of the
weight chosen so that the opposite lattice ground is rootGround i j a.
For admissible levels the literature note cites Kac–Wakimoto, Corollary 1,
and Arakawa, Proposition 6.14, for a vector of this kind. That result
is not formalized here. -/
structure RootGenerator (k : TraceLevel n) (s : Vacuum D k.val) (b a : ℕ) (i j : I) : Prop where
  distinct : i ≠ j
  grade : s ∈ (universalFactor k).Z.toPreVertexAlgebra.toSuper.grading b
  charge : ∀ l, (universalFactor k).A.op 0 (axis l) s = -(rootCharge i j a l : ℂ) • s
  generates : CurrentGenerator (universalFactor k).Z (universalFactor k).A
    (maxGradedIdeal (universalFactor k).Z) s
~~~

Source: [VOA/Examples/AdmissibleIdeal.lean](../VOA/Examples/AdmissibleIdeal.lean)

~~~lean
/-- OPEN input: not established in this library, at any level, and not
taken from the literature. A one-grade test. The ground lift is
determined by diagonal energy and the two tensor factors before
computing any coset modes. -/
def GroundTest (k : TraceLevel n) (s : Vacuum D k.val) (a : ℕ) (i j : I)
    (hp : 0 < (k.val + 1 + N).re) : Prop :=
  s ≠ 0 ∧ (universalFactor k).Recovers s i j a (universal_generated k.val) hp
~~~

Source: [VOA/Examples/AdmissibleIdeal.lean](../VOA/Examples/AdmissibleIdeal.lean)

~~~lean
/-- Conditional on the OPEN inputs `RootGenerator` and `GroundTest`, which
are not instantiated in this library. For N = n + 2, the expected
exponent is a = p − N + 1. The affine grade ar and opposite lattice
energy a² add to a(a+r). -/
theorem admissible_presentation (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    let k := fractionalLevel n p r hp hr hc
    let a := p - (n + 1)
    ∀ (s : Vacuum D k.val) (i j : I),
      RootGenerator k s (a * r) a i j →
      GroundTest k s a i j (fractional_shift hp hr hc) →
      (universalFactor k).PresentationAt (simpleFactor k) (a * (a + r)) := by
~~~

Source: [VOA/Examples/AdmissibleIdeal.lean](../VOA/Examples/AdmissibleIdeal.lean)

~~~lean
/-- For r = 1 the conclusion of `admissible_presentation` holds without
`RootGenerator` and `GroundTest`, by the integral theorem. -/
theorem admissible_presentation_one (hp : n + 2 < p) :
    let k := fractionalLevel n p 1 hp Nat.one_pos (Nat.coprime_one_right p)
    let a := p - (n + 1)
    (universalFactor k).PresentationAt (simpleFactor k) (a * (a + 1)) := by
~~~

Source: [VOA/Examples/Sl3LeeYang.lean](../VOA/Examples/Sl3LeeYang.lean)

~~~lean
theorem identification :
    ∃! e : Space ≃ₗ[ℂ] LeeYangSpace,
      IsVOAHom C (virasoroSimple leeYangC) e.toLinearMap ∧
      e (C).conformalVector = (virasoroSimple leeYangC).conformalVector :=
~~~

Source: [VOA/Examples/Sl3LeeYang.lean](../VOA/Examples/Sl3LeeYang.lean)

~~~lean
theorem rank_two_to_one :
    ∃! e : Space ≃ₗ[ℂ] Sl2CosetConcrete.CosetSpace,
      IsVOAHom C Sl2CosetConcrete.cosetVOA e.toLinearMap ∧
      e (C).conformalVector = Sl2CosetConcrete.cosetVOA.conformalVector :=
~~~

**Dictionary.**

* `fractionalLevel n p r hp hr hc` is the level $p/r-N$ with $N=n+2$,
  as a term of `TraceLevel n`. Its hypotheses are `n + 2 < p`, `0 < r`
  and `Nat.Coprime p r`.
* `Both k d` says that the universal and the simple coset both have the
  ordered bases, the expected dimension and a bijective vacuum
  projection in weight $d$.
* `RootGenerator k s b a i j`: the indices are distinct; $s$ has weight
  $b$; the Cartan zero modes act on $s$ with charge $a(e_i-e_j)$, in the
  sign convention of `rootCharge`; and $s$ generates the maximal graded
  ideal of $V^k$ under nonpositive current modes. `CurrentGenerator`
  means that $s$ is in the ideal and that every subspace containing $s$
  and stable under the modes $x_{(m)}$, $m\le0$, contains the ideal.
* `GroundTest k s a i j hp`: $s\ne0$ and `Recovers`. The latter says that
  some linear functional $f$ on the level-one module satisfies
  $(\mathrm{id}\otimes f)(z)=s$, where $z$ is the projection of
  $s\otimes u$ to diagonal energy zero along the image of the energy
  operator and $u$ is the ground state of the opposite charge.
* In `identification` and `rank_two_to_one`, `C` is the simple coset
  `simpleCoset level regular diagonal_regular` of section 4 at
  `level = -3/2`, and `Space` is its carrier.

**Status.** Parts 1, 2, 4 and 5 are unconditional. Part 5 agrees with the
coincidence of simple principal $W$-algebras of different ranks proved
by Linshaw; here it is obtained by a direct computation in the two
cosets ([note, section 9](CommutantsAndCosets.md)). Witnesses:
`trace_fractional`, `trace_fractional_charge`, `sl3_admissible` and
`admissible_one`.

**Part 3 is conditional and has no instance.** `RootGenerator` and
`GroundTest` carry an `OPEN` flag in their docstrings. Neither is
instantiated in Lean, at any level, so Lean does not check that the two
hypotheses can hold together. For admissible levels the first is the
form in which the description of the maximal ideal of
$V^k(\mathfrak{sl}_N)$ by one singular vector, due to Kac and Wakimoto,
would enter; that result is not formalized. The second is not a
statement from the literature. Part 4 shows that the conclusion is
true at $r=1$, by a proof that does not pass through the two
hypotheses. `admissible_presentation` should not be cited as a
presentation of $C_k$ at admissible level.
