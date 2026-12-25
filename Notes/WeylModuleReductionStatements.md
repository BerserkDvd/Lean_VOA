# Headline statements: Drinfeld–Sokolov reductions of Weyl modules

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This file documents the headline results on the principal
Drinfeld–Sokolov reductions of the Weyl modules of affine
$\mathfrak{sl}_N$, with shifted characters, in the format of the
[coset statements](CosetStatements.md): the mathematical statement, the
Lean declarations copied verbatim, and a dictionary between the two. It
accompanies the [literature note](WeylModuleReduction.md).

Each entry has four parts.

* **Mathematics.** The statement in ordinary notation.
* **Lean.** The declarations, quoted verbatim from the named file up to
  the start of the proof. Each quotation is checked against its source.
* **Dictionary.** What each Lean term means and where the Lean statement
  is stronger, weaker or differently phrased.
* **Status.** The comparison with the literature, what is not claimed,
  and where the hypotheses are instantiated. Witness names refer to
  [the non-vacuity probe](../scripts/audit/WeylModuleReductionNonVacuity.lean).

Section numbers follow the literature note. Every theorem and definition
quoted here is in the axiom audit and depends on `propext`,
`Classical.choice` and `Quot.sound` only; the definition
`DSSln.charModes`, which depends on no axiom, is not listed there.

## Conventions

* The conventions of the
  [Drinfeld–Sokolov statements](DrinfeldSokolovStatements.md), of the
  [statements on affine modules](AffineModulesStatements.md) and of the
  [statements on modules of W_N](WNModulesStatements.md) apply. In
  particular $N=n+2$, `slD n` is $\mathfrak{sl}_N$ with the trace form and
  `(slD n).h` $=N$, `FockN N` is the space of polynomials in the creation
  modes of $N$ bosons, and `gradingWN N d` its piece of degree $d$.
* `dsData n ℓ hℓ` is the complex
  $V^\ell(\mathfrak{sl}_N)\otimes(bc)^{N(N-1)/2}$ with its currents
  $J_{rs}$ and ghosts $b_{rs}$, $c^{rs}$, $r<s$, indices from $0$. The
  general theorems are stated for a structure `D : Data W N ℓ` of this
  kind on a vertex superalgebra `W`, with the hypotheses `D.Free` (free
  generation) and `D.Stress S` (a stress tensor for the currents), which
  this complex satisfies (`DSSln.dsData_free`, `DSSln.dsData_stress`).
* `D.Q χ` is the differential of the principal reduction with the
  character $\chi$ on the simple roots, `D.Q 0` $=Q_0$ the one for the zero
  character, `D.Gh` is the ghost number operator, and `D.hatSpan` is the
  span of the monomials in
  the hatted currents $\hat J_{rs}$, $s\le r$, and the ghosts $c$, applied
  to the vacuum. `D.miura hF` is the Miura map on this span, with values in
  `FockN N`.
* $\alpha=\ell+N-1$ throughout, so that the bosons have the level
  $\kappa=\ell+N$. The proof that $\alpha\ne-1$ is `alpha_ne n ℓ hℓ`.
* Matrix indices and the entries of weights are numbered from $0$, and
  $\nu^*_a=-\nu_{N-1-a}$ (`dualWeight ν`).

## 1. The complex with a shifted character

**Mathematics.** Let $C$ be the complex of $V^\ell(\mathfrak{sl}_N)$ and
$\iota:C\to C'$ a homomorphism of complexes, for example the identity, or
the inclusion of $C$ in the complex of the square-zero extension of
$V^\ell(\mathfrak{sl}_N)$ by a module. Let $f_0,\ldots,f_{N-2}$ be natural
numbers and
$$
 Q=Q_0+\sum_{r=0}^{N-2}c^{r,r+1}_{(f_r)}
$$
on $C'$. Then $Q^2=0$. Let $\eta\in\mathbb Z^N$ with
$\eta_{r+1}-\eta_r=f_r$, and let $h=\sum_t\eta_t\hat J_{tt}$. For a
state $a$ of $C$ with $h_{(0)}a=qa$ let
$a^\eta_{(m)}=\sum_j(\iota E_ja)_{(m+q-j)}$ on $C'$, with Li's operators
$E_j$ of $h$, and extend this linearly to all $a$.

1. For the differential $Q^{\mathrm{pr}}$ of the principal reduction on $C$
   $$
    Q\,a^\eta_{(m)}x=(Q^{\mathrm{pr}}a)^\eta_{(m)}x\pm a^\eta_{(m)}Qx .
   $$
2. For even states $a$, $b$ of $C$ the twisted modes satisfy the Jacobi
   identity.

**Lean.**

Source: [VOA/Examples/DSSlnTwisted.lean](../VOA/Examples/DSSlnTwisted.lean)

~~~lean
/-- The part of the differential of the character: the modes `f_r` of the ghosts `c` of the simple
roots `(r, r + 1)`. -/
def Pt : End ℂ M := ∑ r, ∑ s, chi χ r s • mode (W.Y (D.c r s)) (f r)
~~~

Source: [VOA/Examples/DSSlnTwisted.lean](../VOA/Examples/DSSlnTwisted.lean)

~~~lean
/-- **The differential with a shifted character**: the differential of the zero character plus the
modes `f_r` of the ghosts `c` of the simple roots. -/
def Qt : End ℂ M := D.Q 0 + D.Pt χ f
~~~

Source: [VOA/Examples/DSSlnTwisted.lean](../VOA/Examples/DSSlnTwisted.lean)

~~~lean
/-- **The square of the differential vanishes.** -/
theorem Qt_sq : D.Qt χ f * D.Qt χ f = 0 := by
~~~

Source: [VOA/Examples/DSSlnHom.lean](../VOA/Examples/DSSlnHom.lean)

~~~lean
/-- **A homomorphism of Drinfeld–Sokolov complexes**: an even linear map between the vertex
superalgebras that preserves the vacuum and all products and takes the currents and the ghosts to
the currents and the ghosts. -/
structure Hom (D₀ : Data W₀ N ℓ) (D : Data W N ℓ) where
  /-- The linear map. -/
  ι : M₀ →ₗ[ℂ] M
  ι_vacuum : ι W₀.vacuum = W.vacuum
  ι_mode : ∀ a n b, ι (mode (W₀.Y a) n b) = mode (W.Y (ι a)) n (ι b)
  ι_parity : ∀ p, ∀ a ∈ W₀.parity p, ι a ∈ W.parity p
  ι_J : ∀ r s, ι (D₀.J r s) = D.J r s
  ι_b : ∀ r s, ι (D₀.b r s) = D.b r s
  ι_c : ∀ r s, ι (D₀.c r s) = D.c r s
~~~

Source: [VOA/Examples/DSSlnTwistedAction.lean](../VOA/Examples/DSSlnTwistedAction.lean)

~~~lean
/-- **The current of an integral coweight**, `∑_t μ_t Ĵ_tt`. -/
def hcur (μ : Fin N → ℤ) : M := ∑ t, (μ t : ℂ) • D.Jhat t t
~~~

Source: [VOA/Examples/DSSlnTwistedAction.lean](../VOA/Examples/DSSlnTwistedAction.lean)

~~~lean
/-- **The twisted modes of the states of `D₀`** on the space of `D`: `∑_k (E_k a)₍ₙ₊q₋ₖ₎` for a
state `a` of charge `q` for the current of the coweight, with Li's operators `E_k`
(`Examples.LiJacobi`). -/
def twMode (n : ℤ) : M₀ →ₗ[ℂ] End ℂ M where
  toFun a := mode (LiOp.flowY hn φ.fields (iSup_charge μ hF) a) n
  map_add' a b := by rw [map_add, mode_add]
  map_smul' c a := by rw [map_smul, mode_smul, RingHom.id_apply]
~~~

Source: [VOA/Examples/DSSlnTwistedAction.lean](../VOA/Examples/DSSlnTwistedAction.lean)

~~~lean
theorem twMode_of_mem {q : ℤ} {a : M₀}
    (ha : a ∈ End.eigenspace (mode (W₀.Y (D₀.hcur μ)) 0) (q : ℂ)) (n : ℤ) {K : ℕ}
    (hK : ∀ k : ℕ, K ≤ k → D₀.liE μ k a = 0) (x : M) : φ.twMode hn hF n a x =
      ∑ k ∈ range K, mode (W.Y (φ.ι (D₀.liE μ k a))) (n + q - k) x := by
~~~

Source: [VOA/Examples/DSSlnTwistedAction.lean](../VOA/Examples/DSSlnTwistedAction.lean)

~~~lean
/-- **The commutator of the differential with the shifted character with a twisted mode**: for the
modes `f_r = μ_{r+1} − μ_r` it is the twisted mode of the image of the state under the differential
of the complex of the algebra. -/
theorem Qt_twMode (χ : ℂ) {f : Fin N → ℕ}
    (hf : ∀ r s : Fin N, s.val = r.val + 1 → (f r : ℤ) = μ s - μ r) (a : M₀) (n : ℤ) (x : M) :
    D.Qt χ f (φ.twMode hn hF n a x) =
      φ.twMode hn hF n (D₀.Q χ a) x + φ.twMode hn hF n (BRST.sgn W₀ a) (D.Qt χ f x) := by
~~~

Source: [VOA/Examples/DSSlnTwistedAction.lean](../VOA/Examples/DSSlnTwistedAction.lean)

~~~lean
/-- **The Jacobi identity of the twisted modes** for even states. -/
theorem twMode_jacobi {a b : M₀} (ha : a ∈ W₀.parity 0) (hb : b ∈ W₀.parity 0) (x : M) (k m n : ℤ) :
    ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz k i) •
          (φ.twMode hn hF (k + m - i) a (φ.twMode hn hF (n + i) b x) -
            negOnePow k • φ.twMode hn hF (k + n - i) b (φ.twMode hn hF (m + i) a x)) =
        ∑ i ∈ range J, cbz m i • φ.twMode hn hF (m + n - i) (mode (W₀.Y a) (k + i) b) x := by
~~~

**Dictionary.**

* `chi χ r s` is the character: $\chi$ for $s=r+1$ and zero otherwise.
  The mathematical statement is the case $\chi=1$.
* `D₀` is the complex $C$, `D` is $C'$, and `φ : D₀.Hom D` the
  homomorphism, with the linear map `φ.ι`. The names from `twMode` on are
  in the namespace `VOA.DSSln.Data.Hom`. The coweight $\eta$ is called `μ`
  in these files.
* `D₀.liE μ j` is $E_j$. The hypothesis `hn` says that on every vector only
  finitely many of the operators $E_j$ are not zero, and `hF : D₀.Free` is
  used to decompose the states into states of integral charge. Both hold
  for the complex of $V^\ell(\mathfrak{sl}_N)$.
* `BRST.sgn W₀ a` is $a$ for an even state and $-a$ for an odd one, which
  gives the sign. In the Jacobi identity the infinite sums are replaced by
  finite sums over ranges that contain all nonzero terms.

**Status.** Known (Arakawa–E. Frenkel, section 2). There is no condition on
the level except $\ell\ne-N$, under which the complex of
$V^\ell(\mathfrak{sl}_N)$, `dsData n ℓ hℓ`, is defined.

## 2. The joint kernel of the shifted screening operators

**Mathematics.** Let $\nu$ be a dominant weight and
$f_r=\nu_{N-2-r}-\nu_{N-1-r}$, and let $T_\nu$ be the space of the
polynomials in $F_{\kappa\nu}$ without the sum of the bosons that the
shifted screening operators kill
([statements on modules of W_N](WNModulesStatements.md), section 2).

1. The Miura image of a closed vector for $Q$ in the span of the hatted
   monomials lies in $T_\nu$.
2. Let $\ell$ be irrational. The Miura map is injective on the closed
   vectors of ghost number zero of this span, and every element of $T_\nu$
   is the image of such a vector.
3. Let $\alpha$ be irrational. The graded dimensions of $T_\nu$ are those
   at $\alpha=0$.
4. Let $\alpha$ be irrational. A polynomial without the sum of the bosons
   is a state of $W_N$ if and only if the screening operators of the simple
   roots, the zero modes of the vertex operators of charges
   $e_a-e_{a+1}$, kill it.

**Lean.**

Source: [VOA/Examples/DSSlnTwistedMiura.lean](../VOA/Examples/DSSlnTwistedMiura.lean)

~~~lean
/-- **The Miura image of a closed vector is killed by the screening operators with the shifted
modes**: it lies in the degenerate module `T_ν`. -/
theorem miura_mem_degenerate (hF : D.Free) (hκ : ℓ + N ≠ 0) {f : Fin N → ℕ}
    (hf : ∀ r s : Fin N, s.val = r.val + 1 → (f r : ℤ) = ν (Fin.rev s) - ν (Fin.rev r)) {v : M}
    (hv : v ∈ D.hatSpan) (hQ : D.Qt 1 f v = 0) :
    D.miura hF v ∈ degenerate (ℓ + N - 1) ν := by
~~~

Source: [VOA/Examples/DSSlnTwistedMiura.lean](../VOA/Examples/DSSlnTwistedMiura.lean)

~~~lean
/-- **The Miura map is injective on the closed vectors** of ghost number zero of the reduction with
a shifted character, at an irrational level. -/
theorem Stress.eq_zero_of_miura (hS : D.Stress S) (hF : D.Free) (hirr : ∀ q : ℚ, ℓ ≠ q) {χ : ℂ}
    {f : Fin N → ℕ} {v : M} (hv : v ∈ D.hatSpan) (hg : D.Gh v = 0) (hQ : D.Qt χ f v = 0)
    (hm : D.miura hF v = 0) : v = 0 := by
~~~

Source: [VOA/Examples/DSSlnScreeningLift.lean](../VOA/Examples/DSSlnScreeningLift.lean)

~~~lean
/-- **The polynomials killed by the shifted screening operators are Miura images of closed vectors**
of the complex with the shifted character, at an irrational level. -/
theorem Stress.exists_closed_of_degenerate (hS : D.Stress S) (hF : D.Free) (hN : N ≠ 0)
    (hirr : ∀ q : ℚ, ℓ ≠ q) {ν : Fin N → ℤ} {f : Fin N → ℕ}
    (hf : ∀ r s : Fin N, s.val = r.val + 1 → (f r : ℤ) = ν (Fin.rev s) - ν (Fin.rev r))
    {P : FockN N} (hP : P ∈ degenerate (ℓ + N - 1) ν) :
    ∃ y ∈ D.hatSpan, D.Gh y = 0 ∧ D.Qt 1 f y = 0 ∧ D.miura hF y = P := by
~~~

Source: [VOA/Examples/DSSlnShiftedCount.lean](../VOA/Examples/DSSlnShiftedCount.lean)

~~~lean
/-- **The graded dimensions of the degenerate module are those at `α = 0`**, for a dominant weight
at every irrational parameter. -/
theorem finrank_degenerate_of_irrational (d : ℕ) :
    finrank ℂ (degenerate α ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) =
      finrank ℂ (degenerate 0 ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) := by
~~~

Source: [VOA/Examples/DSSlnShiftedCount.lean](../VOA/Examples/DSSlnShiftedCount.lean)

~~~lean
/-- **`W_N` is the joint kernel of the screening operators** on the polynomials without the sum of
the bosons, at every irrational parameter `κ = α + 1`. -/
theorem screeningKernel_eq_wSubmodule_of_irrational {hα : α + 1 ≠ 0} (d : ℕ) :
    screeningKernel (n + 2) (α + 1)⁻¹ d = wSubmodule α hα (n + 2) ⊓ gradingWN (n + 2) d :=
~~~

**Dictionary.**

* The names are in the namespace `VOA.DSSln.Data`, except the last two,
  which are in `VOA.Miura`.
* The closed vectors of ghost number zero in the span represent the
  cohomology in ghost number zero, without repetitions
  (`DSSln.Data.hatCohEquiv`).
* In parts 3 and 4 the hypothesis `hκ : ∀ x : ℚ, α + 1 ≠ x`, that
  $\alpha$ is irrational, and in part 3 the one that $\nu$ is dominant come
  from the `variable` lines of the section. `screeningKernel N β d` is the
  space of the polynomials of weight $d$ without the sum of the bosons that
  the screening operators kill, for $\beta=1/(\alpha+1)$, and
  `wSubmodule α hα (n + 2)` the space of the states of $W_N$.

**Status.** Parts 1 and 2 say that at irrational levels $T_\nu$ is the
reduction of $V^\ell(\mathfrak{sl}_N)$ with the shifted character. This is
formula (3.16) of Arakawa–E. Frenkel, for the vacuum module. Part 4 is due
to Feigin and E. Frenkel at generic levels, and at irrational ones it is
Proposition 5.5 of Arakawa–Creutzig–Linshaw; it removes the irrational
parameters from the countable set of exceptional ones in the
[statements on the coset](TypeACosetStatements.md), section 2. For $\nu=0$
the injectivity in part 2 holds at every level $\ell\ne-N$, by the
[Drinfeld–Sokolov statements](DrinfeldSokolovStatements.md); for other
$\nu$ it is proved here at irrational levels. The witness
`joint_kernel_sqrt_two` instantiates the surjectivity in part 2 for the
complex of $V^\ell(\mathfrak{sl}_N)$ at $\ell=\sqrt2$, and
`screening_sqrt_two` is part 4 at $\alpha=\sqrt2$.

## 3. Weyl modules: concentration and characters

**Mathematics.** Let $F$ be an irreducible finite-dimensional
representation of $\mathfrak{sl}_N$ of highest weight $\mu$, and let
$\ell\ne-N$.

1. For all natural numbers $f_r$ the cohomology of
   $V^\ell(F)\otimes(bc)^{N(N-1)/2}$ with the differential $Q$ of section 1
   vanishes outside ghost number zero.

For a dominant weight $\nu$ the *reduction of $V^\ell(F)$ with the label
$\nu$* is the cohomology in ghost number zero for
$f_r=\nu_{N-2-r}-\nu_{N-1-r}$. Let $m_t=\sum_{i<t}(f_i+1)$ and
$$
 D=\omega_{(1)}+\sum_{t=0}^{N-1}m_t\,\hat J_{tt\,(0)},\qquad
 \omega=\omega_{\mathrm{Sug}}-\sum_{r<s}b_{rs}\,\partial c^{rs},
$$
an operator that commutes with $Q$. Let $\nu'=\mu^*$ and
$\rho_a=N-1-a$.

2. On the reduction $D$ is diagonalizable with the eigenvalues $h+m$,
   $m\in\mathbb N$, where, for the traceless part of $\mu$,
   $$
    h=\frac{(\mu,\mu+2\rho)}{2\kappa}-(\mu,\nu^*+\rho).
   $$
   The eigenspaces are finite-dimensional, and their dimensions $d_m$ are
   given by
   $$
    \sum_md_mq^m=\frac{\sum_{\tau\in S_N}\operatorname{sgn}(\tau)\,
    q^{(\nu+\rho,\;\nu'+\rho-\tau(\nu'+\rho))}}
    {\prod_{j\ge1}(1-q^j)^{N-1}} .
   $$

**Lean.**

Source: [VOA/Examples/DSSlnReductionModule.lean](../VOA/Examples/DSSlnReductionModule.lean)

~~~lean
/-- **The modes of the shifted character** for a weight `ν`: `f_r = max(ν_{N−2−r} − ν_{N−1−r}, 0)`,
and `f_{N−1} = 0`.  For a dominant weight `f_r = ν_{N−2−r} − ν_{N−1−r}` (`charModes_eq`). -/
def charModes {N : ℕ} (ν : Fin N → ℤ) (r : Fin N) : ℕ :=
  if h : r.val + 1 < N then (ν (Fin.rev ⟨r.val + 1, h⟩) - ν (Fin.rev r)).toNat else 0
~~~

Source: [VOA/Examples/DSSlnWeylReduction.lean](../VOA/Examples/DSSlnWeylReduction.lean)

~~~lean
/-- The complex of the Weyl module of an irreducible representation. -/
abbrev weylCx := weylInduced n ℓ hℓ (exists_repCasimir σ hE).choose_spec
~~~

Source: [VOA/Examples/DSSlnWeylReduction.lean](../VOA/Examples/DSSlnWeylReduction.lean)

~~~lean
/-- **The Drinfeld–Sokolov reduction of the Weyl module** `V^ℓ(F)` of `𝔰𝔩_N` with the label `ν`, for
an irreducible representation `F`: the cohomology in ghost number zero of the complex
`V^ℓ(F) ⊗ (bc)^{N(N−1)/2}` with the differential of the reduction of `V^ℓ(𝔰𝔩_N)` with the character
shifted by the modes `charModes ν`, which for a dominant weight `ν` are `ν_{N−2−r} − ν_{N−1−r}`.
For `ν = 0` it is the principal reduction. -/
def WeylReduction (ν : Fin (n + 2) → ℤ) : Type _ := (weylCx n ℓ hℓ hE).CohX (charModes ν)
~~~

Source: [VOA/Examples/DSSlnInducedVanishing.lean](../VOA/Examples/DSSlnInducedVanishing.lean)

~~~lean
/-- **The cohomology of the complex is concentrated in ghost number zero**: every closed vector of
the complex of a ghost number `g ≠ 0` is exact. -/
def _root_.VOA.DSSln.Data.Induced.Concentrated : Prop :=
  ∀ v ∈ I.space, D.Qt 1 σ v = 0 → ∀ g : ℂ, g ≠ 0 → D.Gh v = g • v →
    ∃ y ∈ I.space, D.Qt 1 σ y = v
~~~

Source: [VOA/Examples/DSSlnWeylCharacter.lean](../VOA/Examples/DSSlnWeylCharacter.lean)

~~~lean
/-- **The cohomology of the complex of a Weyl module is concentrated in ghost number zero**, at
every level `ℓ ≠ −N` and for the character shifted by any natural numbers `f_r`: a closed vector of
the complex of a ghost number `g ≠ 0` is exact. -/
theorem weylCx_concentrated (f : Fin (n + 2) → ℕ) : (weylCx n ℓ hℓ hE).Concentrated f := by
~~~

Source: [VOA/Examples/DSSlnShiftedKernel.lean](../VOA/Examples/DSSlnShiftedKernel.lean)

~~~lean
/-- **The coweight of the grading** that the differential with the shifted character preserves:
`m_t = ∑_{i<t} (f_i + 1)`. -/
def flowHt (f : Fin N → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ range t, ((if h : i < N then f ⟨i, h⟩ else 0) + 1)
~~~

Source: [VOA/Examples/DSSlnShiftedKernel.lean](../VOA/Examples/DSSlnShiftedKernel.lean)

~~~lean
/-- **The energy plus the weight of the coweight** `m`, an operator that the differential with the
shifted character preserves. -/
def flowDeg (S : M) : End ℂ M :=
  mode (W.Y (D.om S)) 1 + ∑ t : Fin N, (flowHt f t.val : ℂ) • mode (W.Y (D.Jhat t t)) 0
~~~

Source: [VOA/Examples/DSSlnWeylCharacter.lean](../VOA/Examples/DSSlnWeylCharacter.lean)

~~~lean
/-- The grading operator of the reduction of a Weyl module: the energy plus the value of the
coweight that the differential preserves. -/
def weylDegree (ν : Fin (n + 2) → ℤ) : End ℂ (WeylReduction n ℓ hℓ hE ν) :=
  (weylCx n ℓ hℓ hE).degX (charModes ν) (dsData_free n ℓ hℓ) (dsData_stress n ℓ hℓ)
~~~

Source: [VOA/Examples/DSSlnWeylCharacter.lean](../VOA/Examples/DSSlnWeylCharacter.lean)

~~~lean
/-- **The lowest eigenvalue of the grading operator**, for the highest weight `μ` and the label
`ν`. -/
def weylWeight (ℓ : ℂ) (ν μ : Fin (n + 2) → ℤ) : ℂ :=
  (2 * (ℓ + (slD n).h))⁻¹ * (casValue μ : ℂ) + weylFlow (charModes ν) μ
~~~

Source: [VOA/Examples/DSSlnWeylCharacter.lean](../VOA/Examples/DSSlnWeylCharacter.lean)

~~~lean
/-- **The character of the reduction of a Weyl module** with a dominant label `ν`, at every level
`ℓ ≠ −N`.  The grading operator is diagonalizable with the eigenvalues `h + m`, `m ∈ ℕ`, the
eigenspaces are finite-dimensional, and their dimensions are the coefficients of the character with
the two labels `ν` and `ν' = −μ ∘ rev`. -/
theorem weylReduction_character {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    ⨆ m : ℕ, End.eigenspace (weylDegree n ℓ hℓ hE ν) (weylWeight n ℓ ν μ + (m : ℂ)) = ⊤ ∧
    ∀ m : ℕ, Module.Finite ℂ (End.eigenspace (weylDegree n ℓ hℓ hE ν)
        (weylWeight n ℓ ν μ + (m : ℂ))) ∧
      (finrank ℂ (End.eigenspace (weylDegree n ℓ hℓ hE ν) (weylWeight n ℓ ν μ + (m : ℂ))) : ℤ) =
        twoLabelCount (labelWeight ν) (labelWeight (dualWeight μ)) m := by
~~~

**Dictionary.**

* `σ` is the representation on $F$, `hE : (repAction σ).Irreducible`, and
  $\mu$ is the weight of a highest weight vector `φ`, with
  `hφ : IsHighestVector σ μ φ`.
* `charModes ν` is the family $f_r$ of a dominant weight $\nu$. For other
  weights the negative differences are replaced by zero, so
  `WeylReduction … ν` is the reduction shifted by $\nu$ only for dominant
  $\nu$; part 2 assumes this (`hν`).
* The Weyl module enters through the square-zero extension of
  $V^\ell(\mathfrak{sl}_N)$ by it. `weylCx n ℓ hℓ hE` is the part of the
  complex of this extension that comes from the Weyl module, with the data
  that make it an *induced module* with the bottom $F$
  (`DSSln.Data.Induced`); its space is
  $V^\ell(F)\otimes(bc)^{N(N-1)/2}$ (`DSSln.weylInduced_space`).
* `(weylCx n ℓ hℓ hE).CohX f` is the cohomology in ghost number zero for
  the shift by the modes $f_r$: closed vectors of ghost number zero modulo
  exact ones. In the general files on induced modules, from which
  `Concentrated` is quoted, this family of modes is called `σ`.
* `flowHt f t` is $m_t$ and `D.flowDeg f S` is $D$, with `D.om S` for
  $\omega$. `weylDegree` is the operator that it induces on the classes
  (`DSSln.Data.Induced.degX`).
* `twoLabelCount` and `labelWeight` are defined in the
  [statements on modules of W_N](WNModulesStatements.md), section 4;
  `dualWeight μ` is $\nu'$.
* `weylWeight n ℓ ν μ` is $h$: `casValue μ` is $(\mu,\mu+2\rho)$, and
  `weylFlow f μ` is $\sum_tm_t\mu_t$, both for the traceless part of $\mu$.

**Status.** Known, for every simple Lie algebra and every level: Kac and
Wakimoto (Theorem 6.2) for the unshifted character, Arakawa and E. Frenkel
(Theorem 2.1 and formula (4.19)) in general. In the notation of Arakawa and
E. Frenkel the reduction with the label $\nu$ is $T^\kappa_{\mu,\nu^*}$.
Here $\ell\ne-N$. The cohomology for a shift by a coweight that is not
dominant is not treated, and it is not proved that the grading by $D$ is
that by $L_0$ of $W_N$ up to a shift. The witnesses
`concentrated_level_zero` and `character_level_zero` instantiate the
theorems at the rational level $\ell=0$, for all $N$ and all dominant
weights.

## 4. The action of W_N

**Mathematics.** Let $\nu$ be dominant and $\ell\ne-N$. The classes of the
closed states of ghost number zero of the complex of
$V^\ell(\mathfrak{sl}_N)$ are the states of $W_N$ at $\alpha=\ell+N-1$.

1. With their twisted modes of section 1, for the coweight
   $\eta_t=\nu_{N-1-t}$, the reduction of $V^\ell(F)$ with the label $\nu$
   is a module of $W_N$. For $\nu=0$ these are the modes.
2. Let $\mu$ be the highest weight of $F$, and let $T$ be an irreducible
   $W_N$-submodule of the Fock module of momentum $\kappa\nu-\mu^*$ that
   contains the vector $1$, that is $T=T_{\nu,\mu^*}$. If its graded
   dimensions are at least the coefficients of the series of section 3,
   then the reduction is an irreducible module of $W_N$, isomorphic to $T$.
   The isomorphism takes the class of the highest weight vector of $F$ to
   $1$.

**Lean.**

Source: [VOA/Examples/DSSlnStress.lean](../VOA/Examples/DSSlnStress.lean)

~~~lean
/-- **The reduction of `V^ℓ(𝔰𝔩_N)` is `W_N`**: the isomorphism of the classes in ghost number zero
of the complex with the states of `W_N` at `α = ℓ + N − 1`.  On the class of a closed state in the
span of the hatted monomials it is the Miura map (`Data.coe_cohZeroEquivW`). -/
def reductionToW : (dsData n ℓ hℓ).CohZero 1 (fun _ => 0) ≃ₗ[ℂ]
    ModeCommutant.commutant (Miura.algebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2))
      {Miura.genS (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) 1} :=
  Data.cohZeroEquivW (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) (Nat.succ_ne_zero _)
~~~

Source: [VOA/Examples/DSSlnWeylReduction.lean](../VOA/Examples/DSSlnWeylReduction.lean)

~~~lean
/-- **The action of the closed states**: the class of a closed state of ghost number zero of the
complex of `V^ℓ(𝔰𝔩_N)` acts on the reduction of the Weyl module by its modes, twisted by the
spectral flow of the label `ν`. -/
def weylAct (a : (dsData n ℓ hℓ).CohZero 1 fun _ => 0) (m : ℤ) :
    End ℂ (WeylReduction n ℓ hℓ hE ν) :=
  (weylCx n ℓ hℓ hE).twAct (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) ν)
    (dsData_free n ℓ hℓ) (charModes_eq hν) m a
~~~

Source: [VOA/Examples/DSSlnWeylReduction.lean](../VOA/Examples/DSSlnWeylReduction.lean)

~~~lean
/-- **For the label zero the closed states act by their modes.** -/
theorem weylAct_zero (a : (dsData n ℓ hℓ).closedZero 1 fun _ => 0) (m : ℤ)
    (v : (weylCx n ℓ hℓ hE).closedX (charModes 0)) :
    ∃ h : (weylCx n ℓ hℓ hE).modeL m a v ∈ (weylCx n ℓ hℓ hE).closedX (charModes 0),
      weylAct n ℓ hℓ hE (ν := 0) (fun _ _ _ => le_rfl) ((dsData n ℓ hℓ).cohZeroMk 1 _ a) m
        ((weylCx n ℓ hℓ hE).cohMk _ v) = (weylCx n ℓ hℓ hE).cohMk _ ⟨_, h⟩ :=
~~~

Source: [VOA/Examples/DSSlnWeylReduction.lean](../VOA/Examples/DSSlnWeylReduction.lean)

~~~lean
/-- **The reduction of a Weyl module as a module of `W_N`** at `α = ℓ + N − 1`, at every level `ℓ ≠
−N`: the states of `W_N`, as classes of closed states of the complex of `V^ℓ(𝔰𝔩_N)`, act by their
twisted modes (`weylReductionModule_mode`). -/
def weylReductionModule : WeakModule (wN (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n)
    (WeylReduction n ℓ hℓ hE ν) :=
~~~

Source: [VOA/Examples/DSSlnWeylReduction.lean](../VOA/Examples/DSSlnWeylReduction.lean)

~~~lean
theorem weylReductionModule_mode (a : (dsData n ℓ hℓ).CohZero 1 fun _ => 0) (m : ℤ)
    (v : WeylReduction n ℓ hℓ hE ν) :
    mode ((weylReductionModule n ℓ hℓ hE hν).YM (reductionToW n ℓ hℓ a)) m v =
      weylAct n ℓ hℓ hE hν a m v :=
~~~

Source: [VOA/Examples/DSSlnWeylReduction.lean](../VOA/Examples/DSSlnWeylReduction.lean)

~~~lean
/-- The class of a highest weight vector of `F`. -/
def weylVector (ν : Fin (n + 2) → ℤ) : WeylReduction n ℓ hℓ hE ν :=
  (weylCx n ℓ hℓ hE).cohMk (charModes ν)
    ⟨(weylCx n ℓ hℓ hE).bot φ, weylBot_mem_closedX n ℓ hℓ hE hφ⟩
~~~

Source: [VOA/Examples/DSSlnWeylReduction.lean](../VOA/Examples/DSSlnWeylReduction.lean)

~~~lean
/-- **The reductions of the Weyl modules with two labels.**  Let `F` be an irreducible
finite-dimensional representation of `𝔰𝔩_N` with the highest weight `μ`, `ν` a dominant weight and
`ℓ + N ≠ 0`.  Let `T` be an irreducible submodule of the Fock module of momentum `(ℓ + N)ν − ν'`,
`ν' = −μ ∘ rev`, over `W_N` at `α = ℓ + N − 1`, that contains the vector `1`; so `T` is the
submodule `T_{ν,ν'}` that `1` generates.  If its dimensions are at least those of the character with
the two labels, then the reduction of the Weyl module `V^ℓ(F)` with the label `ν` is an irreducible
module of `W_N`, isomorphic to `T`, with the class of the highest weight vector of `F` as the vector
`1`. -/
theorem weylReductionModule_of {P : Fin (n + 2) → ℂ}
    (hP : P = twoLabelMomentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν (dualWeight μ))
    (T : Submodule' (wFock (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n P))
    (h1T : (1 : FockN (n + 2)) ∈ T.carrier) (hirr : T.toWeakModule.IsIrreducible)
    (hdim : ∀ d : ℕ, twoLabelCount (labelWeight ν) (labelWeight (dualWeight μ)) d ≤
      (finrank ℂ (T.carrier ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) : ℤ)) :
    (weylReductionModule n ℓ hℓ hE hν).IsIrreducible ∧
      ∃ e : (weylReductionModule n ℓ hℓ hE hν).Equiv T.toWeakModule,
        ((e.toLinearEquiv (weylVector n ℓ hℓ hE hφ ν) : T.carrier) : FockN (n + 2)) = 1 := by
~~~

**Dictionary.**

* `(dsData n ℓ hℓ).CohZero 1 fun _ => 0` is the cohomology in ghost number
  zero of the principal reduction of $V^\ell(\mathfrak{sl}_N)$, and
  `reductionToW` its isomorphism with the states of $W_N$; on the class of
  a closed state in the span of the hatted monomials it is the Miura map
  (`DSSln.Data.coe_cohZeroEquivW`).
* `twAct` is the action of a class on the classes, induced by the twisted
  modes `twMode` of section 1, and `modeL` is the untwisted mode.
  `closedX f` is the space of the closed vectors of ghost number zero,
  `cohMk` the class of such a vector, and `bot φ` the vector `φ` of the
  bottom $F$ in the complex.
* `wFock α hα n P` is the Fock module of momentum $P$ as a module of
  $W_N$, and `T.toWeakModule` the submodule `T` as a module.
* Any irreducible submodule that contains $1$ is generated by $1$, so `T`
  is not a choice.

**Status.** Part 1 is known (Arakawa–E. Frenkel, section 2.1); the witness
`module_level_zero` is the case $\ell=0$. The bound for the
dimensions of $T_{\nu,\mu^*}$ that part 2 assumes is proved at irrational
levels in the [statements on the coset construction](CosetModulesStatements.md),
section 3.

## 5. Irreducibility at every irrational level

**Mathematics.** Let $\alpha$ be irrational.

1. For $1\le r\le N-1$ the module $T_{0,\omega_r}$ is spanned by at most
   $\binom Nr$ vectors modulo the products $u_{(-k)}b$, $k\ge1$, with the
   states $u$ of $W_N$ of positive weight.
2. Let $\nu$, $\mu$ be dominant weights. Every nonzero $W_N$-submodule of
   the Fock module of momentum $\kappa\nu-\mu$ that consists of
   polynomials without the sum of the bosons contains the vector $1$. The
   module $T_{\nu,\mu}$ is irreducible.
3. The products of the vectors of $T_{0,\mu}$ with those of $T_{\nu,0}$,
   for the intertwining operator between the Fock modules, lie in
   $T_{\nu,\mu}$.

**Lean.**

Source: [VOA/Examples/WNFundamental.lean](../VOA/Examples/WNFundamental.lean)

~~~lean
/-- **The fundamental modules of the second family satisfy the bound** at every irrational level:
the module `T_{0,ω_m}` is spanned by at most `C(N, m)` vectors modulo the products `u₍₋ₖ₎b` with
states `u` of `W_N` of positive weight. -/
theorem fundamentalBound (hκ : ∀ x : ℚ, α + 1 ≠ x) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n + 1) :
    FundamentalBound α hα n m := by
~~~

Source: [VOA/Examples/WNFundamental.lean](../VOA/Examples/WNFundamental.lean)

~~~lean
/-- **Every nonzero submodule contains the vector** `1`: in the polynomials without the sum of the
bosons, in the Fock module of momentum `κν − μ` for dominant weights `ν`, `μ` at an irrational
level. -/
theorem one_mem_of_irrational (P : Submodule' (wFock α hα n (twoLabelMomentum α ν μ)))
    (hP : ∀ y ∈ P.carrier, ∀ l, sumDerivN (n + 2) l y = 0) (hne : P.carrier ≠ ⊥) :
    (1 : FockN (n + 2)) ∈ P.carrier :=
~~~

Source: [VOA/Examples/WNFundamental.lean](../VOA/Examples/WNFundamental.lean)

~~~lean
/-- **The modules of `W_N` with two labels are irreducible at every irrational level**: the module
`T_{ν,μ}` for dominant weights `ν`, `μ`. -/
theorem twoLabelModule_irreducible_of_irrational : (twoLabelModule α hα n ν μ).IsIrreducible :=
~~~

Source: [VOA/Examples/WNTwoLabelProducts.lean](../VOA/Examples/WNTwoLabelProducts.lean)

~~~lean
/-- **The products of the modules of the two families**: at an irrational level the products of the
vectors of `T_{0,μ}` with the vectors of `T_{ν,0}` lie in `T_{ν,μ}`. -/
theorem tInt_families_mem {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) {b x : FockN (n + 2)}
    (hb : b ∈ (twoLabelSub α hα n 0 μ).carrier)
    (hx : x ∈ (twoLabelSub α hα n ν 0).carrier) (k : ℤ) :
    (tInt α hα n ν 0 μ).act b k x ∈ (twoLabelSub α hα n ν μ).carrier := by
~~~

**Dictionary.**

* `FundamentalBound` is the bound of the
  [statements on modules of W_N](WNModulesStatements.md), section 7.
* The hypotheses of the second and third declaration, that
  $\alpha+1$ is not rational and that $\nu$, $\mu$ are dominant, are in the
  `variable` lines of the section. In the second one
  `sumDerivN (n + 2) l y = 0` for all `l` says that the polynomial `y` does
  not contain the sum of the bosons.
* `tInt α hα n ν 0 μ` is the intertwining operator from the Fock modules
  of momenta $-\mu$ and $\kappa\nu$ to that of momentum $\kappa\nu-\mu$.

**Status.** The irreducibility is known for the modules defined by the
reduction (Arakawa–E. Frenkel, Theorems 2.3 and 4.3). The witness
`irreducible_sqrt_two` instantiates it at $\alpha=\sqrt2$, for all $N$ and
all dominant weights.
