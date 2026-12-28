# Hilbert’s twelfth problem: A complete Lean-verified proof of the combined formulation

**Francesco Baccetti** · Research conducted with GPT-6.3 Astra

[Paper (PDF)](paper/combined.pdf) · [LaTeX](paper/combined.tex) · [Lean proof](Research/Combined.lean) · [Published statement](https://github.com/conjectures-io/conjectures-validator/blob/d2e4ba3398dd5a5337478154d483a50d240ac030/docs/review-decisions/2026-11-16-hilbert12-combined/Hilbert12Combined.lean) · [Verify](#verify)

The theorem `TorsionFields.hilbert12_combined` proves `Hilbert12.Hilbert12Combined` as specified by Conjectures.io on November 16, 2026. For every number field embedded in the complex numbers, one analytic recipe works at **every signed modulus**. Its special values generate the exact ray field and transform by the Artin action. The same fields satisfy the conductor–discriminant formula, the finite catalogue requirements, and both classical benchmarks.

The general recipe uses a [residue test over the base field](Research/Combined/StableOrbit.lean) and [entire interpolation](Research/Combined/EntireRecipe.lean). The points label signed ideal classes, not extension generators. Over imaginary quadratic fields the [formal CM proof](Research/Combined/ClassicalCM.lean) uses the actual $j$ and Weber values on the full integer lattice, including the unit modulus and the exceptional square and cube cases.

**Scope and credit.** [Henriksson, Theorem C](https://doi.org/10.5281/zenodo.25321184) previously claimed the same formulation in ordinary mathematics. This project gives a kernel-checked proof of the precise Lean proposition. It builds on the arithmetic methods and [Lean library of Howe, Huffman, Kohlmeyer and Kruer](https://github.com/JENW1N/signed-ray-class-fields-lean) and on Nyll. The formulation does not require canonical labels, automorphy or Stark units. The papers have not been peer reviewed.

## The universal function

[Companion paper (PDF)](paper/hilbert12.pdf) · [LaTeX](paper/hilbert12.tex) · [Formal statements](Audit.lean)

Over the rationals, the values of the exponential $e^{2\pi i t}$ at rational arguments generate the maximal abelian extension. Hilbert’s twelfth problem asks what can play the same role over other number fields.

We construct **one holomorphic function for all number fields**. For each field $K$ embedded in the complex numbers, choose one primitive element $x$ before specifying an extension. At rational arguments $t$, each value $G(x,t)$ generates a finite abelian extension of $K$. For every finite abelian extension $L/K$, **every** rational argument of sufficiently large reduced denominator gives a field containing $L$. The normalized trace to $L$ generates it and is a normal basis generator over every intermediate field.

### Proof outline

1. **Define the function.** A [fixed grid of polynomials](Universal/Core.lean) gives a normally convergent series. At roots of unity the series terminates. Its [Taylor coefficients](Universal/TaylorArithmetic.lean) are calculated by finite rational operations.
2. **Find the characters.** The [signed transfer argument](Universal/Transfer.lean) uses the work of [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2612.02201v1). [Small representatives](Universal/PrimitiveUnit.lean) place the characters on the grid. The [real places](Universal/ContinuousSupport.lean) determine exactly which characters occur.
3. **Separate the fields.** The [Fourier estimates](Universal/Harmonic.lean) prevent cancellation. They give [the field at each principal root](Universal/ExactLevels.lean) and [complete normality](Universal/Projection.lean) for all sufficiently large orders, not just a subsequence.
4. **Compute the action.** The [ground-field algorithm](Universal/Arithmetic.lean) produces the conjugates and defining polynomial from a ray quotient. [Windings](Universal/WindCongruences.lean) realize the action by analytic continuation. The [smaller prime bound](Universal/Prime/Acceleration.lean) uses OpenAI’s [Dedekind zeta critical-line theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/384.md); generation does not depend on it.

## Geometric classification

The [geometric paper](paper/frobenius-fields.pdf) asks which fields **all** the periodic points of one proper scheme with commuting Frobenius lifts generate. The [Lean statement](Research/Geometry/Statement.lean) and [proof](Research/Geometry/ExactProper.lean) give both directions, including bad reduction and non-surjective operators. For some CM fields of degree $2g$, the least dimension allowing an infinite extension beyond the cyclotomic field is $2^{g-1}$.

The [containment theorem](Research/Geometry/GeometricCriterion.lean) also covers nonproper schemes. The [rank obstruction](Research/Geometry/Missing.lean) excludes a single such scheme generating the full abelian closure in positive unit rank. These are restrictions on the geometric formulation, not on the analytic construction above. The paper distinguishes earlier results from the exact proper-field classification and explains where the Lean proofs use different arguments.

## Verify

With Lean 4.35.0-rc2 (mise or elan), Git, `curl` and `sha256sum` or `shasum`, run:

```sh
sh verify.sh research
```

This builds the combined theorem, the geometric theorems and the [integer-sampling paper](paper/integer-values.pdf). It verifies the SHA-256 of the original specification, compiles it separately, checks that the theorem has exactly the published proposition as its type and substitutes the independently compiled declarations for kernel replay. The first run downloads pinned dependencies and the mathlib cache.

The [kernel replay](audit/KernelReplay.lean) checks proof terms in a fresh environment over Lean and mathlib and rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`. To verify only the universal function paper and [Audit.lean](Audit.lean), run:

```sh
sh verify.sh
```

The [geometric entry point](Research/Geometry.lean) lists the principal theorems. The CM construction uses OpenAI’s critical-line proof to [generate signed ray classes by degree-one primes](Research/Geometry/PrimeOneFrob.lean), but does not use either analytic generator theorem. The replay checks this dependency. The abelian-scheme construction uses [AxiomMath](https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301); see the [notice](vendor/ERH-NOTICE) and [attribution](vendor/ERH-ATTRIBUTION.md).

The [order-five example](Universal/Example.lean) is proved in Lean. Two optional checks use PARI/GP and Python with FLINT:

```sh
gp -fq verify_cubic.gp
uv run verify_level5.py
```

The [Lake manifest](lake-manifest.json) pins mathlib, [signed ray class fields](https://github.com/JENW1N/signed-ray-class-fields-lean/tree/59e7c7ed8c97abba452c1425e6dbe2067176db65) and [Nyll](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/fbd320cd8b1b06487c58227e92eb135794267709). The repository includes selected sources from [OpenAI](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70), adapted to the pinned toolchain. Their licenses are in [vendor](vendor/).
