# A three-channel reduction for block permanents at order six

**Samuil Petkov** · [Hexagon 2612.01617v1](https://hexagonmath.org/2612.01617v1) · [Lean sources](Marcus62/) · [Arithmetic checks](anc/)

The order-six case has six blocks along the diagonal, each of size two. The proof organizes the comparison into three matrix calculations. [Rational certificates](Marcus62/LDLtCertificates.lean) and the [factorization proof](Marcus62/LDLtCore.lean) handle positivity. The remaining step is to transport this conclusion to the original block permanent.

<!-- mathematical-illustration -->
## What disappears when twelve rows have to travel in pairs?

Match each of twelve rows to a different column, multiply the twelve selected entries, then add up the products. This gives the **permanent**. Now group both rows and columns into pairs. Replacing each $2\times2$ block by its permanent and taking the permanent again keeps exactly the matchings that send each row pair to a single column pair. On a matrix of ones, that leaves just $46{,}080$ of $479{,}001{,}600$ matchings.

For complex entries, the discarded products can cancel. Why should their sum be nonnegative? Petkov’s preprint argues that it is for every $12\times12$ Hermitian positive semidefinite matrix. The proof combines three ways of dividing the six pairs, $5+1$, $4+2$ and $3+3$. Lean checks rational factorizations for all three and assumes the representation-theoretic step connecting them to the permanent.

![Two matchings of twelve rows to twelve columns. The left keeps all six pairs intact and the right splits the turquoise and coral pairs.](docs/intuition/motion.gif)

The two routes represent the two classes of matchings, with exact counts that also give their contributions for the all-ones matrix.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## What the proof covers

**The transport step in Lean is conditional.** The argument `bridge : SchurWeyl3ChannelHWBridge` occurs in `marcus_m6k2_all_rank` and both equality statements. It packages the representation-theoretic input. The rational certificates alone cannot supply that input. The code therefore formalizes a reduction and finite checks, even though the preprint presents a broader conclusion.

## Rebuild and inspect the proof

Install Git and [Elan](https://github.com/leanprover/elan). Run the following in a fresh checkout. A short checkout path helps on Windows. The toolchain is Lean 4.36.0 and the [dependency manifest](lake-manifest.json) pins [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

~~~sh
lake exe cache get
lake build Solution
lake env lean Marcus62/VerifyAxioms.lean
~~~

[Solution.lean](Solution.lean) imports the proof library. The [audit](Marcus62/VerifyAxioms.lean) has 100 probes. Check each report for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The exported statements can have substantive mathematical hypotheses even when the reports contain only standard axioms.

## Reproduce the supporting calculations

Use a fresh Python 3 environment with assertions enabled. Some checks are computationally intensive.

~~~sh
python -m pip install numpy
python -I anc/verify_m6k2_exact.py
~~~

The Python script checks the matrix data and rational certificates. The text tables and C++ source provide a second implementation for selected checks.

## Errata and deviations

[The coverage note](docs/ERRATA-AND-DEVIATIONS.md) records one scope comparison and no verified source errata.

## Attribution and reuse

Cite Samuil Petkov, [the preprint and its disclosure](https://hexagonmath.org/2612.01617v1) and the commit used. This public snapshot contains the proof sources and excludes the separate exercise statements with proof holes. The Lean project retains its [Apache 2.0 license](LICENSE). The deposited ancillary material is reproduced under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper reports substantial AI assistance.
