# Errata and deviations

**Source** · [Samuil Petkov, Hexagon 2612.01617v1](https://hexagonmath.org/2612.01617v1)

The comparison covers the hypotheses of the results exported from [the solution](../Solution.lean) and [the library](../Marcus62/). We count a source error only when the text can be shown to assert a false statement. There are **zero source errata recorded and one scope note**. This record makes no priority or peer-review claim.

## Formal scope

**The transport step in Lean is conditional.** The argument `bridge : SchurWeyl3ChannelHWBridge` occurs in `marcus_m6k2_all_rank` and both equality statements. It packages the representation-theoretic input. The rational certificates alone cannot supply that input. The code therefore formalizes a reduction and finite checks, even though the preprint presents a broader conclusion.

The theorem signatures determine what a Lean application must provide. An axiom report does not enumerate hypotheses passed as arguments.
