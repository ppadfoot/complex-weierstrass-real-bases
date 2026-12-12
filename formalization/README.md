# Complex Weierstrass curves in Lean 4

**Partial formalization of [the preprint](../iuzhakov-complex-weierstrass-real-bases.pdf).** The smooth case is complete. The critical graph is complete. The rough case, the critical image, and Theorem B are open in this Lean development.

[Statements](ComplexWeierstrass/Statements.lean) · [Proof guide](ProofGuide.md) · [Audit](Audit.lean)

## What is checked

The series has arbitrary real base $b>1$ and arbitrary prescribed phases. We use real representatives of phases modulo one. [Curve.lean](ComplexWeierstrass/Curve.lean) proves agreement with the exponential series, and [Statements.lean](ComplexWeierstrass/Statements.lean) identifies the series starting at index one. The graph lives in $\mathbb R\times\mathbb C$ with the max product metric. The complex plane has its usual Euclidean norm.

`Dimensions F E d` means Hausdorff dimension $d$ and two-sided box dimension $d$ for the image, and exact dimension $d$ for the pushforward of normalized length. [Box.lean](ComplexWeierstrass/Box.lean) uses finite covers of diameter at most $r$ at every sufficiently small scale. [Mass.lean](ComplexWeierstrass/Mass.lean) uses all positive radii tending to zero. The full targets allow bounded Lebesgue measurable sets of positive measure.

| Range | Checked conclusion | Lean declaration |
| --- | --- | --- |
| $\alpha>1$ | All six conclusions for $g=0$, with common dimension one | [smooth_dimensions](ComplexWeierstrass/Isolation.lean) |
| $\alpha\ge 1$ | All three graph conclusions for every locally Lipschitz $g$ | [graph_endpoint_dimensions](ComplexWeierstrass/Targets.lean) |
| $\alpha=1$ | Every level of the unperturbed curve has zero length on bounded measurable time sets | [critical_level_null](ComplexWeierstrass/Isolation.lean) |
| $0<\alpha<1$ | Both sharp upper bounds for Hausdorff dimension, upper box dimension, and upper local dimension | [upper_bounds](ComplexWeierstrass/Bounds.lean), [curve_covers](ComplexWeierstrass/Covers.lean), [local_upper](ComplexWeierstrass/Local.lean) |
| $0<\alpha<1$ | Image lower bound $1$ and graph lower bound $2-\alpha$, including lower mass exponents | [projection_bounds](ComplexWeierstrass/Projection.lean), [graph_lower](ComplexWeierstrass/Bounds.lean) |
| $0<\alpha<1$ | A graph lower mass exponent $s>1$ implies an image lower mass exponent $(s-1)/(1-\alpha)$ | [curve_range](ComplexWeierstrass/Range.lean) |

Theorems in the last three rows allow every locally Lipschitz perturbation. An upper bound described as sharp refers to the exponent in the paper. Its matching lower bound remains a separate goal.

## Outstanding statements

[theoremA_iff_two_inputs](ComplexWeierstrass/Isolation.lean) proves the equivalence

$$
\text{TheoremA}\quad\Longleftrightarrow\quad
\text{RoughGraphInput}\ \land\ \text{CriticalImageInput}.
$$

These are [defined propositions](ComplexWeierstrass/Statements.lean). Neither input is supplied as an axiom. Both concern every symmetric interval $[-R,R]$ of positive radius. Write $\mu$ for the appropriate pushforward of normalized length. The required ball bound is that for each $0\le t<d$, almost every centre $z$ satisfies $\mu(B(z,r))\le r^t$ for all sufficiently small $r>0$.

1. Prove this for the unperturbed space graph with $0<\alpha<1$ and $d=\min(3-2\alpha,1/\alpha)$.
2. Prove this for the planar image at $\alpha=1$ with $d=1$, including every locally Lipschitz perturbation.

Theorem B requires the compact exceptional time set. [plus_graph_input](ComplexWeierstrass/Statements.lean) derives the graph law needed for the slicing argument from the first input. The slicing construction is still missing.

## Reproduce the checks

Use Git and elan. Run these commands from this directory.

```sh
lake exe cache get
bash verify.sh
```

`lake exe cache get` downloads precompiled Mathlib dependencies and can be omitted if the cache is present. The toolchain is Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib and the real Weierstrass project. The entry point [ComplexWeierstrass.lean](ComplexWeierstrass.lean) imports the project modules.

The script scans proof sources for proof bypasses, runs Lake, and invokes Lean on the audit. The audit checks transitive axiom dependencies of declarations in the two project namespaces against `propext`, `Classical.choice` and `Quot.sound`. It prints selected dependencies, both targets, and both residual inputs. It does not certify the existence of proofs of the targets.

## Source lineage

- [Real Weierstrass project](https://github.com/ppadfoot/weierstrass-real-bases/tree/f120e6bcefc48b9d6e3d2943949d7de7db6190bb/formalization) supplies the scalar theorem, phase and Fourier tools. The cover and mass arguments adapt its scalar proofs to the present dimensions.
- [Takagi project](https://github.com/ppadfoot/takagi-real-bases/tree/7d186eaa0ff42b4930bbdc134d60055761eb229e/formalization) supplies the eleven ported modules under [Takagi](Takagi). The port moves them from Lean 4.19.0 to 4.33.1. No theorem about a complex curve is assumed through that port.
