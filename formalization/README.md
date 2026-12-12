# Complex Weierstrass curves in Lean 4

**Partial formalization of [the preprint](../iuzhakov-complex-weierstrass-real-bases.pdf).** Lean verifies the smooth and critical cases in full. Lean also verifies the entire slicing argument for Theorem B. Both theorems still require the rough space graph estimate.

[Statements](ComplexWeierstrass/Statements.lean) · [Proof guide](ProofGuide.md) · [Audit](Audit.lean)

## What is checked

The series has arbitrary real base $b>1$ and arbitrary prescribed phases. We use real representatives of phases modulo one. [Curve.lean](ComplexWeierstrass/Curve.lean) proves agreement with the exponential series, and [Statements.lean](ComplexWeierstrass/Statements.lean) identifies the series starting at index one. The graph lives in $\mathbb R\times\mathbb C$ with the max product metric. The complex plane has its usual Euclidean norm.

`Dimensions F E d` means Hausdorff dimension $d$ and two-sided box dimension $d$ for the image, and exact dimension $d$ for the pushforward of normalized length. [Box.lean](ComplexWeierstrass/Box.lean) uses finite covers of diameter at most $r$ at every sufficiently small scale. [Mass.lean](ComplexWeierstrass/Mass.lean) uses all positive radii tending to zero. The full targets allow bounded Lebesgue measurable sets of positive measure.

| Range | Checked conclusion | Lean declaration |
| --- | --- | --- |
| $\alpha>1$ | All six conclusions for $g=0$, with common dimension one | [smooth_dimensions](ComplexWeierstrass/Isolation.lean) |
| $\alpha\ge 1$ | All three graph conclusions for every locally Lipschitz $g$ | [graph_endpoint_dimensions](ComplexWeierstrass/Targets.lean) |
| $\alpha=1$ | All six conclusions for every locally Lipschitz $g$, with common dimension one | [critical_dimensions](ComplexWeierstrass/Critical.lean) |
| $\alpha=1$ | Every level of the unperturbed curve has zero length on bounded measurable time sets | [critical_level_null](ComplexWeierstrass/Isolation.lean) |
| $0<\alpha<1$ | Both sharp upper bounds for Hausdorff dimension, upper box dimension, and upper local dimension | [upper_bounds](ComplexWeierstrass/Bounds.lean), [curve_covers](ComplexWeierstrass/Covers.lean), [local_upper](ComplexWeierstrass/Local.lean) |
| $0<\alpha<1$ | Image lower bound $1$ and graph lower bound $2-\alpha$, including lower mass exponents | [projection_bounds](ComplexWeierstrass/Projection.lean), [graph_lower](ComplexWeierstrass/Bounds.lean) |
| $0<\alpha<1$ | A graph lower mass exponent $s>1$ implies an image lower mass exponent $(s-1)/(1-\alpha)$ | [curve_range](ComplexWeierstrass/Range.lean) |

Theorems in the last three rows allow every locally Lipschitz perturbation. An upper bound described as sharp refers to the exponent in the paper. Its matching lower bound remains a separate goal.

## The remaining estimate

[both_iff_rough_graph](ComplexWeierstrass/Slicing.lean) proves the equivalence

$$
\text{TheoremA}\land\text{TheoremB}\quad\Longleftrightarrow\quad\text{RoughGraphInput}.
$$

The [remaining proposition](ComplexWeierstrass/Statements.lean) concerns the unperturbed space graph with $0<\alpha<1$ on each symmetric interval $[-R,R]$ of positive radius. Write $\mu$ for the pushforward of normalized length and $d=\min(3-2\alpha,1/\alpha)$. For every $0\le t<d$ one needs $\mu(B(z,r))\le r^t$ for almost every centre $z$ and all sufficiently small $r>0$. The input is an explicit hypothesis wherever needed.

## Compact sections

[compact_section](ComplexWeierstrass/Slicing.lean) is a general slicing theorem for a complex-valued $\alpha$-Hölder function. Given a lower local dimension of at least $3-2\alpha$ for its graph measure, it constructs a compact set of times of Hausdorff and box dimension $1-\alpha$. Its image and space graph both have Hausdorff and box dimension $2-2\alpha$. The construction uses the same level for every exponent and all three sets.

[theoremB_of_theoremA](ComplexWeierstrass/Slicing.lean) applies this theorem to the series starting at index one. There is no separate slicing assumption or external projection theorem. An unconditional proof of Theorem B for the series would still require establishing the relevant graph estimate. See the [proof guide](ProofGuide.md) for the conditional measure and covering arguments.

## Reproduce the checks

Use Git and elan. Run these commands from this directory.

```sh
lake exe cache get
bash verify.sh
```

`lake exe cache get` downloads precompiled Mathlib dependencies and can be omitted if the cache is present. The toolchain is Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib and the real Weierstrass project. The entry point [ComplexWeierstrass.lean](ComplexWeierstrass.lean) imports the project modules.

The script scans proof sources for proof bypasses, runs Lake, and invokes Lean on the audit. The audit checks transitive axiom dependencies of declarations in the two project namespaces against `propext`, `Classical.choice` and `Quot.sound`. It prints selected dependencies, both targets, and the remaining input and the critical statement. It does not certify the existence of proofs of the targets.

## Source lineage

- [Real Weierstrass project](https://github.com/ppadfoot/weierstrass-real-bases/tree/f120e6bcefc48b9d6e3d2943949d7de7db6190bb/formalization) supplies the scalar theorem, phase and Fourier tools. The cover and mass arguments adapt its scalar proofs to the present dimensions.
- [Takagi project](https://github.com/ppadfoot/takagi-real-bases/tree/7d186eaa0ff42b4930bbdc134d60055761eb229e/formalization) supplies the eleven ported modules under [Takagi](Takagi). The port moves them from Lean 4.19.0 to 4.33.1. No theorem about a complex curve is assumed through that port.
