# Complex Weierstrass curves in Lean 4

**Partial formalization of [the preprint](../iuzhakov-complex-weierstrass-real-bases.pdf).** Lean verifies the smooth and critical cases in full. Lean also verifies the entire slicing argument for Theorem B. **Both theorems are proved for all rational and quadratic bases, all transcendental bases and every $b>1$ for which $1/b$ is not an algebraic integer.** For every real base the two theorems hold outside a finite list of possible exceptions. The union of the candidate pairs over all bases is countable. The outstanding proof concerns a single boundary value at certain algebraic bases of degree at least three.

[Statements](ComplexWeierstrass/Statements.lean) · [Proof guide](ProofGuide.md) · [Audit](Audit.lean)

## What is checked

The series has arbitrary real base $b>1$ and arbitrary prescribed phases. We use real representatives of phases modulo one. [Curve.lean](ComplexWeierstrass/Curve.lean) proves agreement with the exponential series, and [Statements.lean](ComplexWeierstrass/Statements.lean) identifies the series starting at index one. The graph lives in $\mathbb R\times\mathbb C$ with the max product metric. The complex plane has its usual Euclidean norm.

`Dimensions F E d` means Hausdorff dimension $d$ and two-sided box dimension $d$ for the image, and exact dimension $d$ for the pushforward of normalized length. [Box.lean](ComplexWeierstrass/Box.lean) uses finite covers of diameter at most $r$ at every sufficiently small scale. [Mass.lean](ComplexWeierstrass/Mass.lean) uses all positive radii tending to zero. The full targets allow bounded Lebesgue measurable sets of positive measure.

| Range | Checked conclusion | Lean declaration |
| --- | --- | --- |
| Every $b>1$ | Both theorems outside a finite set of exponents for each base. The set of candidate pairs is countable. | [finite_per_base and both_outside_countable](ComplexWeierstrass/ResponseConclusion.lean) |
| Two nonzero contracting conjugates of distinct moduli | Both theorems for all exponents in their stated ranges | [distinct_graph and theoremA_verified, theoremB_verified](ComplexWeierstrass/ResponseRange.lean) |
| $\alpha>1$ | All six conclusions for $g=0$, with common dimension one | [smooth_dimensions](ComplexWeierstrass/Isolation.lean) |
| $\alpha\ge 1$ | All three graph conclusions for every locally Lipschitz $g$ | [graph_endpoint_dimensions](ComplexWeierstrass/Targets.lean) |
| $\alpha=1$ | All six conclusions for every locally Lipschitz $g$, with common dimension one | [critical_dimensions](ComplexWeierstrass/Critical.lean) |
| $\alpha=1$ | Every level of the unperturbed curve has zero length on bounded measurable time sets | [critical_level_null](ComplexWeierstrass/Isolation.lean) |
| Quadratic $b>1$, including the golden ratio | Both theorems throughout their stated ranges | [theoremA_quadratic and theoremB_quadratic](ComplexWeierstrass/Quadratic.lean) |
| $0<\alpha<1$ and some conjugate satisfies $0< b^{1-\alpha}\lvert c\rvert <1$ | Both theorems in their stated ranges | [graph_fast](ComplexWeierstrass/FastConjugate.lean), [theoremA_covered and theoremB_covered](ComplexWeierstrass/Quadratic.lean) |
| Algebraic degree $m$ and $(1-\alpha)(m-1)<1$ | Both theorems in their stated ranges | [fast_of_low](ComplexWeierstrass/DegreeBound.lean), [Covered.graph](ComplexWeierstrass/Quadratic.lean) |
| Rational $b>1$, including all integers $b\ge2$ | Both theorems, including arbitrary prescribed phases in Theorem A | [theoremA_rational and theoremB_rational](ComplexWeierstrass/Reciprocal.lean) |
| $1/b$ is not an algebraic integer | Both theorems | [theoremA_of_inverse and theoremB_of_inverse](ComplexWeierstrass/Reciprocal.lean) |
| Transcendental $b>1$ | All of Theorem A and the compact-set conclusion of Theorem B in its stated range | [theoremA_transcendental and theoremB_transcendental](ComplexWeierstrass/Transcendental.lean) |
| $0<\alpha<1$ | Both sharp upper bounds for Hausdorff dimension, upper box dimension, and upper local dimension | [upper_bounds](ComplexWeierstrass/Bounds.lean), [curve_covers](ComplexWeierstrass/Covers.lean), [local_upper](ComplexWeierstrass/Local.lean) |
| $0<\alpha<1$ | Image lower bound $1$ and graph lower bound $2-\alpha$, including lower mass exponents | [projection_bounds](ComplexWeierstrass/Projection.lean), [graph_lower](ComplexWeierstrass/Bounds.lean) |
| $0<\alpha<1$ | A graph lower mass exponent $s>1$ implies an image lower mass exponent $(s-1)/(1-\alpha)$ | [curve_range](ComplexWeierstrass/Range.lean) |

Theorems in the last three rows allow every locally Lipschitz perturbation. An upper bound described as sharp refers to the exponent in the paper. Its matching lower bound is pending only in the reciprocal case below.

## The remaining estimate

[ResponseConclusion.lean](ComplexWeierstrass/ResponseConclusion.lean) states Theorems A and B at a fixed pair as `ResultA b a` and `ResultB b a`. The declaration `statements_iff` checks that quantifying these over the original domain gives the original targets. The declaration `both_outside_countable` proves both results away from a **single countable set of pairs** with finite sections at every base. These are possible gaps in the Lean coverage. No failure of a dimension formula is asserted.

A number $\gamma>0$ is an admissible step at $b$ if some $c$ with $|c|=b^{-\gamma}$ generates the same phase group as $b$. [ConjugateGroup.lean](ComplexWeierstrass/ConjugateGroup.lean) supplies such a step whenever $1/b$ is an algebraic integer. Every nonzero contracting algebraic conjugate gives an admissible step. Then the following tests apply.

* For any admissible $\gamma$, both theorems hold unless $\alpha=1-n\gamma$ for a positive integer $n$ with $n\gamma<1$. This gives a finite list.
* **Two different admissible steps imply both theorems at every parameter.** For the smaller step, the larger one handles its boundary by the fast conjugate argument.
* With only one admissible step $\gamma<1$, the single parameter $\alpha=1-\gamma$ controls the full list by iteration of [graph_step](ComplexWeierstrass/ResponseDescent.lean).

More precisely, [both_iff_single](ComplexWeierstrass/ResponseRange.lean) proves

$$
\text{TheoremA}\land\text{TheoremB}\quad\Longleftrightarrow\quad\text{SingleBoundary}.
$$

The [remaining proposition](ComplexWeierstrass/ResponseRange.lean) concerns $b>1$ with $1/b$ an algebraic integer and a unique admissible $\gamma$ in the sense above, satisfying $\gamma<1$. At $\alpha=1-\gamma$, write $\mu$ for the pushforward of normalized length on $[-R,R]$, $R>0$, by the unperturbed space graph with arbitrary phases. For $0\le t<\min(3-2\alpha,1/\alpha)$ one needs $\mu(B(z,r))\le r^t$ for almost every centre $z$ and all sufficiently small $r>0$. This estimate has yet to be verified. The [proof guide](ProofGuide.md#differentiation-in-the-transverse-parameter) explains the finite-scale argument and its boundary.

At this boundary, [critical_shear](ComplexWeierstrass/BoundaryShear.lean) proves a uniform approximation by a nonzero linear shear on phases of arbitrarily high probability. Its error can be made arbitrarily small relative to the coarse height scale. The [proof guide](ProofGuide.md#a-finite-approximation-at-equality) gives the precise quantifiers and explains the outstanding mass comparison.

## Transfer and free phases

[Physical.lean](ComplexWeierstrass/Physical.lean) proves a sufficient condition in terms of finite-scale translated Haar averages for a pair of bilateral increments. [Simultaneous.lean](ComplexWeierstrass/Simultaneous.lean) obtains these averages from a uniform decay statement in probability for simultaneous returns. These criteria are valid at every base.

For transcendental bases the phase group is the full torus. [CirclePair.lean](ComplexWeierstrass/CirclePair.lean) bounds the probability of a planar return for two freely rotating harmonics when their relative angle is regular. [FreeAngles.lean](ComplexWeierstrass/FreeAngles.lean) applies this to the whole series and bounds the probability of failing to find a regular pair. [Transcendental.lean](ComplexWeierstrass/Transcendental.lean) then proves the simultaneous bound by integration over the time offset. The independent rotations used in this argument are unavailable for general algebraic bases.

## Transfer from ergodic laws

[main_of_ergodic](ComplexWeierstrass/ErgodicStationary.lean) gives a sufficient input for both theorems. For each algebraic base and rough exponent, consider **only** shift-ergodic phase laws invariant under translation by the physical phase group. For almost every phase under each such law, the bilateral planar height measure on the unit interval must have lower exponent at least $\min(2,1/\alpha)$. No prescribed phase or graph estimate appears in this input.

The transfer is checked, including the passage to ergodic components, measurability of the lower dimension test, compact selection of scales, and the graph bound for arbitrary phases. The planar lower estimate is still needed for the residual parameters specified above. The [proof guide](ProofGuide.md) describes the distinction between this route and the uniform coset test above.

## Exact dimension for each ergodic phase law

Fix any real $b>1$, $0<\alpha<1$, $\lambda=b^{-\alpha}$ and an ergodic phase probability $P$ as above. [exact_height](ComplexWeierstrass/ReturnDimension.lean) gives one number $t=t(P,b,\lambda)$ and a full set of phases on which the bilateral planar height has exact dimension $t$ for **every** finite time measure absolutely continuous with respect to length. [exact_origin](ComplexWeierstrass/StationaryOrigin.lean) gives the same local dimension at zero for the image of length on $[-1,1]$ for almost every phase. The [bounds and criterion](ComplexWeierstrass/ReturnCriterion.lean) are

$$
1\le t(P,b,\lambda)\le\min(2,1/\alpha).
$$

The missing assertion on the ergodic route is equality at the upper endpoint for every such $P$ in the parameter range of the remaining proposition. The theorem `rate_iff_ergodic` proves equivalence to the ergodic input above. [ProofGuide.md](ProofGuide.md) describes the weight used to obtain a bounded information increment.

[exact_graph](ComplexWeierstrass/StationaryGraph.lean) gives exact dimension $1+(1-\alpha)t$ for the bilateral space graph under the same phase law and for all finite absolutely continuous time measures. More generally, [rectangle_rate](ComplexWeierstrass/Rectangles.lean) gives the exponential mass rate $\log b-t\log q$ for time radius $b^{-n}$ and height radius $(\lambda q)^n$, for each fixed $0<q<1$. These identities hold without the missing equality for $t$.

## All directions at once

For every real $b>1$, $b^{-1}<\lambda<1$ and $0<t<1$, [common_strips](ComplexWeierstrass/CommonStrips.lean) gives increasing closed sets $E_j$ in phase and time. Each phase has a full-length union of time sections. For each $j$ the bound $B_j r^t$ holds on that section for **all** planar strips of half-width $0<r\le 1$. The direction can be chosen after the restriction. [StripMeasures.lean](ComplexWeierstrass/StripMeasures.lean) connects this estimate to the Fourier integral in an oriented frequency slab.

[Mixture.lean](ComplexWeierstrass/Mixture.lean) proves simultaneous estimates on balls and strips for conditional mixtures of absolutely continuous components. [VerticalRate.lean](ComplexWeierstrass/VerticalRate.lean) proves the lower bound on the vertical rate in this setting. Both results specify the mixture hypotheses. Constructing that mixture for the limiting magnifications of the curve remains open in the formalization. The lower exponent one for the original bilateral height measure is unconditional.

## Algebraic bases with nonunit constant coefficient

Suppose the primitive equation of $b$ has $p=|P_b(0)|\ge 2$. The [projected_covariance](ComplexWeierstrass/PastDerivative.lean) theorem applies directly to the derivative of the change in bilateral height under a perturbation with fixed future. After revealing $n$ past coordinates, the remaining derivative has diameter at most $4\pi q^{n+1}/(1-q)$ in each unit direction and variance at least $(2\pi)^2 q^{2(n+1+\deg P_b)}/2$ in each such direction, where $q=(b\lambda)^{-1}$. These bounds include $p=2$. They hold on every coset and are uniform in the phase and the observation time.

The [proof guide](ProofGuide.md) describes the Haar averaging and the nontrivial squared character. [derivative_moment](ComplexWeierstrass/PastMoment.lean) proves the Fourier moment in Section 8 for this derivative law $\nu$. For every $\rho>0$ there is an integer $p\ge 2$ and a constant $C$ such that

$$
\int_{u+[-R,R]^2}|\widehat\nu(\xi)|^p\,d\xi\le C R^\rho
\quad (u\in\mathbb R^2,\ R\ge1).
$$

The formal proof uses second moments and an inverse square kernel. The general [moment theorem](ComplexWeierstrass/NoiseMoment.lean) works on compact groups with the stated scale and translation properties.
[Shear.past_gain](ComplexWeierstrass/MomentGain.lean) proves strict entropy gain for the resulting slopes. For a law $\sigma(dx)\kappa_x(dy)$ on the time line times the plane, assume positive lower dimension of $\sigma$ and lower dimension at least $0\le t<2$ of almost every $\kappa_x$. For Haar-almost every perturbation the entropy of every finite measurable partition into pieces of projected diameter at most $2^{-n}$ eventually exceeds $nt\log 2$ by a fixed positive multiple of $n$. The projected value is $y+xZ$, where $Z$ is the actual derivative vector in Section 8. This proof includes the restriction, Fourier, collision and entropy steps in Section 7(i).

The formal proof for this class of bases now bypasses limiting magnification laws. The following finite-scale argument completes it. The branch with constant coefficient of absolute value one requires other perturbations.

## Finite-scale proof for the past perturbation

[Past.mass_gain](ComplexWeierstrass/MassGain.lean) gives a strict power saving for the actual perturbed series under two single-scale bounds. The first is a collision bound for rounded times. The second is a uniform box bound for the corresponding conditional heights. Only one time scale and one height scale are tested. [Past.delayed_error](ComplexWeierstrass/DelayedHeight.lean) gives the uniform approximation error, and [Past.coarse_fine](ComplexWeierstrass/LocalPairs.lean) converts large fine-scale masses to a lower bound for close pairs. [ProofGuide.md](ProofGuide.md) lists the precise normalization and the construction of the rounded law.

[finite_obstruction](ComplexWeierstrass/FiniteObstruction.lean) removes the hypotheses about auxiliary laws. It uses a set of ordinary times of length at least $1/2$, two coarse height estimates, three rectangular estimates and a fine return estimate for a large fraction of perturbations. The [proof guide](ProofGuide.md) describes the selection and rounding argument. [RectangleDecay.lean](ComplexWeierstrass/RectangleDecay.lean) and [DimensionTests.lean](ComplexWeierstrass/DimensionTests.lean) realize these estimates. [PhaseSelection.lean](ComplexWeierstrass/PhaseSelection.lean) chooses a phase and a common set of times. [nonunit_exponent](ComplexWeierstrass/NonunitDimension.lean) proves equality with the sharp upper bound for every ergodic phase law in this branch. [Reciprocal.lean](ComplexWeierstrass/Reciprocal.lean) transfers it to both conclusions for the original series and proves the rational-base corollaries.

## Compact sections

[compact_section](ComplexWeierstrass/Slicing.lean) is a general slicing theorem for a complex-valued $\alpha$-Hölder function. Given a lower local dimension of at least $3-2\alpha$ for its graph measure, it constructs a compact set of times of Hausdorff and box dimension $1-\alpha$. Its image and space graph both have Hausdorff and box dimension $2-2\alpha$. The construction uses the same level for every exponent and all three sets.

[theoremB_of_theoremA](ComplexWeierstrass/Slicing.lean) applies this theorem to the series starting at index one. There is no separate slicing assumption or external projection theorem. The remaining input is the restricted graph estimate above. See the [proof guide](ProofGuide.md) for the conditional measure and covering arguments.

## Reproduce the checks

Use Git and elan. Run these commands from this directory.

```sh
lake exe cache get
bash verify.sh
```

`lake exe cache get` downloads precompiled Mathlib dependencies and can be omitted if the cache is present. The toolchain is Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib and the real Weierstrass project. The entry point [ComplexWeierstrass.lean](ComplexWeierstrass.lean) imports the project modules.

The script scans proof sources for proof bypasses, runs Lake, and invokes Lean on the audit. The audit checks transitive axiom dependencies of declarations in the two project namespaces against `propext`, `Classical.choice` and `Quot.sound`. It prints selected dependencies, both targets, the graph and ergodic inputs, and the critical statement. It does not certify the existence of proofs of the targets.

## Source lineage

- [Real Weierstrass project](https://github.com/ppadfoot/weierstrass-real-bases/tree/f120e6bcefc48b9d6e3d2943949d7de7db6190bb/formalization) supplies the scalar theorem, phase and Fourier tools. The cover and mass arguments adapt its scalar proofs to the present dimensions.
- [Takagi project](https://github.com/ppadfoot/takagi-real-bases/tree/7d186eaa0ff42b4930bbdc134d60055761eb229e/formalization) supplies the twelve ported modules under [Takagi](Takagi). The port moves them from Lean 4.19.0 to 4.33.1. No theorem about a complex curve is assumed through that port.
