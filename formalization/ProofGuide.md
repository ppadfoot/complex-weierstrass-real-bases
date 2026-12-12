# Proof guide and changes of argument

These notes describe replacements for parts of the manuscript and give the exact scope of the Lean results. The notation $W_a$ suppresses $b$ and the phases. Write $e(t)=\exp(2\pi i t)$.

## A direct proof in the differentiable range

The formal proof avoids importing an escape theorem for analytic profiles into this part of the argument. Its critical ingredient concerns a **single level** of the unperturbed curve when $a=1$. The argument below proves that all such levels are null. A separate proof below gives the sharp critical image dimension even with a locally Lipschitz perturbation.

### Isolating a frequency

Fix a bounded measurable set $E$ on which $W_1$ is constant. Put $h_n=(2b^n)^{-1}$ and define

$$
D_n(x)=b^n e(-b^n x)\big[W_1(x+2h_n)-2W_1(x+h_n)+W_1(x)\big].
$$

[diff_expansion](ComplexWeierstrass/Difference.lean) gives

$$
D_n(x)=\sum_{j\ge0} c_{n,j}\, e((b^j-b^n)x),
\qquad c_{n,j}=b^{n-j}e(\theta_j)(e(b^j h_n)-1)^2 .
$$

In particular $|c_{n,n}|=4$. For $j<n$, the Lipschitz bound for $e$ gives $|c_{n,j}|\le(4\pi)^2 b^{j-n}$. For $j\ge n$, the triangle inequality gives $|c_{n,j}|\le 4 b^{n-j}$. Thus $\sum_j |c_{n,j}|\le K_b$ independently of $n$ and the phases. The same constant bounds $|D_n|$.

As $n\to\infty$ the minimum of $|b^j-b^n|$ over $j\ne n$ tends to infinity. The Riemann–Lebesgue lemma for $\mathbf1_E$ therefore bounds the total integral of the other terms by $o(1)$. The diagonal term has modulus $4|E|$ after integration. The Lean proof [isolate_lower](ComplexWeierstrass/Isolation.lean) uses the weaker consequence $|\int_E D_n|\ge |E|$ for all large $n$ if $|E|>0$.

On the other hand, $D_n$ vanishes on $E\cap(E-h_n)\cap(E-2h_n)$. Translation continuity in measure and the uniform bound give $\int_E D_n\to0$. This contradiction proves [critical_level_null](ComplexWeierstrass/Isolation.lean).

### Descending through the exponents

For $a>1$, termwise differentiation gives

$$
W_a'(x)=2\pi i W_{a-1}(x).
$$

For $0<a<1$, the projection bound below implies that the image measure of $W_a$ has no atoms. At $a=1$ the preceding argument gives the same conclusion. Now descend by integer steps until the exponent is in $(0,1]$, then work back up. At each step the derivative is nonzero almost everywhere.

[derivative_smallBalls](ComplexWeierstrass/Derivative.lean) partitions the regular times into countably many sets with a common inverse Lipschitz bound on each set. On each restriction an image ball of radius $r$ receives mass at most a constant times $r$. Differentiation of measures compares these restricted pushforwards with the total pushforward at typical centres of each restriction. This proves the lower mass exponent one even when distinct arcs intersect. Combining the upper bounds gives [smooth_dimensions](ComplexWeierstrass/Isolation.lean).

## The critical image

For $\alpha=1$ we use one coordinate of the curve. Write $\tau=2\pi$ and

$$
A_n(x)=-\tau^2\sum_{j<n}\cos(\tau(b^jx+\theta_j)).
$$

[Visits.lean](ComplexWeierstrass/Visits.lean) proves that for each $D$ and each $\delta>0$ there is an integer $M>0$ such that, for almost every $x$ on a unit interval, at most $\delta nM$ of the first $nM$ slopes satisfy $|A_i(x)|\le D$ once $n$ is large. Within a block of length $L$, choose one hit as the reference if there is any. Other hits differ from it by at most $2D$. A continuous majorant takes the maximum over the $L$ possible references and tapers to zero at distance $2D+1$. The scalar Haar occupation theorem bounds its average uniformly in the initial phases. The window comparison for the ratio $b^L$ transfers this bound to physical phases. Discarding an initial fraction of the blocks costs at most their total length. This argument allows the incoming slope to depend on the entire previous path.

[Slope.lean](ComplexWeierstrass/Slope.lean) uses the mean value theorem for the sine terms and a geometric tail estimate. For $|y-x|\le b^{-i}$, the error in replacing $-\tau\operatorname{Im}(W(y)-W(x))$ by $(y-x)A_i(x)$ is at most $C_b b^{-i}$. On one compact interval the perturbation adds at most a constant times $b^{-i}$. Thus when $|A_i(x)|>D$ for a sufficiently large fixed $D$, preimages of a common ball of radius at most $b^{-i}$ in that interval within distance $b^{-i}$ of $x$ lie within distance $b^{-i-1}/2$ of it.

[Critical.lean](ComplexWeierstrass/Critical.lean) restricts to sets with a common starting index for the occupation bound. A tree of intervals at radii $b^{-i}$ requires at most $\lceil b\rceil$ children at each bad step and one at each good step. The preimage length at depth $J=nM$ is at most $\lceil b\rceil^{\lfloor\delta J\rfloor}b^{-J}$. Every exponent below one follows by taking $\delta$ small and interpolating between consecutive sampled radii. Differentiation compares the restricted measures with the total measure. Countably many unit intervals suffice for every bounded time set.

## From the space graph to the planar image

[Range.lean](ComplexWeierstrass/Range.lean) uses a continuous thickening of time. Let $f$ be the curve with its perturbation, $\mu$ the restriction of length to $E$, and $\nu=f_*\mu$. Let $J$ be a larger bounded interval containing all points within distance one of $E$. Use $\sigma=f_*(\ell|_J)$ with unnormalized length $\ell$.

Suppose the graph has lower local exponent at least $s>1$. Restrict the times to a set $G$ on which all sufficiently small graph balls about the sampled centres have mass bounded by $r^u$, with $1<u<s$. A countable union of such restrictions has full measure. Write $\tau=f_*(\mu|_G)$.

For $f(x)\in B(y,r)$, integrate over $z$ with $|z-x|<r$. All these $z$ satisfy $f(z)\in B(y,Cr^a)$. For a fixed $z$ with a witness, the contributing points over $G$ are all in a graph ball of radius $2r$ about one of them. Fubini gives

$$
2r\,\tau(B(y,r))\le(2r)^u\,\sigma(B(y,Cr^a)).
$$

[local_compare](ComplexWeierstrass/Comparison.lean) is a consequence of differentiation of finite measures. It bounds $\nu(B(y,r))$ by a centre-dependent constant times $\tau(B(y,2r))$ for $\tau$-almost every $y$ at small radii. It also bounds $\sigma$ by $\nu$ in the same sense at $\nu$-typical centres. Since $\tau\ll\nu$, both comparisons apply on the restriction.

If $d$ is an available lower image exponent, the argument improves it to $s-1+ad$, with strict slack at every intermediate exponent. The iteration from $d=0$ converges to $(s-1)/(1-a)$. In particular the scalar theorem for the real graph supplies $s=2-a$ and hence image exponent one. The sharp space graph input would give the full image exponent.

## What the other verified lemmas require

| Code | Proven implication | Needed to apply it to the curve |
| --- | --- | --- |
| [Branches](ComplexWeierstrass/Branches.lean), [Dimension](ComplexWeierstrass/Dimension.lean), [Joint](ComplexWeierstrass/Joint.lean) | A labelled product similarity process has a conditional information identity. With a visible cell, the horizontal and conditional vertical rates add to the joint rate. | Construct the actual stationary magnifications, sampling law, branch dynamics and ergodic components. Identify their rates with the return exponents. |
| [Slab](ComplexWeierstrass/Slab.lean) | An estimate for every oriented frequency slab follows from uniform strip bounds for positive measures. | Produce one large restriction valid for every direction. A full-measure set for each fixed direction does not supply that input. |
| [Gain](ComplexWeierstrass/Gain.lean) | Exponential decay of mean collisions on a retained mass implies strict entropy gain when the exponent times the retained mass exceeds the proposed rate. | Derive the collision estimates for the actual conditional laws, including the covariance, oscillatory and conjugate cases. |
| [Escape](ComplexWeierstrass/Escape.lean) | Uniform small-ball escape for complex phase blocks under a flow-invariant law, by real projection and Haar averaging. | This independent estimate is optional for the critical image proof above. |
| [Statements](ComplexWeierstrass/Statements.lean) | The image of the term-shifted series and its graph are specified. The rough graph input implies the graph law needed for slicing. | Construct one compact slice with simultaneous Hausdorff and box estimates. |

The axiom audit verifies proofs of the displayed implications under their hypotheses. It cannot remove a hypothesis. The final criteria are unconditional terms of types `ComplexWeierstrass.TheoremA` and `ComplexWeierstrass.TheoremB`.
