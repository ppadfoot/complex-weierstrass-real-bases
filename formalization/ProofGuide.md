# Proof guide and changes of argument

The [main proof terms](ComplexWeierstrass/Main.lean) prove [Theorems A and B](ComplexWeierstrass/Statements.lean) in full. These notes describe replacements for parts of the manuscript. The [last step](#mass-ratios-at-equality) explains how two different scales resolve the equality case. The notation $W_a$ suppresses $b$ and the phases. Write $e(t)=\exp(2\pi i t)$.

## A direct proof in the differentiable range

The formal proof avoids importing an escape theorem for analytic profiles into this part of the argument. Its critical ingredient concerns a **single level** of the unperturbed curve when $a=1$. The argument below proves that all such levels are null. A separate proof below gives the sharp critical image dimension even with a locally Lipschitz perturbation.

### Isolating a frequency

Fix a bounded measurable set $E$ on which $W_1$ is constant. Put $h_n=(2b^n)^{-1}$ and define

$$
D_n(x)=b^n e(-b^n x)\big[W_1(x+2h_n)-2W_1(x+h_n)+W_1(x)\big].
$$

[diff_expansion](ComplexWeierstrass/Difference.lean) gives

$$
D_n(x)=\sum_{j\ge0} c_{n,j} e((b^j-b^n)x),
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
A_n(x)=-\tau^2\sum_{j=0}^{n-1}\cos(\tau(b^jx+\theta_j)).
$$

[Visits.lean](ComplexWeierstrass/Visits.lean) proves that for each $D$ and each $\delta>0$ there is an integer $M>0$ such that, for almost every $x$ on a unit interval, at most $\delta nM$ of the first $nM$ slopes satisfy $|A_i(x)|\le D$ once $n$ is large. Within a block of length $L$, choose one hit as the reference if there is any. Other hits differ from it by at most $2D$. A continuous majorant takes the maximum over the $L$ possible references and tapers to zero at distance $2D+1$. The scalar Haar occupation theorem bounds its average uniformly in the initial phases. The window comparison for the ratio $b^L$ transfers this bound to physical phases. Discarding an initial fraction of the blocks costs at most their total length. This argument allows the incoming slope to depend on the entire previous path.

[Slope.lean](ComplexWeierstrass/Slope.lean) uses the mean value theorem for the sine terms and a geometric tail estimate. For $|y-x|\le b^{-i}$, the error in replacing $-\tau\mathrm{Im}(W(y)-W(x))$ by $(y-x)A_i(x)$ is at most $C_b b^{-i}$. On one compact interval the perturbation adds at most a constant times $b^{-i}$. Thus when $|A_i(x)|>D$ for a sufficiently large fixed $D$, preimages of a common ball of radius at most $b^{-i}$ in that interval within distance $b^{-i}$ of $x$ lie within distance $b^{-i-1}/2$ of it.

[Critical.lean](ComplexWeierstrass/Critical.lean) restricts to sets with a common starting index for the occupation bound. A tree of intervals at radii $b^{-i}$ requires at most $\lceil b\rceil$ children at each bad step and one at each good step. The preimage length at depth $J=nM$ is at most $\lceil b\rceil^{\lfloor\delta J\rfloor}b^{-J}$. Every exponent below one follows by taking $\delta$ small and interpolating between consecutive sampled radii. Differentiation compares the restricted measures with the total measure. Countably many unit intervals suffice for every bounded time set.

## From the space graph to the planar image

[Range.lean](ComplexWeierstrass/Range.lean) uses a continuous thickening of time. Let $f$ be the curve with its perturbation, $\mu$ the restriction of length to $E$, and $\nu=f_{\ast}\mu$. Let $J$ be a larger bounded interval containing all points within distance one of $E$. Use $\sigma=f_{\ast}(\ell\vert_J)$ with unnormalized length $\ell$.

Suppose the graph has lower local exponent at least $s>1$. Restrict the times to a set $G$ on which all sufficiently small graph balls about the sampled centres have mass bounded by $r^u$, with $1<u<s$. A countable union of such restrictions has full measure. Write $\tau=f_{\ast}(\mu\vert_G)$.

For $f(x)\in B(y,r)$, integrate over $z$ with $|z-x|<r$. All these $z$ satisfy $f(z)\in B(y,Cr^a)$. For a fixed $z$ with a witness, the contributing points over $G$ are all in a graph ball of radius $2r$ about one of them. Fubini gives

$$
2r \tau(B(y,r))\le(2r)^u \sigma(B(y,Cr^a)).
$$

[local_compare](ComplexWeierstrass/Comparison.lean) is a consequence of differentiation of finite measures. It bounds $\nu(B(y,r))$ by a centre-dependent constant times $\tau(B(y,2r))$ for $\tau$-almost every $y$ at small radii. It also bounds $\sigma$ by $\nu$ in the same sense at $\nu$-typical centres. Since $\tau\ll\nu$, both comparisons apply on the restriction.

If $d$ is an available lower image exponent, the argument improves it to $s-1+ad$, with strict slack at every intermediate exponent. The iteration from $d=0$ converges to $(s-1)/(1-a)$. In particular the scalar theorem for the real graph supplies $s=2-a$ and hence image exponent one. The sharp space graph input gives the full image exponent, proved here for every transcendental base.

## Simultaneous returns and the physical graph

At state $V$ let $L_V(r)$ be the length of times in $[-1,1]$ for which both the scalar bilateral increment and its quarter-shift have modulus at most $r$. Write $\lambda=b^{-\alpha}$. For a target exponent $u$ below the desired range dimension, [Physical.lean](ComplexWeierstrass/Physical.lean) uses a block length $q$ and continuous function $f$ with

$$
4L_V(C\lambda^q)\le e^{-f(V)},\qquad
\int f(\omega+z) dH_b(z)\ge qu\log(1/\lambda)
$$

for every translate $\omega$ of the phase group with Haar probability $H_b$. [Simultaneous.lean](ComplexWeierstrass/Simultaneous.lean) constructs such a test from a uniform probability bound at a slightly larger exponent. A continuous majorant of the return indicator tapers to zero at twice the aperture. The negative logarithm is truncated from above to control its mean.

[TwoCoordinates.lean](ComplexWeierstrass/TwoCoordinates.lean) compares the return times with physical times via the scalar increment estimate in each coordinate. [BranchCount.lean](ComplexWeierstrass/BranchCount.lean) integrates intervals of half the next radius around retained points. Their union has a length bound valid for every reference point in that parent. Taking the logarithm of this common length gives one bound for all paths through the parent. Integration in the opposite order controls the contribution of the children. This gives a product bound even though the retained points can see different scores at the same depth.

The window comparison from the scalar development applies to the continuous test. The accumulated lower bound across the window of block indices between $K/(q\log b)$ and $K/(q\log(1/\lambda))$ gives exponent $1+(1-\alpha)u$ on the graph. The transfer only requires a fixed phase sequence before taking the almost-everywhere conclusion.

## Transcendental bases

Fix a nonzero time offset $w$ and select $m+1$ harmonics of magnitude at least $A=c_m |w|^\alpha$. Such a block exists by the scalar harmonic scale lemma. The full phase group permits independent rotations of these terms. Fix a reference index. If the other $m$ angles relative to that reference are all outside the regular arcs with margin $\delta$, the probability is at most $(4\delta)^m$.

For a regular pair, write its sum as $e(x)(a+b'e(y))$, with the rest of the increment equal to $D$. A return of radius $r$ constrains $|a+b'e(y)|^2$ to within $2r(|D|+r)$ of $|D|^2$. The scalar regular-arc bound therefore costs at most $r(|D|+r)/(4A^2\delta)$ in $y$. The chord estimate for the common rotation costs at most $16r/(|D|+r)$ in $x$. Multiplication cancels the dependence on the remainder, including when it is small. A union bound gives

$$
\Pr\lbrace |F_V(w)|\le r\rbrace\le (4\delta)^m+\frac{4mr^2}{A^2\delta}.
$$

For $k<\min(2,1/\alpha)$ with $k>0$, take $m(2-k)\ge k$ and $\delta=(r/|w|^\alpha)^{2-k}$ in the nontrivial range $r\le |w|^\alpha$. This bounds the probability by a constant times $r^k |w|^{-\alpha k}$. The singularity at zero is integrable. Fubini and Markov give the probability bound for $L_V$ at every smaller exponent, uniformly over translates. Both main theorems follow for each transcendental base, with arbitrary prescribed phases in Theorem A.

## Compact sections

The statement [compact_section](ComplexWeierstrass/Slicing.lean) applies to any complex-valued $f$ with a uniform Hölder bound for displacements at most one. Set $d=2-2\alpha$ and suppose the graph law $\mu$ on the unit time interval has lower local exponent at least $1+d$. Use the maps

$$
L_p(x,y)=\mathrm{Re}y+p_1 x+p_2\mathrm{Im}y,\qquad p\in[1,2]^2.
$$

[Directions.lean](ComplexWeierstrass/Directions.lean) bounds the probability that two points at distance at least $R$ have projected values within $\delta$ by $24\delta/R$. Indeed, if the time or imaginary coordinate separates them by $R/12$, integrate in the corresponding parameter. Otherwise the real coordinate forces separation unless the bound is already trivial.

[ThinSlabs.lean](ComplexWeierstrass/ThinSlabs.lean) fixes a centre $z$ with $\mu(B(z,R))\le R^{1+u}$ at small radii. For $0<t<u<d$ the mean mass in the ball and within $\delta$ of its projected centre is at most $C_u\delta R^u$. The proof halves the radius until it reaches $\delta$. Each outer annulus costs at most $48\delta R^u$, and the terminal ball costs at most $\delta R^u$. Fatou and Borel–Cantelli bound the lower limit of the slab mass divided by $2\delta$ at radii $4\cdot 2^{-k}$ by $2^{-kt}$ for all sufficiently large $k$. Fubini and a countable choice of exponents give a common set of directions.

[SliceLaw.lean](ComplexWeierstrass/SliceLaw.lean) differentiates the conditional law on a countable base relative to the projected law $\eta$. At almost every projected level $a$ the ratio of Lebesgue length to projected mass on shrinking intervals tends to a finite number $D(a)$. For a conditional sample $z$ the conditional mass of $B(z,2^{-k})$ is at most $D(a)$ times the above lower limit. This follows by inserting a ball from the base between the two balls and differentiating its conditional probability. In particular $D(a)>0$, since the sample belongs to the support of the conditional law. The same level thus has both an upper bound $\eta([a-r,a+r])\le C_a r$ and a conditional law of lower local exponent at least $d$.

[SliceCover.lean](ComplexWeierstrass/SliceCover.lean) takes a maximal separated set of times on that level. Its disjoint half-radius intervals have length at least $r/2$ each inside the unit interval. Their union projects to an interval of radius $O(r^\alpha)$, so there are at most $O(r^{\alpha-1})$ such times. [SliceGeometry.lean](ComplexWeierstrass/SliceGeometry.lean) cuts each time neighbourhood into at most $O(r^{\alpha-1})$ pieces by the imaginary coordinate. The equation of the plane bounds the diameter of each piece by $7r$. These pieces give the upper graph bound and transfer the lower mass exponent to the time coordinate, at a loss of $1-\alpha$. Time is also a Lipschitz function of the two heights on this plane. This proves the matching image bound.

## From ergodic height laws to prescribed phases

The criterion in [ErgodicStationary.lean](ComplexWeierstrass/ErgodicStationary.lean) requires only almost-sure **lower** estimates for planar height under each ergodic stationary law. There is no uniformity requirement over those laws. The transfer proceeds in four steps.

1. [Empirical.lean](ComplexWeierstrass/Empirical.lean) obtains almost-sure invariance of all weak cluster points of the physical windows. The shift test telescopes. The translation test follows from the real project's window comparison applied to the difference between a continuous test and its translate. Its Haar integral vanishes on every coset.
2. [Components.lean](ComplexWeierstrass/Components.lean) proves that the ergodic components for the shift are still invariant under all translations in the physical group. First the orbit averages of the translated differences vanish almost surely under the original law. A countable dense family of pairs of tests and translations transfers that fact to the components. Each component is shift invariant, so dominated convergence forces its integral of each difference to vanish. Continuity extends the identity to every pair. Measurability of the lower exponent test follows from the countable exhaustion by good time sets for rational exponents.
3. [StationaryReturns.lean](ComplexWeierstrass/StationaryReturns.lean) samples a time $x$ on $[0,1]$ and translates the phase by $h(x)$. The return length is bounded by the mass of a slightly larger ball under the height law on $[-1,2]$. Local measure comparison allows centres sampled from the original unit interval law. By invariance the resulting continuous cutoff test passes eventually under each stationary law. [Select.lean](ComplexWeierstrass/Select.lean) and [Selected.lean](ComplexWeierstrass/Selected.lean) extract finitely many block lengths. Every sufficiently late physical window passes at least one test on a fraction greater than $p$ of its times.
4. [Progression.lean](ComplexWeierstrass/Progression.lean) and [Paths.lean](ComplexWeierstrass/Paths.lean) select a residue class. For block length $m$, good steps contribute $mtB$ and bad ones cost at most $8m$, where $B=-\log\lambda$. In a window of width $N$ the guaranteed score is at least $(p(tB+8)-8)N-(2p+1)m(tB+8)$. The normalized width tends to $B^{-1}-(\log b)^{-1}$. As $p$ approaches one this gives any exponent below $t(1-\alpha)$ for the extra cost beyond the time coordinate. [ChosenCount.lean](ComplexWeierstrass/ChosenCount.lean) uses one common initial radius for the finite choices. [StationaryTransfer.lean](ComplexWeierstrass/StationaryTransfer.lean) sums the bounds and applies differentiation on the good sets.

The exponent $t$ in step 4 can approach the input height exponent. This proves the passage to the graph for every prescribed phase. The arithmetic arguments below establish the required bounds.

## One restriction for every direction

Let $F_V$ be the two-sided increment in the plane and $\lambda\in(b^{-1},1)$. Write $X$ for the phase torus. [ScalarScores.lean](ComplexWeierstrass/ScalarScores.lean) obtains the scalar anchored estimate from the real project, including the two algebraic branches. This supplies a continuous test for the length of scalar returns with any prescribed aperture and any exponent below one.

[UniformWindows.lean](ComplexWeierstrass/UniformWindows.lean) considers $w\mapsto f(\cdot+w)$ as a continuous map from $X$ into $C(X,\mathbb R)$ with the uniform norm. Approximate its image by finitely many translates and subtract the approximation error from each test. Each resulting minorant inherits the Haar lower bound with just this error as loss. There are finitely many exceptional sets of physical times to discard. Thus a single lower bound applies at those times for every fixed translation of the test at all steps of the window. A common rotation of the harmonics is such a translation. The proof does not allow the translation to change between successive steps.

For a target $t<1$ choose $t<u<1$ in the scalar test. Write $a=-\log\lambda$ and $q$ for its block length. Choose $d>a$ large and the approximation error $\delta>0$ small so that

$$
\left(\frac1{qa}-\frac1{qd}\right)(qua-\delta)>t.
$$

[StripStep.lean](ComplexWeierstrass/StripStep.lean) uses exact recentering of the bilateral series. Count returns for indices from $\lceil K/(qd)\rceil$ to $\lfloor K/(qa)\rfloor-1$. Integrate the local bounds over starting intervals to cancel the initial radius, obtaining a total strip mass at most $6e^{-Kt}$ at half-width $e^{-K}$. [CommonStrips.lean](ComplexWeierstrass/CommonStrips.lean) imposes the continuous window inequalities for all sufficiently large $K$, using the starting index as an exhaustion parameter. Their intersection is closed, even with the universal quantifier over translations. Interpolation gives all half-widths up to one. The two coordinates of $F_V$ differ by a quarter turn in the input phases, so [StripMeasures.lean](ComplexWeierstrass/StripMeasures.lean) realizes each unit projection by a single phase rotation.

## From restrictions to conditional mixtures

A configuration $x$ specifies a phase $V$, centre $p$ and dilation $r\ge1$. Write $Z_x(u)=p+rF_V(u)$, $\ell$ for uniform length on $[0,1]$, $\eta_x=(Z_x)_{\ast}\ell$, and $\kappa_x$ for the component law. Suppose $\kappa_x\ll\eta_x$ almost surely under the chosen mixing law. This follows from the domination in §5 of the manuscript. [LiftDensity.lean](ComplexWeierstrass/LiftDensity.lean) uses a jointly measurable version of the Radon–Nikodym derivative. With increasing good sets $D_j$ of configurations and times, form

$$
\kappa_{x,j}=(Z_x)_{\ast}\left(\mathbf{1}_{D_j}(x,u)
\min\left(j,\frac{d\kappa_x}{d\eta_x}(Z_x(u))\right)d\ell(u)\right).
$$

These kernels increase to the component law when the good times exhaust almost all of the interval. This construction needs no common density bound and avoids taking the meet of two varying measures.

[BallRestriction.lean](ComplexWeierstrass/BallRestriction.lean) selects times with the chosen local mass bound at every dyadic level beyond $j$. Recentring and rounding the radius give a bound for arbitrary balls. [Rescale.lean](ComplexWeierstrass/Rescale.lean) intersects the ball and strip restrictions before applying the similarity. An expanding similarity only decreases preimage radii. [Mixture.lean](ComplexWeierstrass/Mixture.lean) integrates each subkernel against the mixing law. The constants are independent of the mixture parameter. [VerticalRate.lean](ComplexWeierstrass/VerticalRate.lean) compares these submeasures to their limit at typical centres. A common input lower exponent $d$ then yields $v\ge d$ wherever the local rate $v$ exists almost surely. With the strip estimate alone the bilateral input has lower exponent one at every phase.

These results assume a mixing representation when applied to a limiting conditional measure. The formal proof avoids this representation by using finite samples on actual time intervals.

## The past group and all its conditional variances

Let $p=|P_b(0)|\ge 2$ and let $G$ be the subgroup of the phase group with zero future, including coordinate zero. Index past coordinates by $i\ge 0$, so $\chi_i(w)=w_{-1-i}$ in additive notation. [PastGroup.lean](ComplexWeierstrass/PastGroup.lean) constructs an element with $\chi_0(w)=1/p$ and the polynomial recurrence. Delaying this element by $j$ leaves the first $j$ coordinates zero. It separates $\chi_j$ from both signs of every earlier character.

There is some $k\le \deg P_b$ with $2\chi_k\ne 0$. To see this even when $p=2$, let $j$ be the least index with $P_b$ having an odd coefficient. Such a coefficient exists by primitivity. If all the first $j+1$ coordinates of the constructed element had order dividing two, the recurrence at $-1-j$ would reduce to $\chi_0(w)=0$. This proof does not require the annihilator of the past subgroup to be computed.

[PastHarmonics.lean](ComplexWeierstrass/PastHarmonics.lean) integrates the characters using translation invariance. The shifted cosines are orthogonal for distinct indices, have zero mean, and at the selected index have squared norm $1/2$. [PastVariance.lean](ComplexWeierstrass/PastVariance.lean) tests the series $Z=\sum_{i\ge0}q^{i+1}\cos(2\pi(\tau_i+\chi_i))$ against that single cosine. Subtracting the orthogonal projection proves $\int (Z-y)^2\ge q^{2(1+\deg P_b)}/2$ for every real $y$.

[PastCosets.lean](ComplexWeierstrass/PastCosets.lean) identifies the fibre after $n$ coordinates with a translate of the delayed group. The Haar average is constant on each fibre and satisfies the integral identity against continuous tests depending on the revealed coordinates. The tail on each fibre is $q^n$ times the same series with new phases. [PastDerivative.lean](ComplexWeierstrass/PastDerivative.lean) cancels the future in the bilateral series, differentiates the remaining terms, and rotates an arbitrary unit projection to the scalar cosine. The derivative equals $2\pi$ times the difference between the series and its value at the identity. The result gives the bounds on the **actual derivative** needed in Section 8, including for base two.

## A second moment argument for Section 8

[Noise.moment](ComplexWeierstrass/NoiseMoment.lean) uses normalized Haar measure on a compact second countable abelian group. Let $Z$ be continuous into the plane. At stage $k$ use a fresh Haar input $x$ and replace a point $w$ by $w+L_k(x)$ with $L_k$ continuous. Suppose that for every $w$ the projections of this new value of $Z$ have diameter at most $q^k D$ and variance at least $q^{2k} c$ in all unit directions. No consistency across the maps $L_k$ is needed. Integrating over the original Haar point always recovers the original law.

[LocalFourier.lean](ComplexWeierstrass/LocalFourier.lean) takes the difference of two independent copies. For the rescaled value $Z/q^k$ the squared Fourier modulus is bounded by $\exp(-2c|v|^2/\pi^2)$ when $D|v|\le\pi$, in radian frequencies. [IndependentSum.lean](ComplexWeierstrass/IndependentSum.lean) applies this to independent summands at arbitrary points $w_i$. For the sum $P$ of $n$ rescaled values divided by $\sqrt n$, the same bound holds out to radius $\pi\sqrt n/D$. [GaussianProbe.lean](ComplexWeierstrass/GaussianProbe.lean) integrates against a Gaussian. If $2D\le \pi\sqrt n r^2$, the mean of $\exp(-|P-u|^2/(2r^2))$ is at most $C_c r^2$ for every $u$.

Write $H_r(x)=r^2/\max(r^2,|x|^2)$. The inequality

$$
H_r(x)\le \tfrac14 H_{2r}(x)+e^2\exp(-|x|^2/(2r^2))
$$

gives $\mathbb E H_r(P-u)\le A=(1+C_c e^2 m)r^2$ when $2^m r\ge1$. This is [sum_soft](ComplexWeierstrass/SoftBall.lean). [NoiseVariance.lean](ComplexWeierstrass/NoiseVariance.lean) also gives $\mathbb E |P-\mathbb E P|^2\le B=2D^2$.

Let $Q$ be an independent second half with the same bounds, possibly with different summand laws. Put $a=\mathbb E P$, $b=\mathbb E Q$, $W(x)=\max(1,|x|^2)$ and $S=P+Q-u$. [TwoHalves.lean](ComplexWeierstrass/TwoHalves.lean) bounds $W(a+b-u) H_r(S)$ by

$$
3r^2+3H_r(S)(1+|P-a|^2+|Q-b|^2).
$$

Condition on $P$ for the term involving $|P-a|^2$ and on $Q$ for the other. The expectation is at most $(6+6B)A$. In the opposite direction the inequality $W(S)\le W(a+b-u)(3+3|P-a|^2+3|Q-b|^2)$ and the tangent bound for the reciprocal give

$$
1\le (3+6B) W(a+b-u) \mathbb E H_1(S).
$$

[RelativeConcentration.lean](ComplexWeierstrass/RelativeConcentration.lean) combines the bounds at the same target. [NoiseIteration.lean](ComplexWeierstrass/NoiseIteration.lean) averages over all $2n$ original points and iterates the resulting contraction from radius $q^k$ to $q^k r$. For $r=q^L$ one may take $m$ linear in $L$. [NoiseParameters.lean](ComplexWeierstrass/NoiseParameters.lean) absorbs the linear loss in $r^{-\rho}$, then chooses one fixed $n$ large enough. The planar Fourier square estimate applied to the unnormalized sum gives the bound on every translated square with $p=4n$. [Past.derivative_moment](ComplexWeierstrass/PastMoment.lean) supplies the maps $L_k$ and both geometric bounds for the actual derivative.

## Strict gain from the past derivative

[Shear.past_gain](ComplexWeierstrass/MomentGain.lean) takes the probability $\eta=\sigma(dx)\kappa_x(dy)$ as input. For some $d>0$ assume that $\sigma$ satisfies the lower ball exponent $d$, and assume that $\kappa_x$ has lower ball exponent $t<2$ for almost every $x$. This suffices for the assertion about the shear $y+xZ(w)$. The proof uses the following choices and estimates.

1. Choose $0<h<d$ and $t<\beta<2$. Let $\nu$ be the law of the slope $Z(w)$ under Haar measure. [GaussianMoment.lean](ComplexWeierstrass/GaussianMoment.lean) proves that the mean of $|\widehat\nu(Rv)|^p$ for a standard planar Gaussian $v$ is $O(R^{-\beta})$ for some fixed $p$. This follows from the same convolution box estimate as the translated-square result.
2. [UniformDensity.lean](ComplexWeierstrass/UniformDensity.lean) and [Retained.lean](ComplexWeierstrass/Retained.lean) restrict time and each conditional to a common threshold. The resulting submeasure has a time bound $A r^h$ and uniform conditional box bounds $B r^\tau$ with $\tau<t$ arbitrarily close to $t$, or $\tau=t=0$. Its mass tends to one.
3. [ShearLaw.lean](ComplexWeierstrass/ShearLaw.lean) disintegrates the Gaussian collision integral of the projected submeasure into pairs. [PairProbe.lean](ComplexWeierstrass/PairProbe.lean) uses a Gaussian frequency to write the Fourier bound. The product of the two conditional Fourier moduli has Gaussian mean $O(R^{-\tau})$.
4. For $|x-x'|<R^{-\delta}$ the contribution is $O(R^{-\tau-\delta h})$. On the other pairs split the slope multiplier $M$ at $R^{-\gamma}$. Below this threshold the gain is $R^{-\gamma}$. Above the threshold use $1\le R^{p\gamma}M^p$ and the Gaussian moment at $R|x-x'|$. [GainRates.lean](ComplexWeierstrass/GainRates.lean) chooses parameters so that all three exponents $\tau+\delta h$, $\tau+\gamma$, $(1-\delta)\beta-p\gamma$ exceed $t$. [MeanCollision.lean](ComplexWeierstrass/MeanCollision.lean) proves the resulting mean bound $O(R^{-s})$ for some $s>t$.
5. The exponents are independent of the retained mass. Choose the restriction with mass $m>t/s$. [CellCollision.lean](ComplexWeierstrass/CellCollision.lean) bounds the sum of squared restricted cell masses by $e$ times the same collision integral for every partition of projected diameter at most $1/R$. [Gain.lean](ComplexWeierstrass/Gain.lean) gives an almost sure entropy gain for the original probability, with one full-measure set for all such partitions. This also covers the case of oblique or translated grid cells.

## Finding the common exponent

For a bilateral increment $F_V$ use the weights $w_{a,x}(y)=(1+a^2(y-x)^2)^{-1}$. Write $\mu_{a,x}=w_{a,x} dy$, $S_V(r)=\lbrace y:\Vert F_V(y)\Vert_\infty\le r\rbrace$ and $M_V(r)=\mu_{1,0}(S_V(r))$. The scaling identity gives

$$
\log M_{SV}(r)-\log M_V(\lambda r)
=\log b+\log\frac{\mu_{b,0}(S_V(\lambda r))}{\mu_{1,0}(S_V(\lambda r))}.
$$

The right side has absolute value at most $\log b$, since $b^{-2}w_{1,0}\le w_{b,0}\le w_{1,0}$. This integrable bound holds pointwise at every scale. The positive weight on the whole line also makes all the finite weighted time measures equivalent to length.

1. [TailWindow.lean](ComplexWeierstrass/TailWindow.lean) and [TailDensity.lean](ComplexWeierstrass/TailDensity.lean) bound the change of log weighted mass under a shift of the centre from $x$ to $z$ by $a|x-z|+a^2|x-z|^2$. For a fixed rational centre the ratio on a height ball converges almost everywhere by Besicovitch differentiation of equivalent finite measures.
2. [TailLimit.lean](ComplexWeierstrass/TailLimit.lean) approximates the sampled centre by rational centres. The distortion bound is uniform in the radius, so the log ratio converges at the sampled centre. Translation invariance and Fubini give convergence at zero for almost every phase.
3. [TailScale.lean](ComplexWeierstrass/TailScale.lean) telescopes the identity. [StationaryRate.lean](ComplexWeierstrass/StationaryRate.lean) applies the diagonal ergodic average and bounds the terminal log mass at radius one uniformly. Thus $-\log M_V(\lambda^n)/n$ tends to the integral of the limiting increment. Dividing by $-\log\lambda$ defines $t$.
4. [ReturnDimension.lean](ComplexWeierstrass/ReturnDimension.lean) moves the centre back to a typical time. A bounded change of log mass disappears after division by $n$. Differentiation passes the exponent from weighted length to every finite absolutely continuous time law for the same phase. [StationaryOrigin.lean](ComplexWeierstrass/StationaryOrigin.lean) sandwiches the translated unweighted window between two fixed intervals at a typical time. This gives the pointwise return exponent at zero.
5. [ReturnCriterion.lean](ComplexWeierstrass/ReturnCriterion.lean) applies the planar strip bound for the lower endpoint, the ambient dimension for the upper bound two, and the bound on the log increment for $t\le1/\alpha$. The final step below proves equality with the smaller upper bound when the constant coefficient has absolute value at least two.

## The moving phase in the graph law

Fix $0<q<1$. The length of times in the rectangle about $(x,F_V(x))$ of radii $b^{-n}$ and $(\lambda q)^n$ is

$$
b^{-n} L^0_{S^n(V+h(x))}(q^n).
$$

[Rectangles.lean](ComplexWeierstrass/Rectangles.lean) proves this identity using closed balls in the maximum norm. For a fixed phase $U$, the quantity $\log b-n^{-1}\log L^0_U(q^n)$ tends almost surely to $L=\log b-t\log q$. Substituting $S^n U$ requires a further argument because the phase depends on $n$.

[MovingVisits.lean](ComplexWeierstrass/MovingVisits.lean) proves a general interpolation theorem. Suppose $F_n$ tends almost surely to $L>0$ and $nF_n(S^n U)$ is nondecreasing for positive $n$. For any $0<u<L<v$, some set of positive measure satisfies $u<F_n<v$ beyond a common threshold. Birkhoff averages guarantee visits in both $(an,n)$ and $(n,b'n)$ for all sufficiently large $n$, for any fixed $0<a<1<b'$. Monotonicity then puts the moving observation between $au$ and $b'v$. A countable family of tolerances gives almost sure convergence. Here the monotone quantity is the negative log mass of nested rectangles.

[StationaryGraph.lean](ComplexWeierstrass/StationaryGraph.lean) takes $q=b^{-1}/\lambda$. In this case the two radii are equal. Differentiation against the locally finite graph law of length on the whole line gives the asserted exponent for every finite time law absolutely continuous with respect to length.

## A finite-scale comparison for the actual series

Suppose $|P_b(0)|\ge 2$. Put $q=(b\lambda)^{-1}$ and $V=S^n U$. For $z$ Haar distributed on the past group let $g_z=F_{S^n(U+z)}$ and $f=F_V$. The derivative of the height change at zero before the shift is $Z(z)$. [PastTaylor.lean](ComplexWeierstrass/PastTaylor.lean) bounds the derivative in norm by $D=4\pi q/(1-q)$ and its Lipschitz constant by $C=2\pi D$. [DelayedHeight.lean](ComplexWeierstrass/DelayedHeight.lean) proves

$$
\sup_{0\le x\le 1}\Vert g_z(x)-f(x)-q^n x Z(z)\Vert_\infty\le q^n C b^{-n}.
$$

Let $R\ge1$ and round time by a measurable map $a$ with $D|x-a(x)|\le 1/(8R)$ on the unit interval. Require $C b^{-n}\le 1/(8R)$. For a finite time measure $\mu$, factor the distribution of $(a(x),q^{-n}f(x))$ as $\sigma(du)\kappa_u(dy)$ with $\sigma$ and the kernels of mass at most one. For each $0<t<2$, $h>0$ and fixed $A,B>0$, [FiniteGain.lean](ComplexWeierstrass/FiniteGain.lean) chooses $0<\delta<1$, $0\le\tau<t$, $v>t$ and a constant $K$, uniformly in $U,n,R$. Assume

$$
(\sigma\times\sigma)\lbrace |u-u'| < R^{-\delta}\rbrace\le A R^{-\delta h},
\qquad \sup_{u,y}\kappa_u(y+[-1/R,1/R]^2)\le B R^{-\tau}.
$$

The Haar mean of the $\mu\times\mu$ mass of pairs of times in the unit interval with $\Vert g_z(x)-g_z(x')\Vert_\infty\le q^n/(2R)$ is at most $KR^{-v}$. [ActualPairs.lean](ComplexWeierstrass/ActualPairs.lean) bounds that mass by the Gaussian test for the linear projection. The Gaussian moment order and constant are now uniform over phases and observation times.

Conversely, let $r=q^n/(8R)$, and fix a coarse ball of radius $d$ about $y$. For a given $z$, let $G_z$ consist of times in $[0,1]$ with $f(x)$ in the coarse ball and with the image of unit-interval length under $g_z$ having mass at least $m$ in the closed ball of radius $r$ at $g_z(x)$. Suppose the image of unit-interval length under $f$ gives mass at most $M$ to the ball of radius $d+2q^n(D+1)+r$ about $y$. A maximal separated set in $g_z(G_z)$ has at most $M/m$ centres at separation greater than $2r$. Disjointizing its doubled cover and applying Cauchy–Schwarz gives a lower bound for the same pair count. This uses two measures, namely length for the packing and $\mu$ for the pairs. See [LargeBalls.lean](ComplexWeierstrass/LargeBalls.lean) and [LocalPairs.lean](ComplexWeierstrass/LocalPairs.lean).

If $\mu(G_z)\ge 1/2$ for a set of perturbations of Haar measure at least $1/2$, the two bounds imply $m\le 8MK R^{-v}$. [MassGain.lean](ComplexWeierstrass/MassGain.lean) absorbs the fixed loss, obtaining $m\le MR^{-s}$ for some $s>t$ at all sufficiently large $R$. The next two steps construct the rounded laws and the coarse ball with the required estimates under the assumption $t<\min(2,1/\alpha)$.

## Removing the auxiliary measures from the finite criterion

[FiniteObstruction.lean](ComplexWeierstrass/FiniteObstruction.lean) gives a sufficient list of ball and rectangle hypotheses for the preceding gain. In the notation above put $p=q^n$. Take a measurable $G\subset[0,1]$ of length at least $1/2$. Suppose every $x\in G$ satisfies the following estimates.

* The height mass on the unit interval at radius $p$ is at least $L$. The height mass for times in $[-1,2]$ at radius $(7+2(D+1))p$ is at most $M$.
* For the joint time and height mass with centre $(x,f(x))$, the radii $(\epsilon/2,p)$ give mass at least $a$. The radii $(4R^{-\delta},4p)$ and $(2\epsilon,2p/R)$ give mass at most $B$ and $J$ respectively.
* For at least $7/8$ of the perturbations, the perturbed unit-interval height mass at $g_z(x)$ and radius $p/(8R)$ is at least $m$.

For $0<\epsilon\le R^{-1}$ and $D\epsilon\le 1/(8R)$, require $CL\ge2$, $Mw\le a/4$, $CB\le R^{-\delta h}$, $CJ\le wR^{-\tau}$, with positive $C,w$. Here $C$ bounds a time density. The Taylor error condition uses the separate constant called `curvature` in the code.

1. [SelectCell.lean](ComplexWeierstrass/SelectCell.lean) covers the image of $G$ by at most $1/L$ balls of radius $2p$. Some ball retains length at least $L/2$. Normalize this restriction to get a probability dominated by $C$ times length.
2. [LocalGeometry.lean](ComplexWeierstrass/LocalGeometry.lean) and [RectangleGain.lean](ComplexWeierstrass/RectangleGain.lean) pack time intervals of radius $\epsilon/2$ against length in an enlarged height ball. Their doubled intervals cover the sampled times up to a null set. The number of intervals times $w$ is at most $1/4$. The two upper rectangular estimates bound the time marginal and the joint masses in each small box.
3. [TimeCover.lean](ComplexWeierstrass/TimeCover.lean) rounds time measurably. [RoundedTime.lean](ComplexWeierstrass/RoundedTime.lean) discards bins of mass below $w$, losing at most $1/4$ of the probability. The conditional kernel on each retained atom satisfies the desired uniform box bound. It is set to zero outside the retained range.
4. [ManyHits.lean](ComplexWeierstrass/ManyHits.lean) uses Fubini to get at least $3/4$ of the sampled mass for at least half the perturbations. After discarding the light bins at least half remains. [CoverGain.lean](ComplexWeierstrass/CoverGain.lean) applies the preceding gain with both single-scale constants equal to one.

The conclusion is $m\le M R^{-s}$ with $s>t$ uniform in the phase and the observation scale. The statement specifies every hypothesis explicitly. The simultaneous choice below rules out a dimension drop.

## Excluding a dimension drop with three rectangles

Here is the quantitative step which makes the finite-scale argument unconditional for $|P_b(0)|\ge 2$. All logarithms in this step are natural. Suppose the common return dimension $t$ is below $\min(2,1/\alpha)$. Write

$$
A=\log b,\qquad H=-\log\lambda,\qquad D=A-tH>0,\qquad h=D/(2A).
$$

This $D$ denotes the residual time exponent in natural log units per step. In this section we write $D_0$ for the derivative bound called $D$ above. The finite obstruction supplies fixed $0<\delta<1$, $0\le\tau<t$ and $s>t$. Take $R=b^N$, $n=kN$, $p=q^n$, $\epsilon=R^{-1}/(8(D_0+1))$. Choose an integer $k>1$ so large that $K=-\log(q^k)>H$, and set $Z=Kt$. The delayed Taylor error condition holds for all large $N$ since $b^{-kN}/b^{-N}$ tends to zero.

For a positive sequence write its rate as the limit of $-\log u_N/N$. [Decay.lean](ComplexWeierstrass/Decay.lean) proves the rules for comparing rates and taking products and powers. [RectangleDecay.lean](ComplexWeierstrass/RectangleDecay.lean) interpolates the geometric rectangles. If time and height radii have rates $c>0$ and $v>cH/A$, the rectangle mass at almost every phase and time has rate

$$
c+t(v-cH/A).
$$

Indeed, take the geometric family with height ratio $\lambda \exp(-(vA/c-H))$ and compare at indices $\lfloor uN\rfloor$ with $u$ on either side of $c/A$. Both radii are ordered in the same direction. Nestedness gives the two bounds as $u$ approaches $c/A$. Thus the following rates all hold for almost every phase and time. Fixed positive factors in the radii do not affect them.

| Test | Time radius | Height radius | Mass rate |
| --- | --- | --- | --- |
| Coarse height on either fixed time interval | Fixed | Constant times $p$ | $Z$ |
| Packing | $\epsilon/2$ | $p$ | $Z+D$ |
| Time marginal | $4R^{-\delta}$ | $4p$ | $Z+\delta D$ |
| Conditional heights | $2\epsilon$ | $2p/R$ | $Z+D+At$ |
| Fine height | Fixed | $p/(8R)$ | $Z+At$ |

Choose $e>0$ with $3e<\delta D-A\delta h$, $6e<A(t-\tau)$ and $2e<A(s-t)$. A lower threshold for mass of rate $u$ is $\exp(-(u+e)N)$ and an upper threshold is $\exp(-(u-e)N)$. These choices give $L,M,a,B,J,m$ in the order of the preceding tests, using both a lower and an upper threshold for coarse height. Set $C=\exp((Z+2e)N)$ and $w=\exp(-(D+3e)N)$. Direct comparison of exponents gives all four inequalities in the finite obstruction, while $m>MR^{-s}$.

[TypicalTests.lean](ComplexWeierstrass/TypicalTests.lean) proves joint measurability. [DimensionTests.lean](ComplexWeierstrass/DimensionTests.lean) gives probability at least $31/32$ for the six simultaneous tests at an ordinary phase for all large $N$. The measure-preserving maps $U\mapsto S^n U$ and $U\mapsto S^n(U+z)$ give the same probability for each fixed perturbation. [PhaseSelection.lean](ComplexWeierstrass/PhaseSelection.lean) uses Fubini and Markov's inequality. The fraction of phase-time pairs failing the unperturbed tests is at most $1/32$, and the fraction failing the perturbed tests for more than $1/8$ of perturbations is at most $8/32$. The remaining probability exceeds $1/2$, so one phase has a time section of length at least $1/2$. This supplies the set $G$.

[NonunitDimension.lean](ComplexWeierstrass/NonunitDimension.lean) obtains the contradiction $m\le MR^{-s}<m$. Consequently $t=\min(2,1/\alpha)$. [Reciprocal.lean](ComplexWeierstrass/Reciprocal.lean) transfers the dimension to the prescribed series. When the normalized primitive polynomial has constant term one, its reverse is monic with root $1/b$. Hence an algebraic base whose reciprocal is not an algebraic integer must belong to the branch just proved. For rational $b>1$, the reciprocal lies strictly between zero and one and cannot be a rational algebraic integer. The separate transcendental proof applies without reference to a primitive polynomial.

## A transverse slope when $b\lambda |c|<1$

[ConjugateGroup.lean](ComplexWeierstrass/ConjugateGroup.lean) proves $p=1$ if and only if $1/b$ is an algebraic integer. In this case a contracting conjugate exists. For every conjugate $c$, the closure of the translations

$$
T_c(u)_j=\mathrm{Re}(c^j u)\pmod 1,\qquad u\in\mathbb C,
$$

is exactly the physical phase group. Set $d=b\lambda>1$ and assume $0<|c|<1/d$. The [general perturbation argument](ComplexWeierstrass/Perturbation.lean) needs the following facts for a random phase translation and its vector of slopes $Z_U$.

1. The translation belongs to the physical phase group. Its law may be singular there.
2. At time $x\in[0,1]$, the translated and shifted height differs from the original shifted height by $d^{-n} x Z_U$ with a uniform error bounded by $C d^{-n} r^n$, where $0<r<1$. The slope is uniformly bounded.
3. For each $\beta<2$, some common power of the Fourier transform of the slope law has Gaussian average at scale $R$ bounded by $K R^{-\beta}$ uniformly in $U$.

With these hypotheses the mass comparison above applies, now choosing $k$ so that $-k\log r>\log b$ as well as $k\log d>H$. The verified conclusion is [exponent_of_perturbation](ComplexWeierstrass/NonunitDimension.lean).

### A uniform choice of parameters

Write $e(t)=\exp(2\pi i t)$. The real [slope series](ComplexWeierstrass/ConjugateSeries.lean) without the factor $2\pi$ is

$$
S_V(u)=\sum_{j\in\mathbb Z}d^j\mathrm{Re}\big[e(V_j)(e(T_c(u)_j)-1)\big].
$$

The two tails have ratios $d^{-1}$ and $d|c|$ on bounded parameter sets. Every unit projection of the two-coordinate derivative is $2\pi S_V(u)$ for a phase obtained by a constant rotation. For any phase $V$, [scalar_witness](ComplexWeierstrass/ConjugateWitness.lean) gives $u$ with $S_V(u)\ne0$. Indeed, if the function vanished identically, the addition identity would imply $S_{V+w}(1/2)=0$ throughout the orbit closure. Reverse the indices to integrate over the group for $1/c$. Testing against the cosine at index zero gives integral $-1$. The middle harmonic contributes $-2$ times the second moment $1/2$, and the other frequencies are orthogonal. Absolute summability justifies this test.

Compactness gives one finite witness set $J$ for every phase. With alphabet $\mathbb T^J$ choose the continuous digit function

$$
D(a)=\sum_{j\in J}\tfrac12(1-\cos(2\pi a_j))j.
$$

It takes the value zero and every witness value. A Haar-distributed stream $z$ yields the bounded [code](ComplexWeierstrass/ConjugateDigits.lean) $u(z)=\sum_{i\ge0} c^i D(z_i)$. A stream with only its first digit active realizes any chosen witness. Hence the continuous slope differs from any proposed constant on a nonempty open set. [ConjugateSpread.lean](ComplexWeierstrass/ConjugateSpread.lean) minimizes the integrated squared distance to a constant over the compact phase space and a bounded interval of centres. Outside that interval the squared distance is at least one.

After fixing the first $k$ digits the parameter is $u_0+c^k u(z')$. The exact identity

$$
S_V(u_0+c^k u)=S_V(u_0)+d^{-k} S_{V'}(u),\qquad V'_j=(V+T_c(u_0))_{j-k}
$$

and Haar invariance of the tail give the required diameter and lower second moment on each fibre. [ConjugateBranch.lean](ComplexWeierstrass/ConjugateBranch.lean) applies the two-dimensional Gaussian moment theorem with this stream.

### Quantitative error and degree

Choose $\max(b^{-1},d|c|)<r<1$. At $t=b^{-n}x$, the linear approximation for $e(b^j t)-1$ has error at most $C b^j b^{-n} r^{n-j}$. For $j\le n$ use the quadratic bound for small arguments and $b^{j-n}\le r^{n-j}$. For $j>n$ use the linear bound. Multiplication by the transverse difference gives a summable majorant with weight $(d/r)^j$ since $(d/r)|c|<1$. [ConjugateTaylor.lean](ComplexWeierstrass/ConjugateTaylor.lean) sums this bound and rescales by $\lambda^{-n}$. [FastConjugate.lean](ComplexWeierstrass/FastConjugate.lean) assembles the estimates and obtains the sharp graph bound.

If $p=1$ and the primitive equation has degree $m$, the product of the other root moduli is at most $1/b$. If $d^{m-1}<b$, at least one of the corresponding $d|c|$ is strictly less than one. [DegreeBound.lean](ComplexWeierstrass/DegreeBound.lean) allows any nonzero integer annihilator giving this degree test. [Quadratic.lean](ComplexWeierstrass/Quadratic.lean) concludes both theorems at every quadratic base and explicitly at the golden ratio. The strict inequality cannot be relaxed in this summability argument. At this stage the residual graph proposition covers the case where every available transverse multiplier satisfies $d|c|\ge1$.

## Differentiation in the transverse parameter

The next lemmas concern $b^{1-\alpha}|c|>1$, with $0<|c|<1$. Set $\lambda=b^{-\alpha}$ and define $\beta$ by $b^{-\beta}=\lambda|c|$. Thus $\alpha<\beta<1$. Write $F_V$ for the bilateral height with its increment based at zero.

For $w\in\mathbb C$ the derivative of $F_{V+T_c(sw)}(x)$ at $s=0$ is real-linear in $w$. Write its columns as $D_1,D_2$, identifying planar vectors with complex numbers. [ResponseIdentity.lean](ComplexWeierstrass/ResponseIdentity.lean) proves

$$
D_1(x)-iD_2(x)=2\pi i F_{V'}^{(\beta)}(x),
\qquad V'_j=V_j+\arg(c^j)/(2\pi).
$$

Indeed $\mathrm{Re}(c^j)-i\mathrm{Re}(i c^j)=c^j$. The opposite twist recovers the sum with a plus sign. The [two identities](ComplexWeierstrass/ResponseModulus.lean) control the variation of both columns by $C b^{-n\beta}$ on time intervals of length $b^{-n}$. The [power remainder](ComplexWeierstrass/ResponsePower.lean) is uniform for $x\in[0,1]$ and $w$ in the parameter square. Choose $0<\theta<1$ so that $b\lambda |c|^{1+\theta}>1$. Bounding $\min(1,u)$ by $u^\theta$ in the first-order remainder gives an error at most $C s^{1+\theta}$ after summation.

### Separation inside a height ball

Assume the sharp graph estimate at $\beta$ for all phases. [ResponseDimension.lean](ComplexWeierstrass/ResponseDimension.lean) gives lower dimension $\min(2,1/\beta)$ for the distribution of $D=(D_1,D_2)$ at every phase, by Lipschitz decoding and the graph-to-image theorem. Under a putative drop $t<\min(2,1/\alpha)$, choose $\delta<\beta\log b$ and $v<\min(2,1/\beta)$ so that $\delta v>\alpha t\log b$.

[separated_tubes](ComplexWeierstrass/ResponseSelection.lean) gives $\delta,e>0$ independently of $H>\alpha\log b$. For almost every stationary phase and every sufficiently large $N$, one can discard at most $1/32$ of the unit time interval. Every measurable subset of the remainder of length at least $1/2$ carries a probability $\mu$ concentrated in a single height ball of radius $p=\exp(-HN)$, with

$$
\mu\le e^{(Ht+e)N} dx,\qquad
\sup_z\mu\lbrace x:\Vert D(x)-z\Vert < e^{-\delta N}\rbrace\le e^{-eN}.
$$

The estimate comes from [thickening in time](ComplexWeierstrass/ResponsePacking.lean) at radius $b^{-N}$, the rectangle mass rate and the lower dimension of $D$. The strict gap $\delta v-\alpha t\log b$ absorbs the losses in the three mass estimates.

### Collision estimate

Suppose a law of columns has mass at most one and assigns mass at most $L$ to every ball of radius $g$. Suppose each conditional planar height law assigns mass at most $B$ to every ball of radius $r$ and mass at most $S$ to every strip of half-width $2r$. For a uniform $w$ on $[1,2]^2$, [pair_bound](ComplexWeierstrass/ResponseGain.lean) bounds the probability of a collision at radius $r$ between $Y+Dw$ and an independent target $Y'+D'w$ by

$$
BL+4rS/g .
$$

For nearby columns use the ball bound. Otherwise one column of $D-D'$ has norm at least $g$. Integrating that parameter costs at most $4r/g$ and forces a strip restriction in the perpendicular direction. This also handles rank one. [gain_rates](ComplexWeierstrass/ResponseRates.lean) shows strict improvement over $t<2$ when the column bound has a positive power and the other two bounds have exponents sufficiently close to $t$ and one.

### Two time samples and the actual curve

[ResponseSamples.lean](ComplexWeierstrass/ResponseSamples.lean) proves the collision estimate for the following sampling rule. Draw $x$ with the selected law $\mu$, draw $u$ independently from uniform length on $[0,1]$, and retain a measurable subset of pairs $(x,u)$. The resulting measure is a subprobability. At fixed $x$, the required ball and strip bounds refer to the image of the retained $u$-section. This avoids disintegration over the derivative columns.

Choose $m=kN$, $p=\lambda^m=e^{-HN}$, $w\in[1,2]^2$ and $z=x+b^{-m}u$. The normalized height is

$$
Y(x,u)=p^{-1} F_V(z)=p^{-1}F_V(x)+F_{S^m(V+h(x))}(u).
$$

The shift is $S$ and $h(x)$ is the physical phase translation. [ResponseZoom.lean](ComplexWeierstrass/ResponseZoom.lean) shows that the normalized translated height at $z$ differs from $Y(x,u)+D(x)w$ by at most $Cq^m$ for some $q<1$. This uses the power remainder and the modulus of both columns. At $Cq^m\le r/4$, a pair of translated points within distance $pr/2$ gives a [model collision](ComplexWeierstrass/ResponseCompare.lean) within distance $r$.

On the other hand, suppose that for at least half the directions, at least half the retained mass (measured before renormalization) has a translated height ball of radius $pr/8$ with mass at least $m_f$. The unperturbed heights of the points are in a fixed enlargement of the chosen ball, and the translation is bounded by a constant times $p$. If the enlarged ball has mass at most $M$, the packing argument in [ResponseObstruction.lean](ComplexWeierstrass/ResponseObstruction.lean) and the collision estimate give

$$
m_f\le 8 M (B L+4r S_0/g).
$$

Here $S_0$ denotes the strip cap, $B$ the ball cap, and $L$ the column cap.

### Simultaneous tests and the exponent contradiction

Set $r=e^{-KN}$, $g=e^{-\delta N}$ and $L=e^{-eN}$, where $\delta,e$ are supplied by the separation lemma. Fix $0<\varepsilon<K$. The [ball and strip tests](ComplexWeierstrass/ResponseTypicalCaps.lean) give, at high product probability, $B=e^{-(Kt-\varepsilon)N}$ and $S_0=e^{-(K-\varepsilon)N}$. The strip set comes from one fixed member of the common exhaustion. The ball test restricts to good centres at radius $2r$, which controls all balls of radius $r$ meeting that set. [ResponseCaps.lean](ComplexWeierstrass/ResponseCaps.lean) transfers these tests to $Y(x,u)$ by translation.

The [coarse and fine tests](ComplexWeierstrass/ResponseMass.lean) give $M=e^{-(Ht-\varepsilon)N}$ and $m_f=e^{-((H+K)t+\varepsilon)N}$. Each of the three joint tests has probability at least $1023/1024$ for large $N$. The fine test uses times in $[b^{-m},1]$ so translation back by $b^{-m}u$ stays in the unit interval. The [invariance identities](ComplexWeierstrass/ResponseDraw.lean) preserve these probabilities. [ResponseChoose.lean](ComplexWeierstrass/ResponseChoose.lean) chooses a phase with the tube property and a set of times of length at least $7/8$ satisfying the coarse test and passing the two other tests for at least $7/8$ of draws $(u,w)$. Intersecting with the good times for separation still leaves length at least $1/2$. Apply the tube lemma to this intersection, then [average over the selected law](ComplexWeierstrass/ResponseFavour.lean) to obtain the required good directions.

[ResponseStep.lean](ComplexWeierstrass/ResponseStep.lean) now gives the displayed mass inequality. Choose $K>\delta/(2-t)$, then $3\varepsilon<\min(e,K(2-t)-\delta)$ and $\varepsilon<K$. Finally choose $k$ so large that $H=-k\log\lambda>\alpha\log b$ and $-k\log q>K$. Both terms on the right decay strictly faster than the left. [ResponseDescent.lean](ComplexWeierstrass/ResponseDescent.lean) rules out a drop for every ergodic law and uses the stationary transfer to obtain the sharp graph estimate at $\alpha$ for every phase.

### Iteration up to the boundary

With $\gamma=-\log|c|/\log b>0$ the step above increases $\alpha$ to $\alpha+\gamma$. If the sum exceeds one, the fast conjugate argument applies directly. [ResponseJump.lean](ComplexWeierstrass/ResponseJump.lean) iterates these two facts. The only possible obstruction is an exact hit $\alpha+n\gamma=1$, $n$ a positive integer. Its last step requires the sharp estimate at $1-\gamma$.

If a second admissible step $\gamma'>\gamma$ exists, the fast argument proves the estimate at $1-\gamma$ using $\gamma'$. Hence two distinct steps suffice for all parameters. [ResponseRange.lean](ComplexWeierstrass/ResponseRange.lean) proves equivalence to the boundary estimate for bases with a unique step. For each fixed base there are finitely many positive integers $n<1/\gamma$. Only algebraic bases can remain, so the set of candidate pairs is countable. [ResponseConclusion.lean](ComplexWeierstrass/ResponseConclusion.lean) states both original conclusions off this set, including all prescribed phases and the compact slice.

At $b\lambda |c|=1$, the negative-index majorant for the parameter derivative stops being summable and the positive-index majorant for the fast-conjugate slope has the same problem. Neither of the two strict arguments covers equality.

## A finite approximation at equality

Suppose $\rho=|c|\in(0,1)$ and $b\lambda\rho=1$. The [critical shear theorem](ComplexWeierstrass/BoundaryShear.lean) gives the following statement for every $\delta>0$. There are $d,D>0$ such that for every $\varepsilon>0$ and all sufficiently large $m$ one can choose a continuous parameter map $A:[1,2]^2\to H$ and a measurable set $G$ of phases of probability at least $1-\delta$ under **every** $H$-invariant law. For $V\in G$ there is $Z_V$ with $d\le\Vert Z_V\Vert\le D$ and, uniformly over $w\in[1,2]^2$ and $0\le x\le1$,

$$
\Vert F_{V+A(w)}(x)-F_V(x)-\lambda^m w_1 x Z_V\Vert\le\varepsilon \lambda^m.
$$

Here $H$ is the physical phase group. Neither ergodicity nor an entropy assumption is needed for this statement.

1. For a unit direction $u$, put $a_j=\mathrm{Re}(c^j u)/\rho^j$. The linear part of the change for parameter $\rho^n u$ is $\rho^n x$ times $-(2\pi)^2\sum_{-n\le j<0} a_j e(V_j)$. [BoundaryEnds.lean](ComplexWeierstrass/BoundaryEnds.lean) bounds the errors after division by $\rho^n$ by two geometric sequences centred at $j=0$ and $j=-n$. [BoundaryApprox.lean](ComplexWeierstrass/BoundaryApprox.lean) sums them uniformly.
2. Either $u=1$ or $u=i$ gives $\sum a_j^2\ge n/2$. [BoundaryBand.lean](ComplexWeierstrass/BoundaryBand.lean) adapts the normalized moment argument from the real project to bound both tails of the absolute normalized real drift, including a small interval about zero. Applying the upper bound also to the quarter rotation in [BoundarySize.lean](ComplexWeierstrass/BoundarySize.lean) controls both coordinates.
3. [BoundaryScale.lean](ComplexWeierstrass/BoundaryScale.lean) chooses $n$ such that $\rho\lambda^m\le\rho^n\sqrt n\le\lambda^m$ and the uniform remainder is at most $\varepsilon\lambda^m$. Take $A(w)=T_c(\rho^n(w_1/2)u)$. The [normalized coefficient](ComplexWeierstrass/BoundaryNorm.lean) has both required bounds.

The order of quantifiers matters. The theorem permits taking $m$ arbitrarily large after fixing $\varepsilon$. It does not assert an error exponentially small in $m$. We compare mass ratios over a block of fixed length while allowing the starting depth to grow without bound.

## Mass ratios at equality

[BoundaryContradiction.lean](ComplexWeierstrass/BoundaryContradiction.lean) uses two time indices. First fix a large $N$. It controls all exponents in the contradiction. Only then take $m$ arbitrarily large, with no upper bound in terms of $N$. Write $p=\lambda^m$. This choice permits the use of the shear approximation with a prescribed small error.

Suppose a shift-ergodic, translation-invariant phase law has height exponent $t<\min(2,1/\alpha)$. Choose $A$ strictly between $-t\log\lambda$ and $\log b$, and write $h=\log b-A>0$. Choose a positive integer $k$ so that $K=-k\log\lambda$ satisfies $K(2-t)>\log b$. For a sufficiently small $\varepsilon>0$, set

$$
r=e^{-(K-\varepsilon)N},\qquad s=e^{-(Kt+\varepsilon)N},\qquad
w=\frac{\varepsilon}{256(Kt+\varepsilon)}.
$$

The shear theorem, with discarded probability $w$, gives constants $d,D$ independent of $N$. Its approximation tolerance is $r/8$. Let $J$ bound the height change divided by $p$ on time intervals of length $b^{-m}$. Choose $R=J+1+2(2D+1)+1$ and $C=R+J+1+2(2D+1)$. Fix $i$ so that $C\lambda^i\le1$ and $L=\lambda^{-i}\ge2$.

### A frequent ratio and an eventual time bound

Write $\sigma_V$ for the image of unit interval length by the bilateral height $F_V$. At arbitrarily large $m$, a set of phase-time pairs of probability at least $32w$ satisfies $x\in[b^{-m},1]$ and

$$
\sigma_V(B(F_V(x),pr/8)) \ge s \sigma_V(B(F_V(x),Cp)).
$$

Here and below the height balls in the ratio are closed. To prove this, take $q=\lambda^{kN}$ and put $a_j=-\log\sigma_V(B(F_V(x),q^j))$. The increments are nonnegative and $a_j/j\to KtN$ almost surely. Because $Kt<(Kt+\varepsilon)(1-128w)$, a fraction at least $128w$ of the first $n$ increments are at most $(Kt+\varepsilon)N$ for all large $n$. [BoundaryFrequency.lean](ComplexWeierstrass/BoundaryFrequency.lean) integrates this frequency to get arbitrarily large indices of probability at least $64w$. Take $m=i+kNj$ and use $\lambda^{kN}\le\lambda^i r/8$ for large $N$. [BoundaryRatio.lean](ComplexWeierstrass/BoundaryRatio.lean) includes the loss from trimming the left endpoint of the time interval.

For the other test, let $\nu_V$ be the image of $(1+x^2)^{-1} dx$ on the whole line under $F_V$. For all sufficiently large $N$ and then all sufficiently large $j=m-i$, a set of phase-time pairs of probability at least $1-w$ satisfies

$$
\left|\lbrace u:|u-x|\le2b^{-N}, \Vert F_V(u)-F_V(x)\Vert\le Lp\rbrace\right|
\le 5e^2 e^{-hN}\nu_V(B(F_V(x),Lp)).
$$

[BoundaryTime.lean](ComplexWeierstrass/BoundaryTime.lean) telescopes the first $N$ information increments at depth $j$. For fixed $N$ their limit as $j\to\infty$ is a Birkhoff sum whose average tends to $-t\log\lambda<A$. [BoundaryWindow.lean](ComplexWeierstrass/BoundaryWindow.lean) compares the narrow and broad Cauchy weights. [BoundaryTests.lean](ComplexWeierstrass/BoundaryTests.lean) gives exactly the order of quantifiers needed to intersect this test with arbitrarily deep ratio levels.

### A common cell and cancellation

As in the strict case, sample $x,u$ from the unit interval and a direction $v$ from the parameter square. Test the ratio at $(V+A(v),x+b^{-m}u)$ and the ball and strip bounds at $(S^m(V+h_b(x)),u)$, where $h_b$ is the physical phase orbit and $A(v)$ denotes the translation from the shear theorem. The latter bounds have failure probability at most $w$ and are

$$
B=e^{-((K-\varepsilon)t-\varepsilon)N},\qquad S_0=e^{-(K-2\varepsilon)N}.
$$

[BoundaryDraw.lean](ComplexWeierstrass/BoundaryDraw.lean) preserves the ratio probability by translation invariance and the trimmed time condition. [BoundaryChoice.lean](ComplexWeierstrass/BoundaryChoice.lean) selects a phase with the shear bounds and a time set $U$ of length at least $w$ on which the time estimate holds and at least $2w$ of the draws pass both other tests.

[BoundaryCell.lean](ComplexWeierstrass/BoundaryCell.lean) integrates in the centre $y$ with planar Lebesgue measure. For $T=U\cap F_V^{-1}B(y,p)$ one can choose $y$ with

$$
\nu_V(B(y,(L+1)p)) < Q |T|,\qquad
Q=\frac{(L+1)^2\nu_V(\mathbb R^2)+1}{w}.
$$

Indeed the integrals of the two sides over all centres are $4(L+1)^2p^2\nu_V(\mathbb R^2)$ and $4p^2 Q|U|$. In particular $|T|>0$. Let $\mu$ be normalized length on $T$. Two times in $T$ whose columns $(xZ_V,0)$ fall in one ball of radius $db^{-N}$ differ by at most $2b^{-N}$. Their heights differ by at most $2p\le Lp$. The time test at one such point and the displayed inequality give the column mass bound $5e^2 Q e^{-hN}$ in [BoundaryCondition.lean](ComplexWeierstrass/BoundaryCondition.lean).

Let $M=\sigma_V(B(y,Rp))>0$. The translated height differs by at most $(2D+1)p$ on the unit interval. The constants $R,C$ ensure that the coarse mass used in the translated ratio is at least $M$, and that the coarse mass in the pair inequality is at most $M$. [BoundaryHits.lean](ComplexWeierstrass/BoundaryHits.lean) yields at least $w$ of the directions with a fraction at least $w$ of successful samples, each having translated fine mass at least $sM$. The cost of freezing $x+b^{-m}u$ at $x$ in the column is absorbed by taking $2Db^{-m}\le r/8$. The [pair comparison](ComplexWeierstrass/BoundaryPairs.lean) cancels $M$ and [BoundaryStep.lean](ComplexWeierstrass/BoundaryStep.lean) gives

$$
w^3s\le 5e^2 B Q e^{-hN}+\frac{4r}{d b^{-N}}S_0 .
$$

The two decay exponents on the right are $(K-\varepsilon)t-\varepsilon+h$ and $2K-3\varepsilon-\log b$. Both exceed $Kt+\varepsilon$ for the [chosen parameters](ComplexWeierstrass/BoundaryGap.lean). This contradicts the inequality for large $N$. [BoundaryGraph.lean](ComplexWeierstrass/BoundaryGraph.lean) gives the sharp graph bound at equality, even without uniqueness of the conjugate modulus. The [iteration and equivalence](ComplexWeierstrass/ResponseRange.lean) now give [both main theorems](ComplexWeierstrass/Main.lean).

## Scope of verification

The [audit](Audit.lean) checks the two proofs against their original types and inspects transitive axiom dependencies. [Counterexample.lean](ComplexWeierstrass/Counterexample.lean) also proves the two strict inequalities and empty interior for a common compact set. The formal proof does not verify each intermediate lemma of the manuscript. The limiting magnification constructions and some entropy arguments have been replaced by direct estimates. Auxiliary results on labelled processes, mixtures and entropy gain remain available with their stated hypotheses.
