# Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Manuscript version **1.0.0** · 12 December 2026

[Article and abstract](https://ppadfoot.github.io/complex-weierstrass-real-bases/) · [Zenodo preprint (DOI 10.5281/zenodo.25134079)](https://doi.org/10.5281/zenodo.25134079) · [Read the paper (PDF)](iuzhakov-complex-weierstrass-real-bases.pdf) · [LaTeX source](iuzhakov-complex-weierstrass-real-bases.tex) · [Lean 4 proofs](formalization/ComplexWeierstrass/Main.lean) · [Proof guide](formalization/ProofGuide.md) · [BibTeX](CITATION.bib) · [Author website](https://ppadfoot.github.io/) · [All four papers on fractal geometry](https://ppadfoot.github.io/weierstrass-real-bases/papers/)

## What is the Hausdorff dimension of the image of the complex Weierstrass function?

This paper determines the **Hausdorff dimension of the complex Weierstrass curve and its space graph** for every real base $b>1$, including non-integer bases. The series is

$$
W_\theta(x)=\sum_{n=0}^{\infty}\lambda^n\exp\bigl(2\pi i(b^n x+\theta_n)\bigr),
\qquad \lambda=b^{-\alpha},\quad \alpha>0.
$$

The phases $\theta_n$ can be prescribed separately at every scale. Setting them all to zero gives the classical complex Weierstrass function. Its real part is the [Weierstrass cosine series](https://github.com/ppadfoot/weierstrass-real-bases).

The **planar image** records the points traced by the curve. The **space graph** also records when each point is visited. For example, take $b=3/2$ and $\alpha=1/3$. On every interval of positive length the image has dimension $2$ and the graph has dimension $7/3$, for every choice of phases.

[Theorem A](#theorem-a-image-and-graph-dimensions) gives both formulas. [Theorem B](#theorem-b-a-compact-counterexample) shows what can go wrong on a compact set of times of zero length. Both theorems are [formally verified in Lean 4](#lean-4-formalization).

## Theorem A. Image and graph dimensions

Let $E$ be a bounded Lebesgue measurable set of positive length. For $0<\alpha\leq 1$, let $f=W_\theta+g$, where $g$ is any locally Lipschitz complex-valued function. Write $G_E(f)$ for the set of pairs $(x,f(x))$ with $x$ in $E$. Identifying the complex plane with two real coordinates puts this graph in three-dimensional space.

The Hausdorff and box dimensions of the **image** are

$$
\dim_H f(E)=\dim_B f(E)=\min\left\lbrace 2,\frac{1}{\alpha}\right\rbrace.
$$

The corresponding dimensions of the **graph** are

$$
\dim_H G_E(f)=\dim_B G_E(f)=\min\left\lbrace 3-2\alpha,\frac{1}{\alpha}\right\rbrace.
$$

The two measures obtained by mapping normalized length on $E$ to the image and the graph are exact dimensional with the same respective dimensions. For a measure of exact dimension $s$, a ball of radius $r$ about almost every point has mass $r^{s+o(1)}$ as $r$ tends to zero.

At $\alpha=1/2$ both dimensions equal two. Below that threshold, the image has dimension two and the graph has strictly larger dimension. Above it, the two dimensions agree. For $\alpha>1$ and $g=0$, all four set dimensions and both measure dimensions equal one.

[Theorem A, p. 1](iuzhakov-complex-weierstrass-real-bases.pdf#page=1) · [Completion of the proof, §§11–12](iuzhakov-complex-weierstrass-real-bases.pdf#page=24) · [Lean statements with explicit series](formalization/SeriesCheck.lean)

## Theorem B. A compact counterexample

Can one replace positive length by a prescribed Hausdorff dimension of the time set? [Lai, Lau and Zhang, Conjecture 6.1](https://arxiv.org/html/2603.05986v2#S6) proposes dimension formulas for arbitrary Borel sets for the zero-phase series starting at index one,

$$
W^+(x)=\sum_{n=1}^{\infty} b^{-\alpha n}\exp(2\pi i b^n x).
$$

In the notation of Lai, Lau and Zhang this is $W_{\beta,\lambda}$ with $\beta=\alpha$ and $\lambda=b$. The general series of Theorem A starts at index zero.

For every $b>1$ and $0<\alpha<1/2$, Theorem B gives a compact set $E$ in the unit interval with

$$
\dim_H E=\dim_B E=1-\alpha.
$$

On this same set, the image and graph have a common Hausdorff dimension

$$
\dim_H W^+(E)=\dim_H G_E(W^+)=2-2\alpha.
$$

Their box dimensions have the same value. The construction takes a plane section of the graph on which the height determines the time by a Lipschitz map.

**At $\alpha=1/4$**, the time set has dimension $3/4$. The same compact set contradicts all three parts of the conjecture.

| Property | Conjecture 6.1 | Theorem B |
| --- | ---: | ---: |
| Image dimension | 2 | 3/2 |
| Graph dimension | 9/4 | 3/2 |
| Interior of the image | Nonempty | Empty |

The image has empty interior because its Hausdorff dimension is less than two. The question of interior for the image of a whole interval is separate.

[Theorem B, p. 2](iuzhakov-complex-weierstrass-real-bases.pdf#page=2) · [Slicing argument, §13](iuzhakov-complex-weierstrass-real-bases.pdf#page=27) · [Lean proof of the counterexample](formalization/ComplexWeierstrass/Counterexample.lean)

## From the cosine series to the complex curve

[Ren and Shen, Corollary 1.1](https://arxiv.org/abs/2404.06778) gives the graph formula for the zero-phase complex exponential at integer bases in the range $0<\alpha<1$. Theorem A also treats non-integer bases and arbitrary prescribed phases. [Background, §1.2](iuzhakov-complex-weierstrass-real-bases.pdf#page=2)

**Why the scalar argument needs an extra step.** Every projection of the complex curve onto a line is a cosine series with shifted phases. In the planar proof the required direction can depend on the pair of points being compared. The argument selects one large set of times on which the concentration estimates hold in every direction at once. This allows the direction to be chosen after the restriction. [Common strip bounds in Lean](formalization/ComplexWeierstrass/CommonStrips.lean) · [Estimate (7.4), p. 15](iuzhakov-complex-weierstrass-real-bases.pdf#page=15)

**How the proof handles the base.** For transcendental bases the phases can vary independently under the invariant measure. For algebraic bases the proof uses either a change of past phases that leaves the future fixed or a contracting algebraic conjugate. In the critical case the Lean proof compares masses at two scales and rules out a drop in dimension. [Past phases, §8](iuzhakov-complex-weierstrass-real-bases.pdf#page=16) · [Contracting conjugates, §9](iuzhakov-complex-weierstrass-real-bases.pdf#page=19) · [Critical case in Lean](formalization/ProofGuide.md#mass-ratios-at-equality)

## Companion papers

- [Hausdorff dimension of Weierstrass cosine graphs for real bases](https://ppadfoot.github.io/weierstrass-real-bases/) · [GitHub](https://github.com/ppadfoot/weierstrass-real-bases) · [DOI 10.5281/zenodo.24395193](https://doi.org/10.5281/zenodo.24395193)
- [Hausdorff dimension of Takagi graphs for real bases](https://ppadfoot.github.io/takagi-real-bases/) · [GitHub](https://github.com/ppadfoot/takagi-real-bases) · [DOI 10.5281/zenodo.24990650](https://doi.org/10.5281/zenodo.24990650)
- [Hausdorff dimensions of the complex Riemann curve and its graphs](https://ppadfoot.github.io/riemann-curve-dimension/) · [GitHub](https://github.com/ppadfoot/riemann-curve-dimension) · [DOI 10.5281/zenodo.25130248](https://doi.org/10.5281/zenodo.25130248)

## Lean 4 formalization

[Download the formalization (ZIP)](complex-weierstrass-lean.zip) · [Verification log](verification.log) · [SHA-256 checksums](SHA256SUMS)

The [main declarations](formalization/ComplexWeierstrass/Main.lean) are `ComplexWeierstrass.theoremA` and `ComplexWeierstrass.theoremB`. They prove the [original statements](formalization/ComplexWeierstrass/Statements.lean) without additional hypotheses. [SeriesCheck.lean](formalization/SeriesCheck.lean) checks both results directly against the two exponential series above.

To reproduce the checks, start in the repository root with Git and elan installed. The project pins Lean 4.33.1 and its dependencies.

```sh
cd formalization
lake exe cache get
bash verify.sh
```

The [audit](formalization/Audit.lean) checks 2,047 declarations. Both main theorems and the counterexample depend only on `propext`, `Classical.choice` and `Quot.sound`. The [proof guide](formalization/ProofGuide.md) explains how direct estimates at finite scales replace parts of the manuscript's argument. [Verification instructions](formalization/README.md#reproduce-the-checks)

## Manuscript preparation

The author used GPT (OpenAI) and Claude (Anthropic) to test conjectures, derive and check formulas, draft arguments and develop the Lean formalization.

To rebuild the PDF, run the following command from the repository root with TeX Live installed.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error iuzhakov-complex-weierstrass-real-bases.tex
```

## How to cite this preprint

Iuzhakov, Timofei (2026). *Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases* (preprint, version 1.0.0). Zenodo. [DOI 10.5281/zenodo.25134079](https://doi.org/10.5281/zenodo.25134079)

[Download BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

For LaTeX, paste this entry into your `.bib` file and cite the paper with `\cite{iuzhakov2026complexweierstrass}`.

```bibtex
@unpublished{iuzhakov2026complexweierstrass,
  author   = {Iuzhakov, Timofei},
  title    = {Hausdorff dimensions of complex {Weierstrass} curves
              and their graphs for real bases},
  year     = {2026},
  month    = dec,
  date     = {2026-12-12},
  note     = {Zenodo preprint, version 1.0.0},
  doi      = {10.5281/zenodo.25134079},
  url      = {https://doi.org/10.5281/zenodo.25134079},
  keywords = {complex Weierstrass function, Hausdorff dimension, non-integer bases,
              prescribed phases, exact-dimensional measures}
}
```
