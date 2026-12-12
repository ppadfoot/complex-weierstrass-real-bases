# Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.0.0 · 12 December 2026

[Read the paper (PDF)](iuzhakov-complex-weierstrass-real-bases.pdf) · [LaTeX source](iuzhakov-complex-weierstrass-real-bases.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

**Lean work in progress.** [Checked results and open goals](formalization/README.md) · [Proof guide](formalization/ProofGuide.md). Lean verifies the smooth and critical cases in full. [The critical case](formalization/ComplexWeierstrass/Critical.lean) includes every locally Lipschitz perturbation. The [slicing argument](formalization/ComplexWeierstrass/Slicing.lean) proves Theorem B from Theorem A. Both theorems are [verified for every rational base, including all integers, and whenever the reciprocal of the base is not an algebraic integer](formalization/ComplexWeierstrass/Reciprocal.lean). This includes [all transcendental bases](formalization/ComplexWeierstrass/Transcendental.lean). Lean now also verifies both theorems [for every quadratic base, including the golden ratio](formalization/ComplexWeierstrass/Quadratic.lean). More generally, the [conjugate argument](formalization/ComplexWeierstrass/FastConjugate.lean) works in the rough range if $b^{1-\alpha}|c|<1$ for some nonzero conjugate $c$. The remaining graph estimate concerns bases of degree at least three with algebraic-integer reciprocal where this strict inequality fails for every conjugate.

## The complex Weierstrass series

Let $b>1$ be real, let $\alpha>0$ and fix a sequence of phases $\theta_n$ modulo one. The amplitude factor is $\lambda=b^{-\alpha}$. Consider the uniformly convergent complex series

$$
W_\theta(x)=\sum_{n=0}^{\infty} b^{-\alpha n}\exp\bigl(2\pi i(b^n x+\theta_n)\bigr).
$$

The frequencies are the ordinary real powers $b^n$. The all-zero sequence gives the classical complex Weierstrass function. Its real part is the cosine series. The paper treats every prescribed sequence, including phases that change at every scale.

There are two different sets associated with an interval $I$. The **planar image** is the trace $W_\theta(I)$ in the complex plane. The **space graph** also records the time coordinate, so its points are $(x,\operatorname{Re}W_\theta(x),\operatorname{Im}W_\theta(x))$ in three-dimensional space.

## Theorem A. Image and graph dimensions

For every real $b>1$, every $0<\alpha\leq 1$, every prescribed phase sequence and every interval $I$ of positive length, the Hausdorff dimensions are

$$
\dim_H W_\theta(I)=\min\left\lbrace 2,\frac{1}{\alpha}\right\rbrace,
$$

$$
\dim_H G_I(W_\theta)=\min\left\lbrace 3-2\alpha,\frac{1}{\alpha}\right\rbrace.
$$

On bounded intervals the box dimensions agree with these values. Sending normalized length to the image and the graph gives two **exact-dimensional measures** with the corresponding exponents. A measure has exact dimension $s$ if a ball of radius $r$ about almost every point has mass $r^{s+o(1)}$ as $r$ tends to zero.

The result holds on bounded measurable sets of positive length and persists under addition of a locally Lipschitz complex function. For $\alpha>1$ the original series has image and graph dimensions one. [Theorem A, p. 1](iuzhakov-complex-weierstrass-real-bases.pdf#page=1) · [End of the proof, §§11–12](iuzhakov-complex-weierstrass-real-bases.pdf#page=24)

| Base | Exponent | Planar image | Space graph |
| --- | --- | --- | --- |
| $3/2$ | $1/3$ | $2$ | $7/3$ |
| Real root of $b^3=b+1$ | $1/2$ | $2$ | $2$ |
| Golden ratio | $3/4$ | $4/3$ | $4/3$ |

For $\alpha<1/2$ the image has dimension two while the graph has strictly larger dimension. Dimension two by itself does not imply positive area or nonempty interior.

## Theorem B. A compact exceptional set of times

[Lai, Lau and Zhang, Conjecture 6.1](https://arxiv.org/html/2603.05986v2#S6) concerns the zero-phase series starting at index one, denoted by $W^+$ in the paper. Its proposed dimension formulas agree with Theorem A on sets of positive length. For every $b>1$ and $0<\alpha<1/2$, a plane section of the graph gives a compact set of times $E$ in the unit interval with

$$
\dim_H E=\dim_B E=1-\alpha,
$$

$$
\dim_H W^+(E)=\dim_B W^+(E)=\dim_H G_E(W^+)=\dim_B G_E(W^+)=2-2\alpha.
$$

At $\alpha=1/4$ the time set has dimension $3/4$. The proposed image and graph dimensions are $2$ and $9/4$, while the two actual dimensions are both $3/2$. This also rules out interior points in that image. The same compact set therefore contradicts all three parts of the conjecture as stated for arbitrary Borel sets. [Theorem B, p. 2](iuzhakov-complex-weierstrass-real-bases.pdf#page=2) · [Proof by slicing, §13](iuzhakov-complex-weierstrass-real-bases.pdf#page=27)

## Earlier work and the proof

[Ren and Shen, Corollary 1.1](https://arxiv.org/abs/2404.06778) gives the graph formula for the zero-phase complex exponential at integer bases in the range $0<\alpha<1$. Proposition 13.1 derives an image estimate from a graph measure estimate. The new argument treats non-integer bases and prescribed phases as well. [Background, §1.2](iuzhakov-complex-weierstrass-real-bases.pdf#page=2)

**The main difficulty.** Projecting the complex series onto any line gives a cosine series. The direction that needs to be controlled can depend on the pair of points being compared. The proof finds a single restriction of the time measure with concentration bounds in all directions at once. These bounds survive magnification and control a moving strip in the Fourier integral. [Transfer, §3](iuzhakov-complex-weierstrass-real-bases.pdf#page=5) · [Conditional measures, §5](iuzhakov-complex-weierstrass-real-bases.pdf#page=10) · [Strip estimate (7.4), p. 15](iuzhakov-complex-weierstrass-real-bases.pdf#page=15)

**The arithmetic of the base.** One can vary past phases while fixing future phases for transcendental bases and one class of algebraic bases. In the remaining class a contracting algebraic conjugate supplies the variation. Taylor coefficients give additional graph coordinates. At the critical rate a weighted Gaussian limit forces the time coordinate in the magnifications to concentrate at a point. [Past phases, §8](iuzhakov-complex-weierstrass-real-bases.pdf#page=16) · [Contracting conjugates, §9](iuzhakov-complex-weierstrass-real-bases.pdf#page=19) · [Critical rate, §10](iuzhakov-complex-weierstrass-real-bases.pdf#page=23)

## Companion papers

- [Hausdorff dimension of Weierstrass cosine graphs for real bases](https://github.com/ppadfoot/weierstrass-real-bases) · [Zenodo](https://doi.org/10.5281/zenodo.24395193)
- [Hausdorff dimension of Takagi graphs for real bases](https://github.com/ppadfoot/takagi-real-bases) · [Zenodo](https://doi.org/10.5281/zenodo.24990650)

## Reproducing the PDF

The manuscript is a single LaTeX source with an embedded bibliography. With a standard TeX Live installation, run the following command from the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error iuzhakov-complex-weierstrass-real-bases.tex
```

## Acknowledgement of assistance

OpenAI's GPT models were used extensively to develop arguments, draft the text and check the proofs. The checks included separate model reviews and discussion of objections. The [Lean development](formalization/) on this branch verifies part of the preprint. Both main statements together are equivalent in Lean to the rough graph estimate for bases whose reciprocals are algebraic integers.

## How to cite this preprint

Iuzhakov, Timofei (2026). *Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases*. Preprint, version 1.0.0. [GitHub](https://github.com/ppadfoot/complex-weierstrass-real-bases)

[Download BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

```bibtex
@unpublished{iuzhakov2026complexweierstrass,
  author   = {Iuzhakov, Timofei},
  title    = {Hausdorff dimensions of complex {Weierstrass} curves
              and their graphs for real bases},
  year     = {2026},
  month    = dec,
  date     = {2026-12-12},
  note     = {Preprint, version 1.0.0},
  url      = {https://github.com/ppadfoot/complex-weierstrass-real-bases},
  keywords = {complex Weierstrass function, Hausdorff dimension, non-integer bases,
              prescribed phases, exact-dimensional measures}
}
```
