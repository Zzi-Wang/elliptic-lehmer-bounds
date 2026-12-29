# Elliptic Lehmer bounds

**Research drafts · Updated 29 December 2026 · Independent review pending**

The elliptic papers study how the Galois group of a point field affects lower bounds for the Néron–Tate height. They also study relative heights over torsion fields and on powers of an elliptic curve. **The unrestricted elliptic Lehmer conjecture remains open in this work.**

[Effective Bogomolov paper](#effective-bogomolov-bounds) · [Start with Paper I](papers/alternating-factors.pdf) · [Hypotheses and proof dependencies](REVIEW.md) · [All PDFs](papers/) · [LaTeX sources](tex/)

## Main manuscripts

|   | Manuscript | Main question | Source |
|---|---|---|---|
| I | [Elliptic Lehmer bounds and alternating composition factors](papers/alternating-factors.pdf) | Which normal closure groups force the inverse-degree bound for a point, even if its field is nonnormal? | [TeX](tex/alternating-factors.tex) |
| II | [Affine inertia and a relative height bound for elliptic curves](papers/affine-inertia.pdf) | Can one remove the dependence on the $p$-part of the relative degree at a fixed supersingular place? | [TeX](tex/affine-inertia.tex) |
| III | [A relative height bound on powers of a non-CM elliptic curve](papers/elliptic-powers.pdf) | How does the joint degree constrain the height pairing of an independent tuple? | [TeX](tex/elliptic-powers.tex) |
| IV | [One potentially supersingular place and the Galois group of a point field](papers/one-place-extension.pdf) | How far does the group criterion extend with just one place and bounded ramification in the base? | [TeX](tex/one-place-extension.tex) |

### The proposed group criterion

Fix an elliptic curve $E/\mathbb Q$, a point $P_0$ of infinite order and $D_0=[\mathbb Q(P_0):\mathbb Q]$. Write $G_0$ for the Galois group of the normal closure of the point field. Fix $M$ independently of the point.

Paper I proposes that if $G_0$ has no alternating composition factor $A_m$ with $m>M$, then

$$
\widehat h_E(P_0)\ge \frac{c(E,M)}{D_0}.
$$

This includes solvable normal closures with no restriction on derived length. The denominator is the point degree. The proof for solvable groups uses only the affine case of the group argument. The general case uses the classification of finite simple groups.

The quantitative refinement uses a **second degree** $D$ after removal of complete division fibres. In the non-CM case over $\mathbb Q$, $D_0=u^2D$. Put $m(G_0)=\max(\{1\}\cup\{m\ge5:A_m\text{ is a composition factor of }G_0\})$. Using the joint estimate in Paper III, Paper I obtains the candidate bound

$$
D_0\widehat h_E(P_0)\gg_E
\sqrt{\frac{D}{m(G_0)}}\exp\big(-C_E(\log(3D))^{12/13}\big).
$$

For a complete division fibre, $D$ may stay bounded while $D_0$ grows. For a single natural alternating block with $m(G_0)=D$, the square-root factor equals one. These cases explain why the estimate does not establish the general conjecture.

Paper I also gives a route to the group criterion using [Goel's joint height estimate](https://hexagonmath.org/pdf/2612.04114v2#page=2) in place of Paper III. The CM argument has a different reduction and uses [Carrizosa's theorem](https://www.numdam.org/item/CRMATH_2008__346_23-24_1219_0.pdf#page=2). See [the review guide](REVIEW.md) for the precise fields and qualifications.

### The relative bounds

In Paper II, $D=[F(P):F]$ for $F=K^{\mathrm{ab}}(E_{\mathrm{tors}})$. Under the single-place assumptions of [Goel's Theorem B](https://hexagonmath.org/pdf/2612.04115v2#page=3), the proposed elliptic estimate is

$$
\widehat h_E(P)\gg_{E,K,v} D^{-1}\exp\big(-C_{E,K,v}\sqrt{\log(3D)}\big).
$$

The error factor still tends to zero. Paper III treats fixed powers of one non-CM elliptic curve over $\mathbb Q$. It uses the joint degree over $\mathbb Q(E_{\mathrm{tors}})$ for independent points and an obstruction index for subvarieties.

## Effective Bogomolov bounds

**29 December 2026 · Research drafts for independent review**

[Paper V · Effective Bogomolov bounds on abelian varieties](papers/effective-bogomolov.pdf) · [LaTeX](tex/effective-bogomolov.tex) · [Review guide](REVIEW.md#effective-bogomolov-bounds)

This paper studies the essential minimum of a positive-dimensional subvariety $X$ of a polarized abelian variety $(A,L)$ over the algebraic numbers. Assume that $X$ is integral, proper in $A$, and contained in no translate of a proper abelian subvariety. Write $g=\dim A$ and $r=\dim X$. The degree consequence of Theorem 1 is

$$
\mu_L(X)\ge C_{g,r}\left(\frac{\deg_L A}{\deg_L X}\right)^{1/(g-r)}.
$$

Theorem 1 bounds the essential minimum by the reciprocal geometric obstruction index times a constant depending only on $g$. Taking $X$ itself as the obstruction gives Corollary 2. Sections 7–10 give another proof of the degree estimate using multiplier ideals and conormal spaces. Appendix A sharpens the constant in the heat argument.

This paper supersedes [drafts B1 and B2](https://github.com/Zzi-Wang/elliptic-lehmer-bounds/tree/a42887b050eac73d4a5ca69617904d5f3f3581ef/papers). Both arguments require positive geometric dimension. The pointwise elliptic Lehmer problem remains separate.

## Supporting notes

|   | Note | Role | Source |
|---|---|---|---|
| A | [Relative heights at a place of potentially supersingular reduction](papers/potentially-supersingular.pdf) | One-dimensional input for IV | [TeX](tex/potentially-supersingular.tex) |
| B | [A relative height bound at a single supersingular place](papers/cartan-orbits.pdf) | Cartan action and local changes of origin | [TeX](tex/cartan-orbits.tex) |
| C | [Weighted Frobenius levels and the elliptic Lehmer problem](papers/weighted-levels.pdf) | Weighted comparisons and their limitations | [TeX](tex/weighted-levels.tex) |
| D | [Quadratic transport and a criterion for the elliptic Lehmer bound](papers/quadratic-transport.pdf) | Absolute transport criterion | [TeX](tex/quadratic-transport.tex) |
| E | [Quadratic transport over a torsion field](papers/relative-transport.pdf) | Relative transport and completed fibres | [TeX](tex/relative-transport.tex) |
| F | [Heights of evaluation spaces on an elliptic curve](papers/evaluation-heights.pdf) | Plücker heights and variational energies | [TeX](tex/evaluation-heights.tex) |

## Building the papers

The PDFs are already included. To rebuild them, use Python 3.10 or later and a TeX installation with pdfLaTeX. The [shared style](tex/elliptic.sty) uses the New TX fonts, `mathtools`, `amsthm`, `microtype`, `booktabs`, `enumitem`, `geometry`, `xcolor`, `hyperref`, `fancyhdr`, `mathrsfs` and `lastpage`. No additional Python libraries are needed.

```sh
python scripts/build.py
python scripts/build.py alternating-factors elliptic-powers
```

The first command builds the full collection. The second rebuilds only the named papers. Intermediate files go to `build/`. A successful build checks typesetting and cross-references. Mathematical claims require separate verification.

## Provenance

Published under the GitHub account [Zzi-Wang](https://github.com/Zzi-Wang). No individual author is listed in this edition. OpenAI Codex contributed to the mathematical arguments, writing, translation and consistency checks. This collection is a curated snapshot of ongoing research. The papers have no accompanying formal proof or completed independent peer review. No claim of priority is made.
