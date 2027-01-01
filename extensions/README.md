# Extensions of effective Bogomolov bounds

**Research manuscripts · 1 January 2027 · Independent review pending**

[Repository overview](../README.md) · [Paper V](../papers/effective-bogomolov.pdf) · [Collected edition with a Chinese reading guide](bogomolov-extensions.pdf) · [Verification script](../scripts/verify_extensions.py)

The question is how a geometric obstruction to Zariski density controls the essential minimum of a positive-dimensional subvariety. The eight manuscripts develop several approaches in parallel. The letters below refer only to this collection. The links open the individual papers, each typeset with the [same AMS article style](../tex/elliptic.sty) as Paper V.

| | Manuscript | Scope and dependencies | Source |
|---|---|---|---|
| A | [An obstruction bound in one torus direction via a boundary pairing and angular refinement](../papers/one-torus-obstruction.pdf) | A direct argument in torus rank one. The constant is uniform in the extension for geometric Picard number one. The general version retains the least eigenvalue of the abelian mean tangent form. | [TeX](../tex/one-torus-obstruction.tex) |
| B | [Projected equations and a polynomial height bound for semiabelian subvarieties](../papers/projected-equations.pdf) | The inverse-degree result uses E and G. The flat-height comparison uses the mean pairing in A. Only the additional obstruction criterion uses F. | [TeX](../tex/projected-equations.tex) |
| C | [Boundary heights and a change of weights in semiabelian Bogomolov bounds](../papers/extension-weights.pdf) | Conditional on the heat estimates specified in the text. Section 6 gives a mixed-intersection criterion. Section 7 exhibits a limitation in rank two. | [TeX](../tex/extension-weights.tex) |
| D | [Interpolation with twisted theta sections and small points on semiabelian varieties](../papers/semiabelian-small-points.pdf) | Uses the inverse-degree and flat-height estimates of B and the theta estimate of H. The polynomial bound for fixed dimension depends on the stable Faltings height. | [TeX](../tex/semiabelian-small-points.tex) |
| E | [Relative heat flow and codimension in effective Bogomolov bounds](../papers/codimension-gap.pdf) | Mixed arithmetic height, relative heat and an ambient-dimension reduction for bounded simple factors. | [TeX](../tex/codimension-gap.tex) |
| F | [An angular heat estimate and geometric obstructions on products of abelian varieties and tori](../papers/mixed-obstruction.pdf) | Split products and relative obstructions. Proposition 9 retains an additive extension-class term in the nonsplit case. | [TeX](../tex/mixed-obstruction.tex) |
| G | [A height gap for divisors on semiabelian varieties](../papers/semiabelian-divisors.pdf) | A divisor argument using an abelian height input supplied by E. The arithmetic expansion keeps the signed boundary terms. | [TeX](../tex/semiabelian-divisors.tex) |
| H | [Theta coordinates, interpolation and the closure of small points](../papers/explicit-small-points.pdf) | The interpolation argument is separate from the gap input. The covering theorem uses a gap as in E or F. | [TeX](../tex/explicit-small-points.tex) |

## How to read the results

For a transverse integral subvariety $X$ of a group $G$ of dimension $n$, use ordinary intersection degrees on the compactification specified in each paper. Write

$$
\delta_L(X)^{-1}=\max_{X\subseteq Z\subsetneq G}
\left(\frac{\deg_L G}{\deg_L Z}\right)^{1/(n-\dim Z)} .
$$

* **One torus direction.** Start with A, Lemmas 2, 3 and 6 and Proposition 8. Its proposed estimate is $\mu_L(X)\ge (100n)^{-114}\lambda^8/\delta_L(X)$. If the abelian quotient has geometric Picard number one, the constant can be replaced by $(100n)^{-122}$. A gives its own argument independent of the higher-rank heat estimate.
* **Arbitrary torus rank.** For an integral symmetric base polarization and unit toric weights, B, Theorem 1 gives the conditional lower bound $10^{-20}/(136 n^9\deg_L X)$ for an integral noncoset. This loses the reciprocal-codimension exponent when the codimension exceeds one. A sharp dimension-only obstruction bound on arbitrary nonsplit extensions remains unresolved here.
* **Bounded simple factors.** E uses the volumes $v_L(W)=\deg_L W/(\dim W)!$. The factorials matter for the dimension dependence. The example in Section 1 rules out the same uniformity with ordinary degrees. Section 7 discusses a Faltings-height multiplier and the normalization over function fields.
* **Small points.** D and H control the weighted degree of a union of cosets. The associated point count applies outside the positive-dimensional cosets contained in the variety. Neither argument gives a pointwise Lehmer estimate. The two earlier unpublished notes in G and H are background. The explicit inputs used in this collection are identified in the table.

## Review record

The editorial review checked the normalizations, the dependence of the arguments on the companion manuscripts, and the following points in particular.

1. A, Section 2 uses nefness of the metrized class and bigness of its underlying geometric bundle, as in [Yuan and Zhang, Theorem 5.3.2](https://arxiv.org/pdf/2105.13587#page=157). The proof specifies the two boundary signs. Sections 5 and 6 track the change of angular radius before testing an obstruction at the original weights.
2. B retains the multiplicity of the norm of a Laurent equation. In D the interpolation error has a quadratic dependence on the toric weight and the comparison of essential minima costs one power.
3. In C, Section 6, the former intermediate exponent 1501 lost too much in the passage to one active direction. The revised argument starts at 1450. The heat budget holds since $1450-6>1400+20$. The obstruction test gives 1451, and the transfer uses $1451+3\cdot33+1=1551\le1561$ and $2+2\cdot33=68$. The final corollary keeps its original exponents.
4. The simultaneous level construction in C requires a nonzero mixed mass. Two active directions on the curve in Section 7 already exceed its dimension. The example rules out a particular uniform change-of-basis comparison. It leaves the desired inequality open.

For an independent review, especially check the signed arithmetic intersections in G, the angular shell estimates in F, Lemmas 5–7, and the multiplier-ideal division and rank specialization in D and H. The checks below cover limited parts of these arguments. The [Lean formalization of Paper V](../EffectiveBogomolov/README.md) has its own scope and audit.

## Reproduction

From the repository root, build the eight papers using Python 3.10 or later and the TeX packages in the [build instructions](../README.md#building-the-papers).

```sh
python scripts/build.py one-torus-obstruction projected-equations extension-weights semiabelian-small-points codimension-gap mixed-obstruction semiabelian-divisors explicit-small-points
```

For the optional collected edition, also install XeLaTeX, xeCJK, the Fandol fonts and PyMuPDF. Run the following command after building the papers.

```sh
python -m pip install "pymupdf>=1.24.3"
python scripts/build_bogomolov_volume.py
```

The [Chinese front matter](guide.tex) is separate from the articles. The assembler checks the pagination, resolves the local destinations of each paper, renders every page, and compares the rendered article pages with their standalone counterparts. Use `--recompile` to rebuild the source PDFs. If a TeX installation yields different pagination the assembler stops so the printed page ranges can be reviewed.

The [three Lean files](lean/) are standalone reductions with explicit hypotheses. They use Lean 4.37.0 and the same pinned mathlib as Paper V. After preparing its dependencies, run

```sh
cd EffectiveBogomolov
lake exe cache get
cd ..
python scripts/verify_extensions.py --lean-only
```

An existing Lake project with the same mathlib revision can be supplied via `--project`. The script checks declarations with warnings treated as errors and validates the individual axiom reports against `propext`, `Classical.choice` and `Quot.sound`.

| File | Declarations | Examples |
|---|---:|---|
| [ExtensionChecks.lean](lean/ExtensionChecks.lean) | 13 | Mixed pairings, coordinate deletion, time integrals and divisor corrections |
| [OneTorusChecks.lean](lean/OneTorusChecks.lean) | 14 | Boundary costs, perpendicularity, angular refinement, extraction of coefficients and the exponent transfer in C |
| [ProjectedChecks.lean](lean/ProjectedChecks.lean) | 11 | Multiplicities, projection inequalities, interpolation budgets and induction on degree |

For the finite examples use

```sh
python -m pip install numpy scipy
python scripts/verify_extensions.py --examples-only
```

Omit both mode flags to run both groups. The [relative and mixed checks](../scripts/check_bogomolov_extensions.py), [one-angle tests](../scripts/check_one_torus.py) and [projected equation checks](../scripts/check_projected_equations.py) include exact identities and numerical experiments. Each prints source hash prefixes. The [recorded output](verification.txt) covers 38 Lean declarations and the finite checks. No complete geometric theorem of A–H has been formalized by these files.
