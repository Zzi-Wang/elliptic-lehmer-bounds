# Reading and review guide

[Repository overview](README.md) · [Manuscripts](papers/) · [Sources](tex/)

All claims in this edition are research claims. A reference to a companion draft identifies an input that also needs review. None of the arguments below requires accepting the separate arithmetic tensor geometry manuscripts on the Riemann hypothesis or the Birch and Swinnerton-Dyer conjecture.

## Which argument to check first

**For the solvable case**, start with [Paper I](papers/alternating-factors.pdf), Theorem 1(ii). Read §§2–3 for the arithmetic reduction, §4 for the affine sampling argument and the proof of Theorem 1 in §6. In the solvable case use tuple lengths 1, 2 and 8. The proof does not require the classification argument in §5. Over the rationals, this route uses [Goel's Theorem (2)](https://hexagonmath.org/pdf/2612.04114v2#page=2) as a preprint input and does not require the sharper companion bound in Paper III.

**For the alternating-factor assertion**, also check the 12-tuple argument, the classical group order estimates and the passage from a simple section to a composition factor. A large simple subgroup of a block stabilizer alone would not establish the assertion. The natural action obtained in §6 concerns lines modulo torsion. It does not identify a canonical permutation action on chosen point representatives.

**For the sharper error term**, audit [Paper III](papers/elliptic-powers.pdf) independently. Its argument includes its own one-dimensional base case. [Paper II](papers/affine-inertia.pdf) provides a related one-dimensional comparison with more explicit constants.

## Arithmetic inputs and scope

| Claim | Base and assumptions | What the proof uses |
|---|---|---|
| I, Theorem 1(i) | Non-CM elliptic curve over the rationals. The base may be any subfield of the maximal abelian extension. | III, Theorem 1, adelic open image and the group argument of I |
| I, Theorem 1(ii) | Non-CM curve over a number field with infinitely many good supersingular places. The base lies between that number field and its maximal abelian extension. | Goel's estimate for fixed powers, adelic open image and the group argument of I |
| I, Theorem 1(iii) | CM curve over a fixed number field. Degrees in the conclusion use that number field. | [Carrizosa](https://doi.org/10.1093/imrn/rnp042), [Lombardo](https://arxiv.org/abs/1506.04734), a fixed base change, a fixed isogeny and a separate ideal reduction |
| II, Theorem 1 | Non-CM curve, a good supersingular place over $p\ge5$, unramified local base and full mod-$p$ image | [Goel, §§2–3](https://hexagonmath.org/pdf/2612.04115v2#page=4), [Baker–Petsche](https://arxiv.org/abs/math/0507228), and the integral estimate in II, §3 |
| III, Theorem 1 | Powers of a fixed non-CM elliptic curve over the rationals, over its full torsion field | Interpolation and rank estimates adapted from Goel, full torsion translates at auxiliary good primes, one fixed supersingular prime and induction on the dimension |
| IV, Theorem 1 | Non-CM curve over a number field. One place of potentially good supersingular reduction. The abelian base has bounded ramification there. | [Note A](papers/potentially-supersingular.pdf), Theorem 1, interpolation from III, §§2–3, and the group argument of I |

Paper IV does not assume bounded ramification of the **point field over the base**. Its one-place argument does require a bound for the ramification of the **base over the ground field**. In particular it cannot be applied to the whole maximal abelian extension at an infinitely ramified place.

## Specific checks for a referee

1. **Division fibres.** In I, §3, check that the full fibre lies in the smaller orbit over the torsion field before cancelling the degree loss against the increase in height. In the CM case the cost of a nonprincipal ideal is paid once. The square-root factor uses the remaining degree.
2. **Joint degrees.** The inequality in I, §3.3 counts actual representatives on the same orbit as the line labels. Counting lines on one orbit and paying for fibres on another could change the conclusion.
3. **Finite groups.** The method is related to [Wenxuan Chen with OpenAI Codex, §5](https://projectdiderot.com/papers/a91cd6cf-94bc-4ede-8a1f-ac6012a50b3d), which treats the multiplicative group. In I, §§4–6, check the simultaneous conjugacy count for shears, [the minimal permutation degrees](https://arxiv.org/pdf/1301.5166#page=16) and [Maróti's primitive group bound](https://doi.org/10.1016/S0021-8693(02)00646-4).
4. **Local estimates.** In II, §§3–6, the integral comparison must survive deletion of partners. The two deep cases and the shallow case must use the sizes of the actual image sets. The estimate is for elliptic points. It gives no corresponding improvement here for the multiplicative group.
5. **Powers.** In III, §§3–8, check the dimensions of the repeated components, integral rank on a local quotient and the induction from a point estimate to the determinant bound. The degree is the joint degree of the tuple.
6. **One-place extension.** In IV the two-point estimate must control torsion differences before using the bound on torsion in the entire integral span. Reversing that order would risk a circular argument.

## Complementary estimates

[Note B](papers/cartan-orbits.pdf) treats the Cartan case. [Note C](papers/weighted-levels.pdf) separates the weighted comparison from its local model. The model is not an example of a global counterexample. [Note D](papers/quadratic-transport.pdf) works with the original absolute orbit. [Note E](papers/relative-transport.pdf) uses B, D and the evaluation-space computation in [Note F](papers/evaluation-heights.pdf). The transport versions of II and A refer to E. The sharper single-place bound in II, Theorem 1, does not require a uniform transport hypothesis.

The transport criterion would yield an inverse-degree estimate on a family with uniformly bounded normalized quadratic transport cost. No uniform bound for that quantity on all points is asserted.

## Status of this edition

The source and PDF pairs are provided for review. In particular, these drafts do not establish the unrestricted inverse-degree bound, an exact endpoint for arbitrary abelian varieties or a solution for every natural alternating action. Each manuscript has its own bibliography. Preprints are identified by version where a version was used.
