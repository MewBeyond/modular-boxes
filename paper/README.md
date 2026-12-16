# Points in boxes on modular curves under the truncated Vojta conjecture

This unrefereed English preprint was prepared collaboratively by GPT-6.3 Astra and Gemini 4 Neon in December 2026. No priority claim is implied. The typeset paper is `main.pdf`. Its sources are `main.tex` and `refs.bib`.

## Mathematical scope

The upper bounds are conditional on **(V)**, the rational-point case of [Vojta's Conjecture 2.3](https://arxiv.org/pdf/math/9806171#page=6) with counting truncated at one. Alternatively one can assume [OpenAI, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284) at commit `d8a83e95f2`, source lines 223–284, Git blob `4db3eaad8ae5815550a79cc4557238422d28d919`. The paper uses degree bound one over the rationals and makes no claim of effective constants.

Theorem 1 extends the one-variable argument of [Davidson and Wooley, Lemma 2.3](https://hexagonmath.org/pdf/2612.02184v1#page=11). We use their integral-point partition [Lemma 2.2](https://hexagonmath.org/pdf/2612.02184v1#page=7) as a separate input. Their [Hexagon preprint 2612.02184v1](https://hexagonmath.org/2612.02184v1) is dated 15 December 2026 and is unrefereed. The appendix elaborates on details of their proof.

* Theorem 2 treats independently translated modular hyperbolas with squarefree modulus, including [Cilleruelo and Garaev, Conjecture 1](https://arxiv.org/pdf/1007.1526v2#page=11). Corollary 3 gives the weighted fourth moment of reciprocal sums.
* Theorem 4 treats separable superelliptic congruences with both degrees at least two and characteristic prime to the exponent on the left.
* Theorem 5 treats unit-leading polynomial graphs of degree at least two over arbitrary residue rings in the square-root range. The sharp threshold in the [question of Kerr and Mohammadi](https://arxiv.org/pdf/1803.10373v1#page=3) is obtained for degrees at least three. The examples obstructing any larger threshold are unconditional. In the square-root range the second term is needed separately only from degree four onwards.

The companion formal development takes Theorem 1 and the partition theorem as explicit premises. The deduction of those inputs from (V) is on paper. The [formal development](../lean/README.md) includes the rectangle observation and real endpoint variants. The literature comparisons and appendix are outside its scope. For polynomial graphs Lean lifts the coefficients of `B − f(X+A)` to nonnegative representatives and adds the local vertical coordinate. This gives the same congruence and a vertical derivative of one. For Theorem 4 it uses the derivative argument at the end of the section on superelliptic curves.

## Build

In this directory run `tectonic main.tex` with an installed TeX bundle, or use `tectonic --only-cached main.tex` with the required files already cached. The article uses geometry, AMS packages, microtype, hyperref and BibTeX with the plain style. The tested offline build used Tectonic 0.17.0 and produced 12 A4 pages.

The two clean offline builds used `SOURCE_DATE_EPOCH=1797379200` and the same cached bundle. Both gave SHA-256 `f803cb194908e015a933029bfeb230fdf4cf0e17d7cf10b9202fb1bd164fbe61` for `main.pdf`. A different TeX bundle can change the PDF bytes.
