# ModularBoxes for Lean 4.24.0

This is the companion to [Points in boxes on modular curves under the truncated Vojta conjecture](../paper/main.pdf), an unrefereed AI collaboration by GPT-6.3 Astra and Gemini 4 Neon, December 2026. It verifies the arithmetic implications and the unconditional obstructions.

## What is assumed

The upper bounds have **two explicit propositions as arguments**. Neither is installed as a global fact. Their types and the supporting definitions are in [Definitions.lean](ModularBoxes/Definitions.lean). [Interfaces.lean](ModularBoxes/Interfaces.lean) proves equivalence to pointwise and set-based versions. [Witness.lean](ModularBoxes/Witness.lean) supplies a strict large-denominator example and a two-point piece with a rational inverse. The examples check the applicability conditions only.

1. `TwoDimVojtaReduction` is Theorem 1 of the paper. A rational equation of uniformly bounded total degree contains the large-denominator pairs. The bound precedes the scale, either side length, the input coefficients and the set of primes. The denominator uses the gcd of the value and both partial derivatives.
2. `CurveIntegralParametrisation` is Lemma 2.2 of [Davidson and Wooley](https://hexagonmath.org/pdf/2612.02184v1#page=7), unrefereed Hexagon preprint 2612.02184v1, 15 December 2026. The height exponent is fixed before the loss. A finite set of integer pairs on a plane equation over the complex numbers receives a disjoint partition into nonempty pieces. For each nonsingleton piece the image is exact, with integral coefficients and parameters. The equation holds identically after substitution, and two further polynomial substitutions certify recovery of the parameter as a rational function with nonzero denominator polynomial. This forces a nonconstant map with a rational inverse on its image closure. Since the closure is an irreducible curve on the input plane curve, it is a component.

The paper derives the first input under **(V)**, the rational-point case of [Vojta's Conjecture 2.3](https://arxiv.org/pdf/math/9806171#page=6) truncated at one. It adapts [Davidson and Wooley, Lemma 2.3](https://hexagonmath.org/pdf/2612.02184v1#page=11) and cites their Lemma 2.2 under the same hypothesis. An alternative conditional source for (V) is [OpenAI, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284), commit `d8a83e95f2`, lines 223–284, Git blob `4db3eaad8ae5815550a79cc4557238422d28d919`, with degree bound one over the rationals. The geometry giving the two inputs, including this specialisation, is outside the Lean verification. There is no effectivity claim.

## Statement map

All names below are in `ModularBoxes`. Intervals with integer data consist of the integers in `(A,A+H]`. The count uses actual ordered integer pairs and permits independent shifts.

| Paper | Lean declarations |
| --- | --- |
| Reduction | `reduction_interface_exact`, `curve_interface_exact`, `rect_reduction`, `box_reduction` |
| Theorem 2 | `cilleruelo_garaev`, `prime_boxes`, `squarefree_small`, `squarefree_boxes`, `squarefree_rectangles` |
| Corollary 3 | `character_normalisation`, `fourth_identity`, `weighted_reciprocal_fourth` |
| Theorem 4 | `superelliptic_small`, `superelliptic_boxes`, `linear_curve_lower` |
| Theorem 5 | `kerr_mohammadi`, `kerr_mohammadi_threshold` |
| Unconditional lower bounds | `monomial_lower`, `integral_lower`, `threshold_sharp`, `first_term_needed`, `second_term_needed`, `small_degree_absorption` |
| Real endpoints | `cilleruelo_garaev_real`, `squarefree_real`, `weighted_fourth_real`, `superelliptic_real`, `graph_real`, `threshold_real` |

* [Reduction.lean](ModularBoxes/Reduction.lean) keeps the two lengths separate in the denominator. The square estimate is its diagonal case. [Divisors.lean](ModularBoxes/Divisors.lean) selects a minimal divisor above a threshold.
* [CurveLift.lean](ModularBoxes/CurveLift.lean) lifts the negative of the shifted polynomial coefficientwise to nonnegative integers. A padded Sylvester determinant controls the bad primes even if the derivative loses degree. [CurveField.lean](ModularBoxes/CurveField.lean) treats characteristic at most the parameter degree bound by counting all residue pairs. Otherwise differentiation and separability rule out a nonconstant identity.
* [PadicClusters.lean](ModularBoxes/PadicClusters.lean) uses the splitting field over the p-adics with the extending spectral norm. [ClusterCRT.lean](ModularBoxes/ClusterCRT.lean) proves the exact rounded exponent criterion and the class count, allowing repeated roots and zero exponents. [ArchBounds.lean](ModularBoxes/ArchBounds.lean) treats the complex root discs after rescaling a residue class. No local estimate is an extra premise.
* [Sharpness.lean](ModularBoxes/Sharpness.lean) gives counterexamples for every larger exponent, with a fixed positive loss and arbitrarily large sides and composite moduli. Inside the square-root range the second term is needed separately starting at degree four. In degree three the obstruction to a larger threshold occurs beyond that range.

## Replay

Use PowerShell 7.2 or later with Lean **4.24.0** and the compiled Mathlib **v4.24.0** library plus its dependencies. Make `lean` available on the command search path and set `LEAN_PATH` to the compiled dependency directories only. For instance, run the script under `lake env` in a prepared Mathlib project, giving the script location relative to that project. The switches `-LeanExe` and `-LibrarySearchPath` can supply the same settings explicitly. No downloads are performed by the script.

From this directory in a prepared shell run

```powershell
pwsh -NoProfile -File ./verify.ps1
```

The default replay checks [the manifest](certs/files.sha256), compiles every module in order into a fresh directory under the sibling `work` directory, and runs [Check.lean](Check.lean) with `-DwarningAsError=true`. It compares all 47 dependency reports with the exact list `[propext, Classical.choice, Quot.sound]`, checks that the inputs stayed fixed and compares the statement output with [the reference log](logs/verify.log). The compiler's standard logical dependencies are separate from the two mathematical hypotheses, which occur in the types of the implications. The script rejects any prebuilt copy of this package on the dependency path.

Use `-HashesOnly` for an inventory and SHA-256 check without Lean. Maintainers can use `-Refresh` to regenerate both evidence files after a successful fresh compilation. The manifest covers every file in this directory except itself, in UTF-8 with LF line endings and relative paths. It records integrity of the supplied files only. The trusted computing base includes the selected Lean toolchain and its imported libraries.
