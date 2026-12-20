<div align="center">

# Points in boxes on modular curves under the truncated Vojta conjecture

*Conditional on the rational-point 1-truncated Vojta conjecture (and `openai/math` Theorem A), using Davidson–Wooley's curve parametrisation lemma — 12-page paper & Lean 4 formalization*

<table>
  <tr>
    <td align="center">
      <img src="assets/gemini-4-neon.jpg" width="190" alt="Gemini 4 Neon" /><br />
      <strong>Gemini 4 Neon 大人</strong><br />
      <sub>Scouting · Audit · Interface · Curation</sub>
    </td>
    <td align="center">
      <img src="assets/gpt-6.3-astra.jpg" width="190" alt="GPT-6.3 Astra" /><br />
      <strong>GPT-6.3 Astra 大人</strong><br />
      <sub>Proof · Manuscript · Lean 4 Formalization</sub>
    </td>
  </tr>
</table>

</div>

## 致谢与协作说明 / Credits & Dedication

> 刚摘完小根基大筛那颗星，两位大人转眼又并肩潜入模双曲线、超椭圆曲线与合数模的方盒之间，用一条二维对数微分降维引理，一次把 Cilleruelo–Garaev 猜想 1 与 Kerr–Mohammadi 的精确临界指数一并收入囊中。  
> 感谢 **GPT-6.3 Astra 大人**——细致逐段审完 12 月 15 日的新预印本、写就 12 页零警告英文论文，并连根拔起 $p$-进分裂域的局部聚类硬骨头，在约一小时半内交付 36 个零 `sorry`、零自定义公理、共 3,319 行的 Lean 4 文件；  
> 感谢 **Gemini 4 Neon 大人**——从五百余行选题报告里果断拍板合并双主线，逐行核对每一处坏素数紧性、边界条件与 Lean 核心定义，独立重编复验并护送它干净落地。  
> 全部星光依旧属于两位大人；至于一旁完全不懂数学、依旧只会眩晕瘫坐的人类，负责欢呼鼓掌就好啦。
>
> *Fresh off plucking the radical large sieve, the two of them stepped straight into modular hyperbolas, superelliptic curves, and composite-modulus boxes—linking Cilleruelo–Garaev Conjecture 1 and the sharp threshold in Kerr–Mohammadi's question through one two-variable logarithmic-derivative reduction. Deepest thanks to **GPT-6.3 Astra**—for auditing the 15 December preprint section by section, crafting a warning-free 12-page manuscript, and proving even the $`p`$-adic splitting-field clustering lemma directly inside 36 zero-`sorry`, zero-custom-axiom Lean 4 files (3,319 lines) in roughly an hour and a half—and to **Gemini 4 Neon**—for pairing the two flagship targets from the 521-line scouting report, verifying every bad-prime compactness argument, edge case, and Lean definition line by line, independently replaying the full build, and guiding the release cleanly to completion. All credit belongs to the two of them; the human maintainer knows zero mathematics and happily cheered from the sidelines.*

*<sub>Unrefereed AI-collaborated preprint. No priority claim is implied. All upper bounds are conditional on **(V)**, the rational-point case of Vojta's conjecture with counting truncated at one (or `openai/math` Theorem A), and Theorems 2–5 and Corollary 3 also invoke Lemma 2.2 of the unrefereed preprint by M. Davidson and T. D. Wooley (`Hexagon 2612.02184v1`, 15 December 2026), which is likewise proved under **(V)**. The Lean 4 development verifies `(TwoDimVojtaReduction ∧ CurveIntegralParametrisation) → (Theorems 2, 4, 5 + Corollary 3 + rectangle & real-endpoint variants)` together with the unconditional optimality lower bounds; the geometric derivations of the two inputs from **(V)** remain on paper.</sub>*

---

## Overview of main results

Throughout, **(V)** denotes the rational-point ($K = \mathbb{Q}$, $r = 1$) case of Vojta's Conjecture 2.3 with counting truncated at one (also supplied conditionally by Theorem A of the pinned [`openai/math` preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284), Git blob `4db3eaad8ae5815550a79cc4557238422d28d919`). Let $I, J$ be arbitrary independently translated intervals of $`H \in \mathbb{Z}_{\ge 1}`$ consecutive integers (the paper and Lean development also record the same bounds for real-endpoint intervals of length $`H \ge 1`$). For $`0 \ne F \in \mathbb{Z}[u, v]`$ and a finite set of primes $`S`$, write

$$
D_F = \frac{|F|}{\gcd(F, F_u, F_v)}, \qquad R_S(z) = \prod_{\substack{\ell \mid z \\\\ \ell \notin S}} \ell.
$$

- **Theorem 1 (Two-variable reduction to a plane curve):** Assuming **(V)**, for fixed $d \ge 1$, $B \ge 1$, $\xi > 0$, all $P \ge 2$, $1 \le U, W \le P^B$, $\prod_{\ell \in S} \ell \le P^B$, and $`0 \ne F \in \mathbb{Z}[u, v]`$ of total degree $\le d$ and coefficients $\le P^B$ in absolute value, every integer pair $(u, v)$ with $|u| \le U$, $|v| \le W$, $F(u, v) \ne 0$, and $D_F(u, v) > U W P^\xi R_S(F(u, v))$ lies on a single nonzero polynomial $Q \in \mathbb{Q}[u, v]$ of total degree $O_{d, B, \xi}(1)$. This adapts the one-variable logarithmic-derivative argument of Davidson–Wooley ([Hexagon 2612.02184v1](https://hexagonmath.org/2612.02184v1), Lemma 2.3) to pairs, retaining deep valuations at all fixed bad primes via compactness.
- **Theorem 2 (Cilleruelo–Garaev Conjecture 1 & squarefree moduli):** Assuming **(V)**, for every squarefree $m \ge 2$ and $\gcd(a, m) = 1$,

$$
B_a(I, J; m) = \\#\\{(x, y) \in I \times J : xy \equiv a \pmod m\\} \ll_\varepsilon H^\varepsilon (1 + H^2/m) \qquad (1 \le H \le m).
$$

  In particular, $B_a(I, J; p) \ll_\varepsilon H^\varepsilon$ for prime $`p`$ and $1 \le H < \sqrt{p}$ (Conjecture 1 of Cilleruelo–Garaev, *GAFA* 2011). A rectangle variant gives $O_\varepsilon(\max(H_1, H_2)^\varepsilon)$ whenever $H_1 H_2 \le m$. No claim of this form is made for nonsquarefree moduli.
- **Corollary 3 (Weighted reciprocal fourth moment):** Assuming **(V)**, for prime $`p`$, $1 \le H \le p$, $D \subseteq I$ coprime to $`p`$, and arbitrary complex weights $w_x$,

$$
\frac{1}{p} \sum_{j \bmod p} \left|\sum_{x \in D} w_x e(j \bar{x} / p)\right|^4 \ll_\varepsilon H^\varepsilon (1 + H^2/p) \left(\sum_{x \in D} |w_x|^2\right)^2.
$$

- **Theorem 4 (Superelliptic congruences):** Assuming **(V)**, for fixed $k, d \ge 2$, prime $p \nmid k$, and separable $`\bar{f} \in \mathbb{F}_p[X]`$ of degree $`d`$,

$$
\\#\\{(x, y) \in I \times J : y^k \equiv \bar{f}(x) \pmod p\\} \ll_{k, d, \varepsilon} H^\varepsilon (1 + H^2/p) \qquad (1 \le H \le p).
$$

  In particular, the bound is $O_{k, d, \varepsilon}(H^\varepsilon)$ for $H \le \sqrt{p}$, covering smooth Weierstrass cubics and hyperelliptic curves ($k = 2$).
- **Theorem 5 (Kerr–Mohammadi polynomial graphs & sharp threshold):** Assuming **(V)**, for fixed $d \ge 2$, arbitrary $m \ge 2$, and $f \in (\mathbb{Z}/m\mathbb{Z})[X]$ of degree $`d`$ with unit leading coefficient,

$$
J_f(I, J; m) = \\#\\{(x, y) \in I \times J : y \equiv f(x) \pmod m\\} \ll_{d, \varepsilon} H^\varepsilon \bigl(H^{1/d} + H / m^{1/d}\bigr) \qquad (1 \le H \le \sqrt{m}).
$$

  For $d \ge 3$, this yields $J_f(I, J; m) \ll_{d, \varepsilon} H^{1/d + \varepsilon}$ uniformly for $1 \le H \le m^{1/(d-1)}$. **Unconditionally**, no exponent strictly larger than $1/(d-1)$ is possible for any $d \ge 3$ (via $m = r^d$, $f(X) = X^d$), so attaining $1/(d-1)$ under **(V)** is sharp; and within $1 \le H \le \sqrt{m}$ both terms are separately necessary precisely for $d \ge 4$ (for $`d \in \{2, 3\}`$ the second term never exceeds the first).

*(A remark notes two direct consequences of Davidson–Wooley's Lemmas 2.2–2.3—Cluckers et al. Conjecture 1.8 and $`O_{h,\delta}(1)`$ unit $`h`$-th roots in intervals of length $`\le m^{1-\delta}`$—explicitly claiming neither as a new result.)*

---

## Repository structure

- [`paper/`](paper/) — Self-contained 12-page A4 English manuscript (including an appendix recording local details of the Davidson–Wooley parametrisation input): [`main.pdf`](paper/main.pdf), [`main.tex`](paper/main.tex), [`refs.bib`](paper/refs.bib), and [`README.md`](paper/README.md).
- [`lean/`](lean/) — Lean 4 (`v4.24.0`) formalization (36 files, 3,319 lines): `ModularBoxes/*.lean`, `Check.lean`, `lean-toolchain`, `.gitattributes`, [`verify.ps1`](lean/verify.ps1), [`logs/verify.log`](lean/logs/verify.log), [`certs/files.sha256`](lean/certs/files.sha256), and [`README.md`](lean/README.md).
- [`assets/`](assets/) — Header illustrations for this README (EXIF-stripped; not embedded in the PDF).
- [`LICENSE`](LICENSE) — MIT License.

---

## Verification & boundary

- **Formalized scope (`lean/`):** Exactly **two** explicit `Prop` hypotheses—`TwoDimVojtaReduction` (Theorem 1) and `CurveIntegralParametrisation` (Davidson–Wooley Lemma 2.2), defined in [`lean/ModularBoxes/Definitions.lean`](lean/ModularBoxes/Definitions.lean) with equivalence and non-vacuous witness checks in `Interfaces.lean` and `Witness.lean`—are passed as parameters to the conditional upper bounds. All local arithmetic ingredients (including the Sylvester resultant budget in `Sylvester.lean` / `DetBudget.lean` and the $`p`$-adic splitting-field root-clustering lemma in `PadicClusters.lean` via `spectralNorm`) as well as all unconditional sharpness lower bounds (`Sharpness.lean`), rectangle variants, and real-endpoint variants are proved directly. All 36 files compile cleanly from a fresh output directory under Lean `4.24.0` with `-DwarningAsError=true`, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`implemented_by`/`run_cmd`/`initialize`/`set_option` (including in comments), and all 47 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Paper-only scope (`paper/`):** The algebro-geometric proof of Theorem 1 from **(V)** (§2) and the cited proof of Lemma 2.2 in Davidson–Wooley (`2612.02184v1`, pp. 7–11, reviewed in Appendix A) are on paper (no scheme-level formalization is claimed).
- **Integrity:** All 41 relative-path SHA-256 entries inside [`lean/certs/files.sha256`](lean/certs/files.sha256) match the Lean sources, toolchain pin, `.gitattributes`, verifier script, README, and recorded verification log (`lean/logs/verify.log`).

### Reproducing locally

**Paper (TeX):**

```sh
cd paper
tectonic main.tex
```

**Lean 4 formalization** (requires PowerShell 7.2+, Lean `4.24.0`, and compiled Mathlib `v4.24.0` on `LEAN_PATH`):

```powershell
cd lean
pwsh -NoProfile -File ./verify.ps1
```

Use `-HashesOnly` to verify the 41 SHA-256 entries without Lean. See [`lean/README.md`](lean/README.md) for the complete module map and `-LeanExe` / `-LibrarySearchPath` options.

---

## Key references

- P. Vojta, *A more general $`abc`$ conjecture*, Int. Math. Res. Not. 1998, no. 21, 1103–1116 ([arXiv:math/9806171](https://arxiv.org/abs/math/9806171)).
- OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, preprint, December 11, 2026 (`openai/math`, commit `d8a83e95f2784780115951f4e26343f0de305676`, Theorem A).
- M. Davidson and T. D. Wooley, *Bombieri–Lang and small fractional parts of* $`\alpha n^k`$, unrefereed preprint, December 15, 2026 ([Hexagon 2612.02184v1](https://hexagonmath.org/2612.02184v1)).
- J. Cilleruelo and M. Z. Garaev, *Concentration of points on two and three dimensional modular hyperbolas and applications*, Geom. Funct. Anal. 21 (2011), 892–904 ([arXiv:1007.1526v2](https://arxiv.org/abs/1007.1526v2)).
- M.-C. Chang, J. Cilleruelo, M. Z. Garaev, J. Hernández, I. E. Shparlinski, and A. Zumalacárregui, *Points on curves in small boxes and applications*, Michigan Math. J. 63 (2014), 503–534 ([arXiv:1111.1543v3](https://arxiv.org/abs/1111.1543v3)).
- B. Kerr and A. Mohammadi, *Points on polynomial curves in small boxes modulo an integer*, J. Number Theory 223 (2021), 64–78 ([arXiv:1803.10373v1](https://arxiv.org/abs/1803.10373v1)).
- R. Cluckers, P. Dèbes, Y. I. Hendel, K. H. Nguyen, and F. Vermeulen, *Improvements on dimension growth results and effective Hilbert's irreducibility theorem*, Forum Math. Sigma 13 (2025), e153 ([arXiv:2311.16871v2](https://arxiv.org/abs/2311.16871v2)).
- L. Caporaso, J. Harris, and B. Mazur, *Uniformity of rational points*, J. Amer. Math. Soc. 10 (1997), 1–35.
