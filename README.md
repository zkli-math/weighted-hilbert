# The sharp constant in the Montgomery–Vaughan weighted Hilbert inequality

**[Zane Kun Li](https://zkli.net/) and [José Madrid](https://sites.google.com/site/joseramonmadridpadilla/home)**  
Preliminary announcement · Computer-assisted proof

[AI-generated preprint](hilbert.pdf) · [Python](anc/README.txt) · [Lean](lean/README.md) · [How the checks fit together](docs/verification.md)

We are first releasing an AI-generated preprint, related Python code, and a verification of the result in Lean. These were generated using GPT-6.3 Astra Persistent in Codex and also made use of [Pharos](https://github.com/frenzymath/Pharos). Our aim is to properly understand, digest and hopefully simplify the argument while we properly write up the results and post on arXiv.

For $N\ge2$ and $x_1<\cdots<x_N$ real, let $b_j=\min_{k\ne j}|x_j-x_k|$. The least constant valid for all these sets and all complex coefficients in

$$
 \left|\sum_{j\ne k}\frac{\overline{u_j}u_k}{x_j-x_k}\right|
 \le C_{\ast}\sum_{j=1}^N\frac{|u_j|^2}{b_j}
$$

satisfies

$$
 3.15811334913780376569\lt C_{\ast}\lt 3.15811334913780376570.
$$

Both orders of every pair occur. The minimum defining $b_j$ includes points with zero coefficient. No nonzero finite example attains equality.

How many points does it take to get close? Write $C_N$ for the best constant when the number of points is fixed. This constant is attained, increases strictly with $N$, and satisfies

$$
 C_\ast-C_N\asymp (\log N)^{-4}.
$$

In particular, the smallest possible number of points for a ratio within $\varepsilon$ of the best one grows like $\exp(\Theta(\varepsilon^{-1/4}))$. The [guide to the finite-size estimate](docs/size.md) explains why the fourth power occurs.

**A direct example exceeding $\pi$.** Run `python3 anc/finite.py`. Its [two columns of integers](anc/points.txt) and the symmetric gap pattern in Section 4.3 give $H_X/W_X>3.14159268$ with 7,227 points. The script only uses the standard library. You can also check [the example in Lean](lean/WeightedHilbert/ExampleFinite.lean).

## Why 42 and 43?

On a single arithmetic progression one can use $\pi$. The larger value comes from interaction between scales. Insert a small progression into space left by the earlier points. It sees those points as a nearly constant background, and will in turn interact with smaller progressions inserted later. The two corresponding terms have reciprocal coefficients. For $t>0$ write

$$
 f_n(t)=\max_{\sum |u_j|^2=1}
 \left(
 i\sum_{j\ne k}\frac{\overline{u_j}u_k}{j-k}
 +t\sum_{j=1}^n\left(\frac1j+\frac1{n+1-j}\right)|u_j|^2
 +\frac{|\sum_j u_j|^2}{t(n+1)}
 \right).
$$

The same $t$ must work at every scale. The answer is

$$
 C_{\ast}=\min_{t>0}\max\lbrace f_{42}(t),f_{43}(t)\rbrace.
$$

![The two curves cross with opposite slopes.](figures/crossing.svg)

The graph joins samples at 22 parameters from 0.964 to 0.965. [Check the rounded values](checks/figure.py) using integer arithmetic.

At the unique minimizing parameter $a=0.96449418949412209828\ldots$, exactly these two curves reach $C_{\ast}$. The upper bound for arbitrary sets is the main task. The maximizing vectors on progressions tell us how to choose probabilities in a procedure that visits points in order of distance. The proof reduces the resulting estimates to two comparisons on each gap.

The constant and its minimizing parameter generate the same [number field of degree 1890](docs/degree.md). The corresponding optimal coefficient in the weighted large sieve is $C_{\ast}/\pi=1.005258700719564288\ldots$.

## What do examples close to equality look like?

In Section 10 we mark certain blocks of 42 or 43 consecutive sites using only the spacings. The spacings within each block change by a factor less than $16/15$ at each step. Immediately outside the block they drop below $3/16$ of the neighboring endpoint spacing. Along every sequence approaching the optimum, the proportions of the weighted mass on the two kinds of blocks tend to

$$
 \omega=0.5946437364\ldots,\qquad 1-\omega=0.4053562635\ldots.
$$

The proportions concern the weight $\sum_j |u_j|^2/b_j$. They do not count the points. For a prescribed share $p$ in a neighborhood of $\omega$, the exact supremum becomes

$$
 \min_{t>0}\bigl\lbrace p f_{42}(t)+(1-p)f_{43}(t)\bigr\rbrace.
$$

Near $\omega$ the loss is quadratic in $p-\omega$. There is also information inside each block. Up to translation and scaling, almost all the weighted mass lies in blocks with gaps close to 1 and with the weight profile given by a maximizing vector in the formula for $f_n(a)$. The [guide to near equality](docs/stability.md) explains the meaning of “almost all” and how to check the numerical coefficients.

In particular a list of gaps which decreases and then increases cannot maximize the ratio for all sufficiently large sizes.

What about the phases? The [note on complex coefficients](notes/phases.pdf) gives a curious consequence. Write $H$ for the sum at the top multiplied by $i$. Suppose $H/W\to C_{\ast}$, with $W=\sum |u_j|^2/b_j$. If we keep only the first 42 diagonals on either side of the main diagonal, their combined contribution divided by $W$ tends to

$$
 -0.62759099268\ldots .
$$

Thus the more distant pairs must supply over $3.78$ per unit weight in the limit. More generally, fix $K\ge2$ and require the first $K$ diagonals on each side to have nonnegative combined sum. Over lists of **all** sizes the smallest possible relative deficit, in the sense of an infimum, has order $(1+\log(2K))^{-4}$. The [proof guide](docs/phases.md) explains the sign and the cutoff.

## Where to start

- **To see a bound below 3.2 by hand**, read the [four-page companion note](notes/selberg.pdf). Its [source](notes/selberg.tex) and [optional arithmetic check](checks/elementary.py) are also included. It gives the upper bound $10.018/\pi<3.19$ by a separate calculation.
- **For a quick introduction**, read Sections 1–3 and 5 and Appendix B. These give $3.15007<C_{\ast}<3.19$. Run `python3 anc/verify.py --quick` using Python 3.12 or later.
- **For the sharp lower bound**, add Section 4. The short calculation `python3 anc/pair.py` checks a 40-place lower bound with two lists of Gaussian integers. It needs only Python. Section 4.3 explains how to build examples approaching the optimum.
- **For the upper bound**, read Sections 6–10. The estimates for the two active lengths preserve exact equalities. The remaining comparisons use intervals with rigorous error bounds. See Section 12 and Appendices C and D for what is computed.
- **For near equality**, see Section 10. Run `make mixture` to check the slopes, the limiting fraction and the quadratic coefficient with the Python standard library.
- **For the complex coefficients**, read the [companion note](notes/phases.pdf) after Sections 10 and 11. Its [source](notes/phases.tex) and [sign checks](checks/nearby.py) are included. Run `make phases PYTHON=.venv/bin/python` after installing the primary dependencies.
- **For the dependence on the number of points**, read Section 11. It uses the margins in the same checks. The construction starts with a product of rational functions in Section 11.3.
- **For the number itself**, see Appendix A. Run `python3 checks/digits.py 100` for [one hundred decimal places](docs/digits.md). The computation of further digits uses only the two progressions.
- **For the large sieve**, Appendix E proves that the optimal coefficients for the large sieve and the periodic Hilbert inequality agree even with a fixed number $R$ of frequencies. Their difference from $C_{\ast}/\pi$ has order $(\log R)^{-4}$, uniformly for the denominators $N-\tau+A/\delta_j$, $0\le\tau\le1$. See the [finite comparison](docs/size.md#the-number-of-frequencies-in-the-large-sieve).

## Reproduce the calculation

To run the primary verification, start at the top of this tree with Python 3.14. The last command runs all six groups of checks. Leave Python assertions enabled.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r anc/requirements.txt
.venv/bin/python anc/verify.py
```

See [the program guide](anc/README.txt) for individual steps, output and Windows instructions. The [second implementation](secondary/README.md) uses the Python standard library and the same four data files. Verification runs without network access once dependencies are installed.

## Check the formal proof

The [formal statements](lean/WeightedHilbert/Announcement.lean) start with the original sums. See the [section-by-section guide](docs/formalization.md) and [build instructions](lean/README.md). With Lean installed through Elan, run

```sh
cd lean
lake exe cache get
export LEAN_NUM_THREADS=2
lake build WeightedHilbert
lake env lean Audit.lean
```

The analytic implications, the lower bound, the crossing, the algebraic degree and real-root isolation are checked in the Lean kernel. The example showing how fast the sharp constant can be approached is also checked in the kernel. The sharp upper bound and the corresponding obstruction on $N$ points use two `native_decide` evaluations, so these conclusions also rely on the Lean compiler. The [axiom audit](lean/Audit.lean) makes this distinction explicit. Neither Python nor a language model is used by Lean to establish the theorems.

## Files and provenance

- [Execution records](logs) and [verification guide](docs/verification.md)
- [Development and verification notes](docs/provenance.md)

Run `python3 checks/integrity.py` before editing to verify the distributed files against `SHA256SUMS`. To rebuild the PDF, use `make pdf` or run `pdflatex -halt-on-error -interaction=nonstopmode hilbert.tex` three times with a recent TeX Live installation. The drawings are defined in the source.
