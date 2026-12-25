# The complex coefficients near equality

[Note](../notes/phases.pdf) · [LaTeX](../notes/phases.tex) · [Sign calculation](../checks/nearby.py) · [Results](../logs/nearby.txt) · [Preprint](../hilbert.pdf)

All results here concern the signed form $H=i\sum_{j\ne k}\overline{u_j}u_k/(x_j-x_k)$. Conjugating the coefficients reverses its sign. The deficit is $\Delta=C_\ast W-H$.

## The logarithm in the formula

The vector $v$ in Section 8 of the preprint maximizes a problem with a constant background. It predicts the **weights** in a typical marked block of an extremizing sequence. For the coefficients themselves a point in position $j$ of a block of length $n$ requires the phase factor

$$
 \exp\negthinspace\left(-ia\log\frac{j}{n+1-j}\right).
$$

The extra angle is the effect of other blocks. Its difference at two positions is, up to a factor, the integral of the difference of two simple poles over the complement of $[0,n+1]$. One can recognize this integral without first guessing a model for any of the other blocks.

Theorem 1.1 of the note bounds the sum of the squared errors by a constant times $\Delta$. Each block has its own arbitrary common phase. The theorem makes no prediction of a common phase across different blocks. It holds on the original configuration. The proof uses the estimate at the actual positions, even when a comparison in the main article has shortened the gaps.

![The first 42 angles increase before the correction and decrease after it.](../figures/angles.svg)

Use [angles.py](../checks/angles.py) with `--tex` or `--svg` to regenerate the coordinates used in the note or the drawing above. It encloses each displayed argument to the nearest $0.0001$ radian.

## A sign that can be tested

Take any nonzero vectors and sets with $H/W\to C_\ast$. For a fixed integer $K\ge1$ keep only pairs with $0<|j-k|\le K$. Their sum, including the factor $i$, divided by $W$ has a strictly negative limit. From $K=42$ onward this limit is independent of the fixed choice of $K$. The same conclusion at widths $K\ge42$ holds when $K$ varies with $(1+\log(2K))^4\Delta/W\to0$.

The program below checks the signs for all 861 pairs at length 42 and 903 at length 43 and bounds the normalized sums. It reuses the complex linear systems in the main program. First check the parameter enclosures by the [primary procedure](../anc/README.txt). Then run the following command from the root of the release with the same Python interpreter and assertions enabled.

```sh
.venv/bin/python checks/nearby.py
```

The phase theorem itself needs no additional numerical tests. For the last decimals in the sign calculation, Python uses complex balls. Lean uses repeated squaring with dyadic rectangles. The corresponding finite decisions reduce directly in the kernel.

## How wide must a nonnegative truncation be?

For every integer $K\ge2$ the infimum of the relative deficit among **all** nonzero lists of any length with $H_K\ge0$ has order

$$
 (1+\log(2K))^{-4}.
$$

This is Theorem 7.1. Even on much longer lists, it applies when the original indices, including all zero coefficients, are used to define $H_K$. It does not imply that $H_K$ increases with $K$. The proof in Section 7 starts with an estimate of the full form on small sets. It divides the list into consecutive groups of length $K$. When estimating the pairs between two neighboring groups, put real nonnegative coefficients on the left and purely imaginary coefficients with nonnegative imaginary parts on the right. Then all pairs between the groups have the same sign and all within-group terms vanish. This lets a full-form estimate handle a cutoff which does not use physical distance.

The last paragraph of the note gives another proof of the upper estimate on $C_N$ in the preprint. For $N\ge42$ it uses the bound $3.1581133$ on each isolated marked block and the preceding estimate between blocks at $K=N$. This argument uses only the weight estimates of the main article and does not require the theorem on phases.

## Lean statements

| Part of the note | Where to read the proof |
|---|---|
| Signed theorem | `Paper.phases` in [BearingAnnouncement](../lean/WeightedHilbert/BearingAnnouncement.lean), [error and model definitions](../lean/WeightedHilbert/BearingData.lean) |
| Relative phase integral | [Bearing](../lean/WeightedHilbert/Bearing.lean), [BearingArg](../lean/WeightedHilbert/BearingArg.lean) |
| Selection and changes of phase | [BearingPolar](../lean/WeightedHilbert/BearingPolar.lean) |
| Transfer from the shortened list | [BearingInter](../lean/WeightedHilbert/BearingInter.lean) |
| Local estimates for one and two sites | [BearingScalar](../lean/WeightedHilbert/BearingScalar.lean), [BearingMixed](../lean/WeightedHilbert/BearingMixed.lean) |
| Uncovered intervals, entropy and summation | [BearingFill](../lean/WeightedHilbert/BearingFill.lean), [BearingEntropy](../lean/WeightedHilbert/BearingEntropy.lean), [BearingReduced](../lean/WeightedHilbert/BearingReduced.lean), [BearingProof](../lean/WeightedHilbert/BearingProof.lean) |
| Nearby pairs | [Statement](../lean/WeightedHilbert/BearingBandAnnouncement.lean), [estimate](../lean/WeightedHilbert/BearingBandProof.lean), [limit](../lean/WeightedHilbert/BearingBandSequence.lean) |
| Model signs | [Intervals](../lean/WeightedHilbert/BearingBandBoxes.lean), [rotation](../lean/WeightedHilbert/BearingBandRotation.lean), [finite decisions](../lean/WeightedHilbert/BearingBandChecks.lean), [sign proof](../lean/WeightedHilbert/BearingBandSigns.lean) |
| The sharp logarithmic range | [Statements](../lean/WeightedHilbert/BearingLocalAnnouncement.lean), [prices](../lean/WeightedHilbert/BearingLocalPricesEstimate.lean), [windows](../lean/WeightedHilbert/BearingLocalWindows.lean), [selection](../lean/WeightedHilbert/BearingLocalSelect.lean), [scales](../lean/WeightedHilbert/BearingLocalChoose.lean), [packing](../lean/WeightedHilbert/BearingLocalLogs.lean), [limit](../lean/WeightedHilbert/BearingLocalLimit.lean), [sharpness](../lean/WeightedHilbert/BearingLocalSharp.lean) |
| Second upper bound at fixed size | [BearingLocalSimple](../lean/WeightedHilbert/BearingLocalSimple.lean) |

There are small differences in how the reductions are performed. In the note we round the moduli in the retained blocks. In Lean a block is discarded if its distortion exceeds $10^{-6}$, its weight vanishes, or one site carries less than a thousandth of the block weight. The cost of the discarded weight is controlled by the stability estimate in Section 10 of the preprint. The other blocks keep their coefficients. The resulting comparisons are uniform in the size of the configuration.

As in the preprint the estimates at the sharp constant use the two large evaluations described in [the trust statement](../lean/README.md#what-is-trusted). The proof of the relative phase identity is independent of both.
