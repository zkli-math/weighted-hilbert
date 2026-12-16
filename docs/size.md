# How many points are needed?

[Preprint, Section 11](../hilbert.pdf) · [Formal statement](../lean/WeightedHilbert/Announcement.lean) · [Near equality](stability.md)

Write $C_N$ for the supremum of $|H_X(u)|/W_X(u)$ over strictly increasing lists of exactly $N$ points with nonzero coefficient vector. The spacings in the denominator use **all** the points. Theorem 11.1 gives positive absolute constants $c,C$ such that, for $N\ge 2$,

$$
 \frac{c}{(\log N)^4}\le C_\ast-C_N\le \frac{C}{(\log N)^4}.
$$

The constants in this proof are large. The result explains the asymptotic order. For a small explicit example above $\pi$ the [7,227-point calculation](../anc/finite.py) is more useful.

## A maximum at fixed size

Attainment at fixed size is mentioned in [Rodgers, Remark 2.3](https://arxiv.org/pdf/2608.12315v1#page=5). The short induction at the beginning of Section 11 gives a maximum for every $N$ and strict increase from one size to the next. [FiniteAdd](../lean/WeightedHilbert/FiniteAdd.lean) uses a new point of very small mass. [FiniteSplit](../lean/WeightedHilbert/FiniteSplit.lean) bounds the sums inside two disjoint pieces of the list. [FiniteReach](../lean/WeightedHilbert/FiniteReach.lean) and [FiniteCompact](../lean/WeightedHilbert/FiniteCompact.lean) keep one spacing normalized to 1 and bound all the others away from zero. [FiniteMaximum](../lean/WeightedHilbert/FiniteMaximum.lean) puts the steps together.

Every maximizing vector at a fixed size is nonzero at every site. At least one maximizing set can be chosen with each gap equal to the larger of the two incident spacings. The proof makes no uniqueness assertion about this set. All these conclusions are independent of the two long numerical calculations.

## Why an exponent of four?

Two progressions a distance $D$ apart make contributions of order $D^{-2}$ to one another's exterior density, in units where the spacings are 1. The main term accounts for the interaction with a constant background. In the construction, reflection makes the first correction to the logarithmic derivative purely imaginary, so the first error in the real part has order $D^{-4}$. The upper bound measures the unavoidable loss in the corresponding comparison.

The proof splits at [Rate.lean](../lean/WeightedHilbert/Rate.lean). Everything below it can be built without using the compiler to evaluate the two long tests. The upper bound for $C_N$ at that stage takes the two tests as hypotheses. The lower bound for $C_N$ has no such hypotheses.

## An obstruction for small configurations

1. **Compression.** [RateTravelBlocks](../lean/WeightedHilbert/RateTravelBlocks.lean) proves the block sum of Section 11.1 after all gaps have been shortened. Equivalently for our counting argument, keep only interactions at index differences at least 43 and count an individual receiver at each marked point. [RateTravel](../lean/WeightedHilbert/RateTravel.lean) proves this version. It uses the same margin in the small-argument comparison from Appendix C.
2. **Probability.** [RateWindow](../lean/WeightedHilbert/RateWindow.lean) allows a few more sites in the comparison than the paper. It looks at indices differing by at most 42 from the one being tested, at most 85 points in all. It keeps those in marked blocks for which the smaller charge was unavailable. The others already have a saving in the proof of the upper bound. On a short interval beside the given point, the passing exponents retained in this way are at most 100. [RateEntropy](../lean/WeightedHilbert/RateEntropy.lean) uses the resulting lower bound $\exp(-8500)$ for the probability of passing them all. This accounts for some very small absolute constants.
3. **Inversion.** In [RateImage](../lean/WeightedHilbert/RateImage.lean) the old observer $y_k$ is fixed. The other points go to $z_i=b_k/(y_i-y_k)$ in $[-1,1]$. Write $p_i=R b_i b_k/|y_i-y_k|^2$ for the contribution multiplied by $R$. For the remaining terms, $0<p_i\le 1$ and $|z_i-z_j|^2\ge p_i p_j$ whenever the indices differ by at least 43. At level $s<p_i\le 2s$ sort the points into intervals of length $s$ and record the index modulo 43. There is at most one of each residue per interval. Thus the sum of $p_i$ over this level is bounded. [RatePacking](../lean/WeightedHilbert/RatePacking.lean) makes this precise and stops at $1/N$.
4. **Absorption.** The resulting total is bounded by a constant times $(\log N)/R$ times the total weight, plus a constant times $R^4$ times the deficit. Take $R$ a sufficiently large multiple of $\log N$. [RateUpper](../lean/WeightedHilbert/RateUpper.lean) proves the bound uniformly with at most $N$ sites.

## Construction of near-extremizers

1. **Product.** [RateProduct](../lean/WeightedHilbert/RateProduct.lean) puts copies of a rational function on separated progressions. The coefficient of $1/z$ at infinity adds under multiplication, and the logarithmic derivatives from all the other factors add in the expansion at each pole. The real part of that sum supplies the correction for the exterior density. Only the two crossing profiles in [RateProfiles](../lean/WeightedHilbert/RateProfiles.lean) are needed.
2. **Density.** [RatePlace](../lean/WeightedHilbert/RatePlace.lean) uses exactly $2^{8k-j}$ copies at spacing $2^j$, for $0\le j\le k$ and $R=2^k$. Each level supplies the same total spacing. Together they give a factor of order $\log R$ in the amount of weight which can be placed per unit length. The placement, the two signs of the change in exterior density, and the truncation estimates are assembled in [RatePacket](../lean/WeightedHilbert/RatePacket.lean). See also [RatePacketFormulas](../lean/WeightedHilbert/RatePacketFormulas.lean).
3. **A round.** [RateInsert](../lean/WeightedHilbert/RateInsert.lean) uses the middle part of a subdivision of the exterior. The formal version only needs to capture a fixed fraction of its integral, and controls the relative change of the old density on each selected piece. Both this subdivision and the one in the preprint use at most a polynomial factor in $B=2^m$ more points per round.
4. **Schedule.** [RateSchedule](../lean/WeightedHilbert/RateSchedule.lean) first uses the 42-point configuration to increase the exterior integral and then uses the 43-point configuration to decrease it. At dyadic level $2^k$ the weight gained is $O(32^{k-m})$ times the final weight. The error per unit of added weight is $O(2^{-4k})$. Since $32>2^4$ the accumulated relative error is $O(2^{-4m})$. The number of rounds is $O(2^m/m)$ and each adds $O(m)$ to the logarithm of the number of points.
5. **Exact size.** [RateLower](../lean/WeightedHilbert/RateLower.lean) chooses the largest $2^m$ whose size bound fits inside $N$. [RateFinite](../lean/WeightedHilbert/RateFinite.lean) adds distant points with zero coefficients, sorts the sites, and passes from admissible radii to actual nearest spacings. This step can only improve the ratio.

To see the dependency check, run `lake env lean KernelAudit.lean` after building `WeightedHilbert.Core`, or `lake env lean Audit.lean` after building the [whole project](../lean/README.md). The relevant declarations are `Rate.examples`, `Rate.finite_lower`, `Rate.finite_upper_of_checks`, `Rate.rate_of_checks` and `Paper.rate`.

## The number of frequencies in the large sieve

Use $R$ to count the frequencies and $N$ to count the terms of the exponential sum. In Appendix E the coefficient $A_R(\tau)$ has to work for all $N$ in the denominator $N-\tau+A_R(\tau)/\delta_j$. The comparison with the real-line problem is finite. For every integer $m\ge1$,

$$
 \frac{C_R}{\pi}\le A_R(\tau)\le
 \biggl(\frac1\pi+\frac1m+\frac1{\sqrt m}\biggr)C_{mR}+\frac1m .
$$

This is [`Paper.finite_sieve`](../lean/WeightedHilbert/Announcement.lean). It also says that the same best coefficient works in the corresponding cosecant inequality, with the extra term $\tau\sum |u_j|^2$. No numerical estimates are needed to prove the comparison.

1. [CircleDual](../lean/WeightedHilbert/CircleDual.lean) converts the large sieve into a bound on a single endpoint of the geometric sum. To recover the endpoint from an exponential sum one perturbs the frequencies to arrange the terminal phases.
2. [CircleSum](../lean/WeightedHilbert/CircleSum.lean) repeats the vector $m$ times on $m$ equally spaced copies. The interaction between copies of a single point cancels the change in the mass term for $\tau=1$. The whole form is multiplied by $m^2$. Lean calls half of $Q$ the `remainder`.
3. [CircleProject](../lean/WeightedHilbert/CircleProject.lean) cuts the circle and projects to the line. [CircleAverage](../lean/WeightedHilbert/CircleAverage.lean) adds the costs over the copies, using the orthogonality identity proved in [CircleSquares](../lean/WeightedHilbert/CircleSquares.lean). [CircleBest](../lean/WeightedHilbert/CircleBest.lean) proves the other direction by shrinking the configuration into a short arc and proves that there is a least coefficient.
4. The proof of [`Paper.sieve_rate`](../lean/WeightedHilbert/Announcement.lean) takes $m=R^2$ for large $R$. The error is at most $8/R$ and the new size is $R^3$. Thus $C_\ast/\pi-A_R(\tau)$ has order $(\log R)^{-4}$, uniformly in $0\le\tau\le1$. For the remaining $R$, [CircleRate](../lean/WeightedHilbert/CircleRate.lean) takes $m=K^2$ with one sufficiently large $K$. Only the lower bound on the deficit uses the two compiled evaluations, through the real-line result.

[SieveTransfer](../lean/WeightedHilbert/SieveTransfer.lean) gives a different proof for the coefficient uniform in $R$, using the mean square of a Dirichlet polynomial over an interval.
