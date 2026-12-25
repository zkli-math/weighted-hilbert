# From the preprint to Lean

[Build instructions](../lean/README.md) · [Formal statement](../lean/WeightedHilbert/Announcement.lean) · [Preprint](../hilbert.pdf) · [Computational checks](verification.md)

The [companion guide](phases.md) covers the phase estimate and truncations. The [theorem on coefficients](../lean/WeightedHilbert/BearingAnnouncement.lean) and the [theorems on nearby pairs](../lean/WeightedHilbert/BearingBandAnnouncement.lean) keep the sign of the form.

## Start with the quantifiers

In [Announcement](../lean/WeightedHilbert/Announcement.lean), `Paper.admissibleConstants` uses every strictly increasing map $x:\mathop{\mathrm{Fin}} n\to\mathbb R$, $n\ge2$, and every function $u:\mathop{\mathrm{Fin}} n\to\mathbb C$. The point numbered $j$ in the paper has index $j-1$ here. The sum is over both orders of each distinct pair. The factor $i$ in $H_X$ goes away upon taking the norm. The weight of a point is computed by deleting its own index from the full set of indices and taking the minimum of the remaining distances. This includes distances to points with zero coefficient.

The code uses two equivalent ways to state the inequality.

- `Inequality c` uses the increasing list above.
- `Works c` allows an arbitrary finite index type and a function giving the exact nearest spacing at each point.

[Statement](../lean/WeightedHilbert/Statement.lean) proves their equivalence. The more general notion `Admissible` permits *smaller* positive radii. This is useful when adding points. It increases the right side at a nonnegative constant. When a counterexample is constructed, the code returns to the actual nearest distances.

The number `answer` is defined solely from two finite maxima and an infimum. The code defines `Paper.Cstar` by taking the infimum over the constants in the original inequality. The identity `Paper.Cstar_eq` is a theorem. The separate theorem `Paper.maximum_attained` gives attainment in the definition of each $f_n$ for positive $n$.

## Proof map

The first column uses the numbering of the preprint. The links go to central files. Follow the imports to the more specialized lemmas.

| Part | Mathematical task | Entry points |
|---|---|---|
| §1 | Statement, normalization and finite strictness | [Statement](../lean/WeightedHilbert/Statement.lean), [Necessary](../lean/WeightedHilbert/Necessary.lean), [Sawtooth](../lean/WeightedHilbert/Sawtooth.lean), [Dirichlet](../lean/WeightedHilbert/Dirichlet.lean) |
| §2 | Maximizing the phases and evaluating the logarithmic integral | [Phase](../lean/WeightedHilbert/Phase.lean), [LogIntegral](../lean/WeightedHilbert/LogIntegral.lean), [PhaseLaws](../lean/WeightedHilbert/PhaseLaws.lean) |
| §3 | Exterior integral, background term and small copies | [Exterior](../lean/WeightedHilbert/Exterior.lean), [Insertion](../lean/WeightedHilbert/Insertion.lean), [Amplification](../lean/WeightedHilbert/Amplification.lean), [Necessary](../lean/WeightedHilbert/Necessary.lean) |
| §4 | Crossing, convexity and sharp lower bound | [Curve](../lean/WeightedHilbert/Curve.lean), [Crossing](../lean/WeightedHilbert/Crossing.lean), [Pencil](../lean/WeightedHilbert/Pencil.lean), [LowerBound](../lean/WeightedHilbert/LowerBound.lean) |
| §4.3 | Direct example on 7,227 points | [ExampleStatement](../lean/WeightedHilbert/ExampleStatement.lean), [ExampleAlgebra](../lean/WeightedHilbert/ExampleAlgebra.lean), [ExampleFinite](../lean/WeightedHilbert/ExampleFinite.lean) |
| §§4.2–4.4 | Two lists, examples at many scales and algebraicity | [PairMaximum](../lean/WeightedHilbert/PairMaximum.lean), [PairLower](../lean/WeightedHilbert/PairLower.lean), [Patterns](../lean/WeightedHilbert/Patterns.lean), [Algebraic](../lean/WeightedHilbert/Algebraic.lean) |
| §5 and Appendix B | The probability estimate and the short upper bound | [StoppingProbability](../lean/WeightedHilbert/StoppingProbability.lean), [StoppingBound](../lean/WeightedHilbert/StoppingBound.lean), [OneProfile](../lean/WeightedHilbert/OneProfile.lean), [Warmup](../lean/WeightedHilbert/Warmup.lean) |
| §6 | Compression and the two directions on each gap | [Compression](../lean/WeightedHilbert/Compression.lean), [StoppingFormula](../lean/WeightedHilbert/StoppingFormula.lean), [StoppingInduction](../lean/WeightedHilbert/StoppingInduction.lean) |
| §7 | Concatenation, including strings of unbounded length | [Strings](../lean/WeightedHilbert/Strings.lean), [StringsRepeat](../lean/WeightedHilbert/StringsRepeat.lean), [StringsAssignments](../lean/WeightedHilbert/StringsAssignments.lean) |
| §8 and Appendix C | Exact on the progression, bounds for the change | [RegularSystem](../lean/WeightedHilbert/RegularSystem.lean), [RegularExact](../lean/WeightedHilbert/RegularExact.lean), [RegularChanges](../lean/WeightedHilbert/RegularChanges.lean), [RegularEntrance](../lean/WeightedHilbert/RegularEntrance.lean), [RegularGridSweep](../lean/WeightedHilbert/RegularGridSweep.lean) |
| Appendix C.2 | Passing a whole progression and keeping the cubic saving | [ExteriorCost](../lean/WeightedHilbert/ExteriorCost.lean), [ExteriorProgression](../lean/WeightedHilbert/ExteriorProgression.lean), [ExteriorSound](../lean/WeightedHilbert/ExteriorSound.lean), [ExteriorBound](../lean/WeightedHilbert/ExteriorBound.lean) |
| §9 and Appendix D | The finite table and two gap comparisons | [TabCertificate](../lean/WeightedHilbert/TabCertificate.lean), [TabLayoutCheck](../lean/Arithmetic/TabLayoutCheck.lean), [TabIntegralTable](../lean/WeightedHilbert/TabIntegralTable.lean), [TabPolynomialSound](../lean/WeightedHilbert/TabPolynomialSound.lean) |
| §10.1 | Why the remaining lengths are strictly below the maximum | [Reserve](../lean/WeightedHilbert/Reserve.lean), [UpperReduction](../lean/WeightedHilbert/UpperReduction.lean) |
| §10.2 | Internal blocks and the limiting proportions | [Interior](../lean/WeightedHilbert/Interior.lean), [InteriorBound](../lean/WeightedHilbert/InteriorBound.lean), [OptimalVector](../lean/WeightedHilbert/OptimalVector.lean), [ActiveSlopes](../lean/WeightedHilbert/ActiveSlopes.lean), [SlopeBoxes](../lean/WeightedHilbert/SlopeBoxes.lean), [LimitingShare](../lean/WeightedHilbert/LimitingShare.lean) |
| §10.3 | Exact prescribed proportion near the limit | [FixedAverage](../lean/WeightedHilbert/FixedAverage.lean), [MarkedOrder](../lean/WeightedHilbert/MarkedOrder.lean), [BalancedPair](../lean/WeightedHilbert/BalancedPair.lean), [FixedLower](../lean/WeightedHilbert/FixedLower.lean), [FixedShare](../lean/WeightedHilbert/FixedShare.lean) |
| §10.3 | Sharp quadratic loss and uniform estimate | [CurveSlope](../lean/WeightedHilbert/CurveSlope.lean), [CurveBend](../lean/WeightedHilbert/CurveBend.lean), [Minimizer](../lean/WeightedHilbert/Minimizer.lean), [ShareLoss](../lean/WeightedHilbert/ShareLoss.lean), [ShareQuadratic](../lean/WeightedHilbert/ShareQuadratic.lean), [ShareCost](../lean/WeightedHilbert/ShareCost.lean) |
| §10.4 | Ordered gaps | [Valley](../lean/WeightedHilbert/Valley.lean), [Padding](../lean/WeightedHilbert/Padding.lean), [Structure](../lean/WeightedHilbert/Structure.lean) |
| §10.5 | Original gaps and coefficients within each block | [GapPlan](../lean/WeightedHilbert/GapPlan.lean), [ProfileEnergy](../lean/WeightedHilbert/ProfileEnergy.lean), [ProfileNeighbors](../lean/WeightedHilbert/ProfileNeighbors.lean), [ProfileStability](../lean/WeightedHilbert/ProfileStability.lean) |
| §10.6 | Exact answer for a prescribed parameter | [Allowance](../lean/WeightedHilbert/Allowance.lean), [AllowanceProgression](../lean/WeightedHilbert/AllowanceProgression.lean), [StrongBranch](../lean/WeightedHilbert/StrongBranch.lean) |
| §11 | Attainment for every fixed size and strict increase | [FiniteAdd](../lean/WeightedHilbert/FiniteAdd.lean), [FiniteCompact](../lean/WeightedHilbert/FiniteCompact.lean), [FiniteMaximum](../lean/WeightedHilbert/FiniteMaximum.lean) |
| §11.1 | Fourth-order loss in entering a marked block | [RateTravel](../lean/WeightedHilbert/RateTravel.lean), [RateTravelBlocks](../lean/WeightedHilbert/RateTravelBlocks.lean), [RateReception](../lean/WeightedHilbert/RateReception.lean) |
| §11.2 | Separation after inversion and lower bound on the deficit | [RatePacking](../lean/WeightedHilbert/RatePacking.lean), [RateImage](../lean/WeightedHilbert/RateImage.lean), [RateUpper](../lean/WeightedHilbert/RateUpper.lean) |
| §11.3 | Multiplication of rational functions | [RateProfiles](../lean/WeightedHilbert/RateProfiles.lean), [RateProduct](../lean/WeightedHilbert/RateProduct.lean) |
| §11.4 | Placement at several scales and bounds on both exterior terms | [RatePlace](../lean/WeightedHilbert/RatePlace.lean), [RatePacketFormulas](../lean/WeightedHilbert/RatePacketFormulas.lean) |
| §11.5 | Iteration and the estimate for every size | [RateInsert](../lean/WeightedHilbert/RateInsert.lean), [RateSchedule](../lean/WeightedHilbert/RateSchedule.lean), [RateLower](../lean/WeightedHilbert/RateLower.lean), [Rate](../lean/WeightedHilbert/Rate.lean) |
| §12 | Joining the two checks to the analytic proof | [Verification](../lean/WeightedHilbert/Verification.lean), [Core](../lean/WeightedHilbert/Core.lean), [Theorems](../lean/WeightedHilbert/Theorems.lean) |
| Appendix A | Bordered determinant, resultant and all roots in the indicated band | [Border](../lean/WeightedHilbert/Border.lean), [Sylvester](../lean/WeightedHilbert/Sylvester.lean), [AlgebraicSigns](../lean/WeightedHilbert/AlgebraicSigns.lean), [Isolation](../lean/WeightedHilbert/Isolation.lean) |
| Appendix A.1 | Degree and irreducibility | [ResultantDegree](../lean/WeightedHilbert/ResultantDegree.lean), [Degree](../lean/WeightedHilbert/Degree.lean), [Irreducible](../lean/WeightedHilbert/Irreducible.lean), [ParameterDegree](../lean/WeightedHilbert/ParameterDegree.lean), [NumberField](../lean/WeightedHilbert/NumberField.lean) |
| Appendix E | Periodic and large sieve estimates at fixed size | [CircleDual](../lean/WeightedHilbert/CircleDual.lean), [CircleSum](../lean/WeightedHilbert/CircleSum.lean), [CircleProject](../lean/WeightedHilbert/CircleProject.lean), [CircleAverage](../lean/WeightedHilbert/CircleAverage.lean), [CircleBest](../lean/WeightedHilbert/CircleBest.lean), [CircleRate](../lean/WeightedHilbert/CircleRate.lean) |
| Corollary 1.3 | A second proof by averaging over translated copies | [SieveTransfer](../lean/WeightedHilbert/SieveTransfer.lean), [SieveDuality](../lean/WeightedHilbert/SieveDuality.lean), [Sieve](../lean/WeightedHilbert/Sieve.lean), [SievePeriodic](../lean/WeightedHilbert/SievePeriodic.lean) |

## Where the long calculations enter

One can read most of the upper bound backwards from `upper_bound_of_certificates` in [UpperReduction](../lean/WeightedHilbert/UpperReduction.lean). It needs common estimates at the two ends, one exact formula near the origin, and estimates on the two types of strings. The two regular lengths 42 and 43 are tested at the exact values of their respective curves. The other lengths use the lower level $3.1581133$. The difference is used both to exclude other active lengths and to show that the weight outside the specified blocks becomes negligible.

[Verification](../lean/WeightedHilbert/Verification.lean) proves `certificates_of_checks`. It takes two Boolean equalities and produces the preceding data for every `TestPoint` in [Levels](../lean/WeightedHilbert/Levels.lean). This open set is defined by the bounds in Appendix C and contains the exact crossing. In particular, no numerical assumption about solving an equation or precisely locating an extremizing vector remains at this point. The proof is universal in the inputs to the checks.

[Core](../lean/WeightedHilbert/Core.lean) then gives `exact_of_checks`. In mathematical notation, for all proposed meshes $m$, files $F$ and real numbers $c$,

$$
 \mathop{\text{Regular.verify}}(m)=\mathrm{true},\quad
 \mathop{\text{Tab.Data.verify}}(F)=\mathrm{true}
 \quad\Longrightarrow\quad
 \bigl(\mathop{\mathrm{Inequality}}(c)\iff \mu\le c\bigr).
$$

The two concrete evaluations are the one-line theorems in [Regular](../lean/Verified/Regular.lean) and [Ordinary](../lean/Verified/Ordinary.lean). This is the only point where `native_decide` is used. See [the trust statement](../lean/README.md#what-is-trusted). The conversion of these results to the statements of the article is in [Theorems](../lean/WeightedHilbert/Theorems.lean) and [Announcement](../lean/WeightedHilbert/Announcement.lean).

## Why a prescribed proportion is a separate assertion

[Structure](../lean/WeightedHilbert/Structure.lean) defines `part` and `full` with the same weights as in the article. The assertions `Paper.blocks`, `Paper.proportions` and `Paper.fixed` have three different orders of quantifiers.

1. A single neighborhood of the minimizing parameter works for all finite configurations, with one charge per site at its own length. [StoppingStrict](../lean/WeightedHilbert/StoppingStrict.lean) keeps the loss from the probability of passing all the sites.
2. Every sequence approaching the optimum has the given limiting proportions, even when the number of points changes with each term.
3. For each proportion in an open neighborhood of the limiting one, the best constant is another minimum. In the upper bound we prescribe only the first proportion. In the approximating examples both proportions are exact. [MarkedGridCost](../lean/WeightedHilbert/MarkedGridCost.lean) keeps track of the four extra sites on each progression. [DistantPair](../lean/WeightedHilbert/DistantPair.lean) then separates the two progressions and [MarkedRounds](../lean/WeightedHilbert/MarkedRounds.lean) preserves both proportions through every finite round. The lower construction, including the statement `Mixture.share_example` at the central proportion, uses no compiled decision.

## Further consequences of the same comparisons

[The near equality guide](stability.md) gives the formulas. `Paper.quadratic` proves both the second-order asymptotic and the uniform estimate. The limit in Lean is taken in the punctured neighborhood of the optimal proportion. The latter estimate allows any proportion in $[0,1]$. The extra digits given by `checks/curvature.py` are separate calculations.

`Paper.penalty` gives a strict bound involving the two endpoint weights at each comparable pair. `Paper.stability` gives an explicit factor $10^{18}$ for the sum of the two errors in Proposition 10.4. The theorem uses the original gaps. The inner block on which one integrates in [ProfileIntegral](../lean/WeightedHilbert/ProfileIntegral.lean) comes from the partially shortened configuration.

`Paper.branches` gives the exact equivalence between admissibility in the stronger inequality and the two formulas on the corresponding sides of the crossing. The neighborhood is independent of the configurations, coefficients and auxiliary radii. The formal argument uses [InsertionIntegral](../lean/WeightedHilbert/InsertionIntegral.lean) with a general rule for adding the costs of inserted pieces.

## Exactly $N$ sites

`Paper.CN` is the supremum over exactly $N$ points and nonzero coefficients. `Paper.CN_eq` identifies it with `Rate.finiteConstant`, which uses attained nearest spacings. `Paper.rate` is the two-sided asymptotic of Theorem 11.1 with quantifiers over every integer $N\ge 2$. The [detailed guide](size.md) also explains the differences in the windows used for the entropy estimate and the subdivision in an insertion round.

## How the calculations differ

1. **Comparing the two maxima.** The article uses fraction-free elimination. Lean completes a square with a positive pivot and rounds the remaining entries to Gaussian integers, adjusting the diagonal by a proved one-sided error. See [PencilSound](../lean/WeightedHilbert/PencilSound.lean) and [the explanation of the integer test](digits.md). The second method also verifies the 100-place interval.
2. **Regular strings.** Lean verifies a residual estimate for each proposed vector, using an exact lower bound for the quadratic form. It integrates the singular logarithm exactly and uses linear Taylor approximation with a bound on the second derivative for the smooth part. This differs from the longer Taylor expansion used by the primary Python calculation. For a distant observer both Lean and the primary calculation pair reflected sites, then use a single interval per length. [ExteriorChecks](../lean/WeightedHilbert/ExteriorChecks.lean) proves these 23 inequalities by kernel reduction. [ExteriorBound](../lean/WeightedHilbert/ExteriorBound.lean) combines them with the integral identity. The older proofs in terms of the moments of each site are independent checks on the argument. The other parameter tests need fewer pieces than in the paper. [RegularGridSweepData](../lean/Arithmetic/RegularGridSweepData.lean) divides $[0,1/256]$ into 160 equal parts. In the variable $1/y$ it divides each $[2^j,2^{j+1}]$, $0\le j<8$, into respectively 128, 128, 64, 128, 512, 256, 64 and 128 equal parts. There are 1,568 pieces in total. The mesh and all changes of interval are checked during the proof. The alternative in [RegularEntranceFast](../lean/WeightedHilbert/RegularEntranceFast.lean) is described in [the second Python guide](../secondary/README.md#a-different-proof-for-small-y).
3. **Tabulated strings.** The data from the article are read as text. Lean checks the required counts, endpoints, orientations, step costs, interval coverage and polynomial inequalities on entire intervals. [TabDecode](../lean/Arithmetic/TabDecode.lean) and [TabVerification](../lean/Arithmetic/TabVerification.lean) describe the input and acceptance test. A discrepancy in parsing could change the proposed data. The soundness theorem applies to any data that pass.
4. **Rounding and speed.** [BoxReal](../lean/WeightedHilbert/BoxReal.lean), [BoxLog](../lean/WeightedHilbert/BoxLog.lean) and [BoxFast](../lean/WeightedHilbert/BoxFast.lean) justify the fixed-point enclosures, including range reduction for logarithms. The scale in [Box](../lean/Arithmetic/Box.lean) is $2^{120}$. [Dot](../lean/WeightedHilbert/Dot.lean) justifies splitting small factors into 26-bit pieces for the long sums, with a fallback to unbounded integers. These lemmas use integer inequalities and theorems on real functions. There are no calls to a machine floating-point logarithm in the proof.
5. **Isolation.** The proof of Proposition A.1 calls for uniform determinant signs at 174 parameter endpoints. The paper computes indices at the two endpoints of the level interval. Lean proves the same signs using a [change of coordinates and one integer comparison per row](cells.md). It checks all 87 rows in the kernel.
6. **Algebraic degree.** The paper reduces modulo 8513. The formalization uses a different prime and checks two simultaneous solutions in a finite field. It applies a degree bound to the exact resultant and proves that the two numbers generate the same field. See [the degree guide](degree.md).

The formal project checks the mathematical conclusions by the arguments just described. It does not formalize the bibliography, the historical discussion, performance estimates or the process by which the proposed data were discovered.
