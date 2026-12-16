# How to check the result

[Preprint](../hilbert.pdf) · [Primary program guide](../anc/README.txt) · [Second implementation](../secondary/README.md) · [Lean](../lean/README.md)

The paper uses the term *computer-assisted* for two distinct tasks. The first is to locate the minimum of two explicitly given curves. The second is to show that **every finite set** satisfies the resulting inequality. Small calculations suffice for the first task. The second is where the two large verifications enter.

## The claims and the evidence

| Claim | Calculation to run from the repository root | Deduction |
|---|---|---|
| A short lower bound $3.15007$ | `python3 anc/example.py` | Insertion, Section 3 |
| A direct example exceeding $\pi$ | `python3 anc/finite.py` | Two rounded sums for 7,227 points, Section 4.3 |
| The 40-place lower endpoint | `python3 anc/pair.py` | A common parameter for two lists, Section 4.2 |
| A proof below $3.2$ by hand | `python3 checks/elementary.py` | Optional rational comparisons for the [companion note](../notes/selberg.pdf) |
| A short upper bound $3.19$ | `python3 anc/warmup.py` | One probability rule, Section 5 and Appendix B |
| The minimax crossing | `python3 anc/verify.py --only crossing` | Signs of six forms and convexity, Section 4 |
| The isolating interval | `python3 anc/verify.py --only algebra` | Sign changes, root counts and monotonicity, Appendix A |
| Both degrees and the common number field | `python3 anc/verify.py --only degree` | [The finite-field argument](degree.md), Appendix A.1 |
| The 23 regular lengths | `python3 anc/verify.py --only regular` | The exact cancellation in Section 8 plus the enclosures of Appendix C |
| All remaining strings | `python3 anc/verify.py --only table` | Sections 6, 7 and 9 and Appendix D |
| Identification of all active lengths | Both preceding calculations and the signs in the regular check | The strict estimates of Section 10 |
| Limiting split of the weights | `python3 -BES checks/mixture.py` for the two slopes | The two uniform comparisons and convexity, Section 10.2 |
| Prescribed proportion near the limiting one | No further numerical check | Balanced copies with two zero coefficients on each side, Section 10.3 |
| Cost of an error in the proportion | [Optional check](../checks/curvature.py) of the coefficient | Second-order expansion, Section 10.3 |
| Nonincreasing then nondecreasing gaps | The table and the lower bound | End labels and padding, Section 10.4 |
| Gaps and individual weights in the blocks | No new data | Losses from the gap estimate and the logarithm, Section 10.5 |
| Prescribing the parameter of the stronger bound | No further numerical check | A common insertion argument with different costs on the two kinds of blocks, Section 10.6 |
| The loss with exactly $N$ points | No new data | [Fourth-order entry estimate, separation and product construction](size.md), Section 11 |
| One hundred places | `python3 checks/digits.py 100` | [Six more integer tests](digits.md) after the two-length formula |
| The sharp large sieve and periodic estimates, including the order at fixed size | No further numerical check | In Appendix E the finite projection bound transfers the estimates of Section 11 |

The four long text files are proposed data. They are shared by the primary calculation, the second Python implementation and Lean. The computations check the properties of these data used by the proof. The method used to find the entries is irrelevant to their validity.

## Three verification routes

### Read the argument and run the primary calculation

For a short run, `python3 anc/verify.py --quick` uses no required third-party software. For all six parts, set up the environment in the [program guide](../anc/README.txt) and run `python3 anc/verify.py` with that interpreter. The [complete record](../logs/verification.txt) and the [quick record](../logs/quick.txt) give the inputs and results. The full run includes the examples as a single group, as well as both algebraic tests. A successful full run ends with `PASS examples, crossing, algebra, degree, regular, table` and elapsed time.

Use Python with assertions enabled. In a new virtual environment the sole external Python requirement is `python-flint==0.9.0`. Integer calculations are exact. The interval calculation uses rigorous real and complex ball operations. Rounded diagnostic values in the [regular log](../logs/regular-margins.txt) do not decide acceptance. The comparisons are made before printing.

### Repeat the finite part with plain Python

[The second implementation](../secondary/README.md) uses integer and rational enclosures for the two long calculations and alternate crossing comparisons. From the top directory run

```sh
python3 secondary/verify.py
python3 -BES anc/algebra.py
python3 -BES secondary/degree.py
```

These commands do not require a third-party Python package. The last two commands concern Appendix A. The real-root isolation shares the primary sign routine. The modular degree test has a second implementation. An optional C loop speeds up the long integer sums in the first command. It is unnecessary for verification.

### Build the Lean proof

[The formalization guide](formalization.md) describes the logical statements and their dependence on two computations with a yes-or-no answer. The proof in Lean checks the deductions as well as the calculations. It uses integer bounds for the functions of real variables. It takes no proof step from an execution log. Building the project with [these instructions](../lean/README.md) verifies the result using Lean's kernel and the two specified compiler evaluations. The kernel-only targets are useful if a reader wants to check the analytic work separately.

## How to audit the long steps

1. **Near equality.** Start with the exact progression solution in Section 8. Its coefficient $E$ in Appendix C.2 must be exact at the two active lengths. For an observer far from the progression the first error term cancels by reflection. The logarithmic derivative of the rational function from Section 11 gives a single interval comparison for the next term. Run `python3 anc/profiles.py` to check it in isolation. Lean checks the same comparisons directly in the kernel. The [second calculation](../secondary/README.md#a-different-proof-for-small-y) estimates the cost by integrating the individual profiles.
2. **Between sampled parameters.** The tests in Appendix C use enclosures on closed intervals. The last step of Appendix D uses nonnegative polynomial coefficients after a change of variable, and checks the full interval. The positions of a discontinuity are checked with the one-sided limits stipulated there. The tests do not deduce positivity from a finite plot.
3. **Long strings.** The middle row repeats with the required transition in each direction. Check the argument in Section 9 and the enumeration in Appendix D before reading the last polynomial test. This is what extends the finite list to arbitrarily large $N$.
4. **All configurations.** Look at how the estimate on two neighboring points is passed across a gap, including the two choices of orientation. Then apply the summation of costs in Section 5. The necessity argument requires one parameter simultaneous for all configurations, even though the auxiliary radii may change.
5. **Prescribed share.** The neighborhood of $\omega$ in Proposition 10.2 is local. The program verifies a box of parameters and levels at both active lengths, and continuity gives a neighborhood on which both moving levels stay in the box. For the lower bound, compute the two scales separately, using the actual squared lengths of the two unnormalized solutions. There is no rounding to an integral count of copies of either kind.
6. **Size of the examples.** Check Section 11.1 against the actual margins in Appendix C, including the first point of the next block. Section 11.2 inverts about a site and sums over the size of the resulting contribution. For the converse, check the real part of the logarithmic derivative in Section 11.3. The cancellation uses the reflection of the complex coefficients. The size bound counts all the points added in both directions of the iteration.

## Reproduction records

The reference Python runs used CPython 3.14.8 on arm64, with FLINT only where indicated. Timings are indicative and depend on the machine and other computations. The printed file hashes are for the data or programs named in each run. `SHA256SUMS` covers the release files, including the logs. It is an integrity check and makes no assertion of authorship.

| Record | Purpose |
|---|---|
| [Full primary run](../logs/verification.txt) | All six checks from a fresh extraction, about 20 minutes |
| [Hand calculation](../logs/elementary.txt) | Optional check of the four-page companion note |
| [Nearby pairs](../logs/nearby.txt) | The 1,764 signs and numerical bounds in the [phase note](phases.md) |
| [Short run](../logs/quick.txt) | Standard Python examples, crossing and printed comparisons |
| [Slopes and second derivatives](../logs/mixture.txt) | [Two integer tests](stability.md) using the crossing box |
| [Regular margins](../logs/regular-margins.txt) | Separate Appendix C run |
| [Distant observers](../logs/exterior.txt) | The 23 interval comparisons of Appendix C.2 alone |
| [Second implementation](../logs/secondary.txt) | Standard library, about two hours |
| [Optional C loop](../logs/fast.txt) | Same secondary estimates, about fourteen minutes |
| [Root isolation](../logs/algebra-stock.txt) | Integer signs in ordinary Python |
| [Alternative root count](../logs/cells.txt) | A [single coordinate change](cells.md) at each length, as used in Lean |
| [Modular calculation](../logs/degree-integers.txt) | Plain Python degree tests for the level and the parameter |
| [One hundred places](../logs/digits.txt) | Short exact check of the digits after finding the crossing |
| [Regeneration](../logs/regenerate.txt) | Regeneration of the eight supporting inputs and the two short lists |
| [Kernel audit](../logs/kernel-audit.txt) | Statements and axioms before the long evaluations |
| [Full audit](../logs/lean-audit.txt) | Statements and axiom dependencies of the final conclusions |

To regenerate the eight auxiliary inputs in a temporary directory run `python3 checks/reproduce.py` with `python-flint`, or add `--basic` to skip the large finite-field generator. The checks compare against the supplied files, allowing line-ending differences. The generators are not dependencies of the formal proof.
