# Development and verification notes

## Origin of the argument

The preprint combines two versions of a computer-assisted argument for the Montgomery–Vaughan problem. The earlier manuscript *The optimal constant in the Montgomery–Vaughan weighted Hilbert inequality* and its strategy note explain how the interaction of scales leads to a common parameter, how maximizing phases gives an entropy integral, and how the optimizing vectors determine the estimates on a progression. That manuscript also gives the bordered determinant and an isolation argument. An earlier version of the project with the points visited in order of distance supplies the direct table used in the present proof.

The exposition here starts with the question about mean squares, separates the lower bound from the long computations, and gives a short upper bound before the argument at the sharp constant. Sections 4.2 and 4.3 explain how to use two fixed lists. Earlier material on near equality motivates the study of the two proportions in Section 10. Using the smaller allowance at every length except 42 and 43 gives a direct proof of concentration. A balanced pair of progressions then permits a prescribed proportion near the limiting value. The degree calculation and the two-way transfer to the weighted large sieve have their own proofs.

[Rodgers, Remark 2.3](https://arxiv.org/pdf/2608.12315v1#page=5), considers the optimum with $N$ fixed. The question of how it approaches the unrestricted optimum led to Section 11. Keeping the fourth-order error in the entry comparison gives a necessary separation between different blocks of comparable spacing. In the other direction, multiplying the rational functions associated to the maximizing vectors cancels the larger error that would result from simply adding the copies. A [guide to the size estimate](size.md) describes the two arguments and their formalization. For a different question, the behavior of the norm on a single fixed unit progression, see [Preissmann and Lévêque, (4)](https://msp.org/pjm/2013/265-1/pjm-v265-n1-p09-p.pdf#page=4). The references to published work and preprints are in [the article](../hilbert.pdf).

The finite example at the end of Section 4.3 started from [Brad Rodgers's experiments](https://github.com/brad-rodgers/extremalconfigs/blob/2ba745b4b001c764a3d4ed7284863eb250c79642/large_dimension/README.md#L106-L115). His [8,000-point pattern](https://github.com/brad-rodgers/extremalconfigs/blob/2ba745b4b001c764a3d4ed7284863eb250c79642/large_dimension/witnesses/profile_N8000.json) has a single fine progression in the middle. We varied the gaps and counts, then put a short coarse progression between two fine ones. In the final example, the middle 23 points have local spacing 200. The next 2,700 on each side have local spacing one. See [the optional search](../anc/find_example.py) for the short linear system giving the coefficients once the gaps are chosen. To test the resulting coefficients, rounded to Gaussian integers, it suffices to [evaluate the two sums](../anc/finite.py) directly. The search plays no role in verification. The least number of points needed to exceed $\pi$ remains open here.

A [separate four-page calculation](../notes/selberg.pdf) gives the preliminary inequality with constant $10.018/\pi$ directly by a logarithmic principal value estimate. The only numerical checks it needs are short rational inequalities. It is independent of the data used for the sharp bound. The formal proof of the preliminary bound follows Section 5 and Appendix B of the main article. It does not use the principal value argument or the analytic formula for the profile in this companion note.

The [note on phases](../notes/phases.pdf) uses the stability estimates and the cost of entering a block from the main article. It applies a logarithmic integral at two consecutive sites to recover the phase of one coefficient relative to the other. The phase correction changes the sign of the contribution within a typical block. See [the proof guide](phases.md) for the separate numerical checks and their formal versions.

## Which table is used?

Different decompositions lead to different tests. The proof in this repository consistently uses the following choices.

- Cut at $\rho=23/32$. The other constants for the classification of the gaps are $\sigma=3/16$ and $\eta=15/16$.
- The regular calculation covers $33\le n\le55$. The two active lengths use their own levels $f_n(t)$. Every other site has cost at most $3.1581133$. The free outside ends use label 2 when tracking the mass. For the separate progression test the free ends use label 0. At an internal ratio at most $\eta$ in the relevant boundary case, the table permits a mark at any such position.
- The four text files specify 1,954 lists and 4,977 directed rows. Length 62 contains a repeat which extends the argument to every larger length.
- The final comparison uses 6,032 tests in one direction and 5,861 in the other, on 1,662 parameter intervals.

The earlier alternative used regular estimates down to length 26, an extra calculation for larger changes of spacing, and a different family of binary tables. Its numerical margins and row counts belong to that argument. None of its binary arrays, C++ programs or external logs are required here. The present proof includes its own programs, supporting data, checks of the constants and execution records.

## Scope of verification

A successful Python calculation supplies the finite statements specified in the paper. The continuous deductions are mathematical arguments. A second implementation repeats the main finite calculations with the Python standard library. It uses the same proposed table, with its own tests of the required inequalities. The [formalization](formalization.md) includes the continuous deductions and finite tests in Lean. The two long evaluations also require trust in the Lean compiler. See [the description of the trust assumptions](../lean/README.md#what-is-trusted).

OpenAI language models contributed substantially to development, drafting, implementation and review. Pharos was used for mathematical review. Such review is a way to find possible errors. It supplies no proof premise. Neither a language model nor access to a remote service is needed to run the checks once the documented dependencies are installed.

The Python calculations and Lean declarations pertain to the normalizations and quantifiers stated in the paper. In particular the larger value of the constant concerns arbitrary point sets with **individual** nearest spacings. The classical estimate with a single global minimum spacing is a different assertion.
