# Checking the proof in Lean

The shortest way to read the formal result is [Announcement.lean](WeightedHilbert/Announcement.lean). Begin with the definitions at the top of the file. They spell out the spacing, the sum off the diagonal and the two finite maxima. The formal names in this guide are in the namespace `WeightedHilbert`.

| Question | Declaration |
|---|---|
| What is the least constant, and can a finite example attain it? | `Paper.main` |
| Why 42 and 43? What number field do the two numbers generate? | `Paper.exact` |
| Which blocks carry the weight in every extremizing sequence? | `Paper.blocks` and `Paper.proportions` |
| What if the proportion is prescribed near its limiting value? | `Paper.fixed` |
| How does the optimum vary with the proportion? | `Paper.quadratic` |
| What about the actual gaps and the weight at each site? | `Paper.penalty` and `Paper.stability` |
| Is there a formula for the stronger inequality with a parameter? | `Paper.branches` |
| Can the gaps first decrease and then increase? | `Paper.valley` |
| How close can one get on exactly $N$ points? | `Paper.finite_maximum`, `Paper.rate`, `Paper.CN_mono`, `Rate.finite_lower`, `Rate.rate_of_checks` |
| Which real root of which polynomial? | `Paper.isolation` |
| What are the first 100 decimal places? | `Paper.digits` |
| Can we see $H_X/W_X>\pi$ on 7,227 points? | `example_7227`, `Example.Counter` and `Example.threshold_gt_pi` |
| What happens below the proposed minimum? | `explicit_counterexample` and `Insertion.two_stages` |
| What are the relative phases of the coefficients in each marked block? | `Paper.phases` |
| How do nearby pairs contribute? | `Paper.near_pairs`, `Paper.nearby_limit`, `Paper.local_pairs`, `Paper.local_limit` |
| How wide a band is needed for a nonnegative sum? | `Paper.nonnegative_truncation` |
| What is needed from the long finite calculations? | `exact_of_checks`, `lengths_of_checks` and `Mixture.fixed_of_checks` |
| How does the constant enter the large sieve? | `sieve_constant` and `large_sieve` |
| What about the cosecant inequality? | `periodic_constant` and `periodic_hilbert` |
| What if the number of frequencies is fixed? | `Paper.finite_sieve`, `Paper.sieve_rate`, `Sieve.Fixed.best_bounds` |

## Setup

Install [Lean with Elan](https://lean-lang.org/install/) and Git. Keep this directory next to [anc](../anc), which contains four text files read by Lean. Run the following commands from this directory. A POSIX shell is used below.

```sh
lean --version
lake exe cache get
export LEAN_NUM_THREADS=2
```

The toolchain is [Lean 4.24.0](lean-toolchain). [lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies. The Mathlib revision is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The [cache command](https://github.com/leanprover-community/mathlib4/blob/v4.24.0/README.md) gets precompiled dependencies. Do not update the manifest to reproduce this build. Once the dependencies and the toolchain are available the proof requires no network access. Allow several GB for the dependency cache. Keeping the number of threads low reduces peak memory. One thread is also possible.

## Three ways to build

**A first pass without the two long evaluations** checks the analytic deductions, the lower bound, the six comparisons at the crossing, the short upper bound, and the soundness of the two checkers for arbitrary input.

```sh
lake build WeightedHilbert.Core
lake env lean KernelAudit.lean
```

**The sharp constant and the applications** add both long evaluations, strictness for finite inputs and the classification of active lengths.

```sh
lake build WeightedHilbert.Theorems
```

**The whole project** also checks the irreducibility, isolation and degree of the algebraic answer, the 100-place refinement, and the literal statements at the top of this guide. This is the single build to use if you want everything. No earlier build is required.

```sh
lake build WeightedHilbert
lake env lean Audit.lean
```

The full build is substantial. Allow a few hours on a personal computer. A long silence while either `Verified` module is being built can be normal. To resume after interruption, rerun the same build command. For a fresh build, start from a new extraction. There are no local compiled objects in the distribution.

## What is trusted

The proof is written in Lean, using Mathlib. No Python or FLINT code is called from the Lean build. The standard axiom set checked by the audit consists of `propext`, `Classical.choice` and `Quot.sound`. The analytic reduction, the lower bound including the construction on $N$ points, and the facts about the two-curve minimum fall within this set.

There are exactly two uses of compiled evaluation for the sharp upper bound.

- [Verified/Regular.lean](Verified/Regular.lean) evaluates `Regular.verify 64`.
- [Verified/Ordinary.lean](Verified/Ordinary.lean) evaluates `Tab.Data.verify Tab.Data.witness`.

Both use `native_decide` and so also depend on `Lean.ofReduceBool` and `Lean.trustCompiler`. These two checks trust the Lean compiler and its execution. Their soundness theorems in [Verification.lean](WeightedHilbert/Verification.lean) use only the standard axiom set. In particular the implication from the two Boolean outcomes to the inequality holds for any proposed data accepted by the checks. Lean checks coverage and rounding, including the integer bounds used to accelerate the scalar products. It does not take the output of the Python scripts as a theorem.

[Audit.lean](Audit.lean) prints the relevant definitions, types and axiom lists, and fails if the selected declarations exceed their stated axiom sets. It also checks that the compiler dependencies do appear where expected. [KernelAudit.lean](KernelAudit.lean) does the corresponding check for the first build. The full audit also inspects the imported project declarations, reporting all uses of the two compiler axioms and excluding compiler-generated recursion helpers from the logical scan. These are diagnostic files. Neither is imported by the formalization.

## Checking the finite example on its own

```sh
lake build WeightedHilbert.ExampleFinite
```

[ExampleStatement](WeightedHilbert/ExampleStatement.lean) states that there are 7,227 increasing natural numbers and Gaussian integer coefficients giving the strict inequality in Section 4.3. [ExampleScore](WeightedHilbert/ExampleScore.lean) uses an integer offset for each pair so the kernel can evaluate the sum using operations on natural numbers. [ExampleEstimates](WeightedHilbert/ExampleEstimates.lean) proves that subtraction never truncates a negative value on the supplied data. [ExampleData](WeightedHilbert/ExampleData.lean) splits the list into 33 blocks of 219 points. [ExampleReflection](WeightedHilbert/ExampleReflection.lean) shows that reversing the list and conjugating the coefficients preserves the contribution of each reflected pair, including the rounding. The kernel checks the symmetry of the data and reduces one subtotal per pair of reflected blocks. The number of pairs is large, so this check takes longer than `python3 anc/finite.py` at the root.

## Further checks without compiled decisions

From this directory you can check the degree or decimal refinement of the two-curve minimum separately. The last target includes [the real-root isolation](../docs/cells.md) by a second method.

```sh
lake build WeightedHilbert.Hundred
lake build WeightedHilbert.Degree
lake build WeightedHilbert.Irreducible
lake build WeightedHilbert.NumberField
```

After a build, an optional diagnostic can send the saved proof terms back to Lean's kernel. For the first build use the first command. After the whole project has built, the second command covers the first build and the extra arithmetic of the preceding paragraph. It excludes the two compiled decisions and the theorems that import them.

```sh
lake env lean --run Replay.lean Core
lake env lean --run Replay.lean
```

[Replay.lean](Replay.lean) imports the external dependencies into a fresh environment and uses `Lean.Environment.replay` with trust level zero for the project declarations. It checks repeated equation theorems again under fresh names. It reports how many compiler-generated unsafe or partial declarations are left out of the logical check. It neither rechecks Mathlib from source nor provides an independent implementation of the kernel.

## Finding the proofs

- The [guide to the formalization](../docs/formalization.md) matches sections to modules and explains differences from the written proof.
- [Complex coefficients](../docs/phases.md) gives the formal statements for the results in the [note on phases](../notes/phases.pdf).
- [Arithmetic](Arithmetic) holds executable definitions with only Lean's basic libraries. Precompilation makes the two large evaluations practical.
- [WeightedHilbert](WeightedHilbert) holds the mathematical definitions, proofs of soundness and conclusions.
- [Verified](Verified) holds only the two computational proofs and the definition of the file input.
- [tools](tools) contains optional generators of proposed data. Run `python3 checks/reproduce.py` at the repository root to regenerate them in a temporary directory and compare with the files here. The formal proof does not require the generators.
