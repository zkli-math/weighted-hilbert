The sharp constant in the Montgomery–Vaughan weighted Hilbert inequality
Zane Kun Li and José Madrid

Reproducing the calculations
============================

Open a terminal in the directory containing verify.py. For a first look,
run the following command with Python 3.12 or later.

    python3 verify.py --quick

This checks a direct example with 7,227 points, the twenty-point example
using the insertion argument, the forty-place lower bound with
two lists of Gaussian integers, the comparison giving 3.19, and the integer
tests locating the crossing. No third-party packages are required.
It takes about half a minute on the reference machine with plain Python. If
python-flint is present, the exact divisions use its faster integer type.

For the complete calculation, use a clean environment. For example, in
a POSIX shell with Python 3.14 available as python3, run

    python3 -m venv .venv
    .venv/bin/python -m pip install -r requirements.txt
    .venv/bin/python verify.py

On Windows use py -3.14 instead of python3 to create the environment and
.venv\Scripts\python.exe in place of .venv/bin/python.

The reference environment uses CPython 3.14.8, python-flint 0.9.0 and FLINT
3.6.0 on arm64. All data are included here. The verification itself needs
no network access. Leave assertions enabled. Do not pass -O or set
PYTHONOPTIMIZE. The main run takes tens of minutes, depending on the CPU.
The dense integer products in the last stage require more memory than the
earlier steps. Allow several GB of free memory.

The driver copies the selected calculation to a temporary directory,
prints the SHA-256 values of the files used and starts fresh interpreters.
It stops on failure. The final line of the complete run begins with

    PASS examples, crossing, algebra, degree, regular, table

A partial run says explicitly that it is partial. Use any one of the
following to reproduce an individual group.

    python3 verify.py --only examples
    python3 verify.py --only crossing
    python3 verify.py --only algebra
    python3 verify.py --only degree
    python3 verify.py --only regular
    python3 verify.py --only table

What the code does
==================

1. For a direct example exceeding pi, run python3 finite.py. It reads
   points.txt, the two columns of integers in Section 4.3. Each of the
   26,111,151 unordered pairs contributes to one integer sum. The gap
   pattern itself is in finite.py. The calculation uses integer division.
   To see how the coefficients were found, python3 find_example.py
   solves a real linear system on the points to the right of the center.
   This optional search needs NumPy (tested with 2.5.3). It reads the
   supplied coefficients only after rounding its own numerical result.
   It is not called by verify.py. Rounding may vary between machines.
   example.py and warmup.py use fractions. The printed K in the first
   script is the exterior integral V in Section 3. The second checks 128
   steps on 78 parameter intervals as in Appendix B. It proves the bound
   on pi it uses by the alternating series in Machin's formula.
   For the shortest route to the full lower bound, run python3 pair.py.
   The two integer vectors and the final rational comparison are in that
   single file. The common parameter in Proposition 3.1 is essential.

2. crossing.py computes the signs of the leading minors by fraction-free
   elimination on pairs of integers. It checks all divisions. The six
   comparisons in Section 4 and twelve illustrative rounded values do not
   require a numerical eigensolver.

3. algebra.py repeats the comparison at the ends of isolating intervals.
   Its integer lists contain proposed locations of roots. The script checks
   their distinctness, counts, signs and overlap. Appendix A explains why
   these checks exclude nonreal parameters and spurious common roots.

4. degree.py reproduces both degree calculations in Appendix A. It computes
   two characteristic polynomials over the field of 8,513 elements at each
   interpolation point. For both the optimal value and the parameter, four
   gcds and a modular power certify irreducibility of a polynomial of degree
   1,890. The proof that the two number fields coincide also uses the
   isolation tests in algebra.py.

5. profiles.py and regular.py check all lengths 33 through 55. They use
   Arb real and complex balls with 112 bits of working precision. The
   two critical equalities are proved exactly in Section 8. Appendix C
   uses the exact constant term in the expansion at infinity. Run
   python3 profiles.py to check the one interval comparison per length
   in Appendix C.2 alone. It also runs as part of regular.py, which
   checks the integrals in C.1 and C.3. At lengths 42 and 43 the
   calculation covers the parameter and level intervals in Appendix C
   independently, so it applies to the two moving values used in Section 10.
   At every other regular length the level is 3.1581133. The ratio in
   Section 10.2 is computed directly from intervals for the slopes before
   either one is rounded for display.
   An array index i starts at zero. The explicit point number j in
   Run.exterior starts at one as in the paper.

6. tabulated.py checks the other strings in both directions, up to length
   62. The repeated middle row handles all longer strings. It reads four
   files. lists.txt assigns rows to the 1,954 lists. rows.txt specifies the
   common end data and the 4,977 rows. mesh.txt and bases.txt encode the
   1,812 steps using propose.py. These proposals are integers. The
   calculation uses no accuracy assumption on the sampling that proposed
   them. The 6,032 and 5,861 tests reduce to rational polynomials on
   1,662 closed intervals, using one-sided limits at a jump. See Appendix D.

Floating point numbers in progress and timing messages have no bearing on
acceptance. Section 11 and the appendices give the mathematical role of
each operation. Correct execution depends on the interpreter, its libraries,
FLINT with Arb, and the underlying computer. A successful run checks the
finite inequalities in the proof. The deductions from those inequalities
are in the article.

