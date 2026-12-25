# Counting the roots with one change of coordinates

[Appendix A](../hilbert.pdf) · [The two lists](../anc/algebra.py) · [Lean sign theorem](../lean/WeightedHilbert/AlgebraicSigns.lean) · [Algebraic degree](degree.md)

Fix $n=42$ or $43$. For every $3.1581133\le X\le 3.1581134$ we need to know that $P_n(X,t)$ has a zero in each of $n+1$ specified intervals of length $1/1000$. This accounts for all its complex roots. The intervals for the two lengths have only one member in common.

The article checks a sign change on each interval by counting negative squares at the endpoints. Here is a second way. We choose coordinates in which the determinant is close to a product of linear factors. Only the sign of this product matters. A single set of integer inequalities will work for the entire interval of $X$ and for every endpoint in $t$.

## Run the check

From the top directory, with Python 3.12 or later, run the following command. It uses only the standard library.

```sh
python3 -BES lean/tools/make_cells.py --check
```

The program [finds the vectors and checks them](../lean/tools/make_cells.py). It compares the vectors with [the data in Lean](../lean/WeightedHilbert/CellSeeds.lean). See the [record of this test](../logs/cells.txt). In Lean, after the [setup](../lean/README.md), use the following command from the Lean directory.

```sh
lake build WeightedHilbert.Isolation
```

The formal proof uses the vectors and checks all inequalities by kernel reduction. It does not need to run any Python program.

## A sign test

Let $B_n(t,X)$ denote the bordered matrix from Section 4.1. Write $M$ for the least common multiple of the integers from $1$ to $43$. Scale the two variables by setting

$$
 k=1000t,\qquad y=20\thinspace000\thinspace000X-63\thinspace162\thinspace267.
$$

Then $|y|\le 1$, and $k$ is an integer at every endpoint. Consider the array

$$
 20\thinspace000\thinspace000 M B_n(t,X)=A+2kD+yE .
$$

Its entries at $k=y=0$ are Gaussian integers. The two arrays $D,E$ are diagonal with integer entries. In particular $D$ has entries $-10\thinspace000Mh_j$ for the first $n$ positions and $10\thinspace000M(n+1)$ for the last one. The array $E$ has entries $M,\ldots,M,0$. This is [the scaling identity](../lean/WeightedHilbert/CellForm.lean).

Place our proposed vectors in the columns of $U$. For the arrays

$$
 C=U^*AU,\qquad T=U^*DU,\qquad S=U^*EU,
$$

the check first verifies that all imaginary parts are zero. Thus it remains to consider the real determinant of $C+2kT+yS$. This differs from the original determinant by the factor $(20\thinspace000\thinspace000 M)^{n+1}|\det U|^2$. There is no need to test invertibility separately. A nonzero transformed determinant will force $\det U\ne 0$.

Number the prescribed intervals by $i$. In the $k$ variable these are $(s_i,s_i+1)$. For each row $i$ we check

$$
 \sum_j\Bigl(|C_{ij}+(2s_i+1)T_{ij}|+|S_{ij}|\Bigr)
       +\sum_{j\ne i}|T_{ij}| < |T_{ii}|.
$$

To see why this works, take any integer $k$ and write $d_i=2k-2s_i-1$. Since $|d_i|\ge 1$, the sum of the absolute values in row $i$ of the difference

$$
 C+2kT+yS-\mathop{\mathrm{diag}}(d_i T_{ii})
$$

is strictly smaller than $|d_i T_{ii}|$. The same applies if we multiply the difference by any factor between zero and one. Every array on the straight segment from the indicated diagonal array to $C+2kT+yS$ is therefore invertible. Indeed, applied to a nonzero vector, the error is too small to cancel the diagonal term in a coordinate of largest modulus.

By continuity, the transformed determinant has the sign of $\prod_i d_i T_{ii}$. Between $k=s_i$ and $k=s_i+1$, just the $i$-th factor changes sign. The intermediate value theorem gives the desired zero. For the rest of the argument, including the exclusion of nonreal common parameters, see Appendix A.

The [row inequalities](../lean/WeightedHilbert/CellData.lean) are evaluated in [length 42](../lean/WeightedHilbert/CellCheck42.lean) and [length 43](../lean/WeightedHilbert/CellCheck43.lean). The proof uses [the determinant sign along a segment](../lean/WeightedHilbert/CellSign.lean), [the bound at arbitrary endpoints](../lean/WeightedHilbert/CellBounds.lean) and [the change of the product sign](../lean/WeightedHilbert/CellCross.lean). The [coordinate change](../lean/WeightedHilbert/CellAction.lean) and [determinant comparison](../lean/WeightedHilbert/CellIdentity.lean) identify these signs with the ones used for root counting.

## Finding the vectors

For intuition, suppose the exact roots at $y=0$ are distinct and real. Two vectors in the kernels at distinct values of $k$ are orthogonal for the form $D$. This follows by taking the inner product of the first equation with the second vector, doing the same in reverse, and subtracting. Thus the exact vectors would diagonalize the two forms $A,D$ simultaneously.

To find a vector for a proposed interval, start with the last coordinate vector. Solve successive systems with left side $A+(2s_i+1)D$, taking $D$ times the previous vector for the right side. Normalize after each step. This is inverse iteration about the midpoint of the interval. To work over the reals we keep the first $n$ coordinates conjugate symmetric under reversal and the last coordinate real. The program gives the first two vectors an extra factor of 32 to allow for the small diagonal entries associated to the two closest roots.

This search need not converge for the proof to work. Regardless of how the integers were obtained, the inequalities above can be tested directly.
