# Computing more digits

Once the two-length formula has been proved, the large tables can be set aside permanently. All that remains is a convex optimization in one real variable. The [short calculator](../checks/digits.py) uses only Python integers. Run it from the repository root.

```sh
python3 checks/digits.py 100
```

The [recorded result](../logs/digits.txt) gives the first hundred digits after the decimal point.

```text
3.1581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536452...
```

The script takes an integer number of places, at least eight. The restriction keeps the output interval above the two anchor comparisons used below. The precision is also subject to the interpreter's integer-to-text limit, available memory and time. Failure to find a candidate terminates the run without a certificate. Only a successful check supports an enclosure.

## Why six tests suffice

Write $\mu=\inf_{s>0}\max(f_{42}(s),f_{43}(s))$ as in the preprint. The search proposes integers $T,L,U,Q$ with $Q>0$. Set $t=T/Q$, $l=L/Q$ and $u=U/Q$. The checker verifies

$$
0.964\lt t\lt0.965,\quad 3.1581133\lt l\lt u,
$$

$$
 f_{42}(0.964),\thinspace f_{43}(0.965)\lt3.1581133,\qquad
 l\lt f_n(t)\lt u\quad(n=42,43).
$$

Then $\mu<u$ by testing the parameter $t$. To the right of $t$ the curve $f_{42}$ stays above $l$, since its secant slope from $0.964$ to $t$ is positive and the curve is convex. To the left of $t$ use $f_{43}$ and its negative secant slope from $t$ to $0.965$. Thus $\mu>l$. In fact the lower bound is the smaller of the two values at $t$, which is strictly above $l$.

## The integer sign test

The preprint uses exact divisions for the bordered form. Here we work directly with the form left after completing the last square. This keeps the number of bits per entry small even for high precision. Put $D=\mathop{\mathrm{lcm}}(1,\dots,43)$. At parameter $T/Q$ and level $X/Q$ form the Hermitian array

$$
 (n+1)TQD\left(\frac XQ I-A_n-\frac TQ K_n
                 -\frac{Q}{(n+1)T}\mathbf 1\mathbf 1^*\right).
$$

All entries are Gaussian integers. The scalar is positive. Positive definiteness gives $f_n(T/Q)<X/Q$. A negative value on one vector gives the reverse strict comparison.

To eliminate a variable with diagonal entry $p>0$ and row $r$, complete its square. The correction to entry $i,j$ is $\overline{r_i}r_j/p$. Truncate each real and imaginary part towards zero, retaining Hermitian symmetry. If $k$ variables remain, the change in the value of the residual form at $z$ has magnitude at most

$$
 2\sum_{i,j}|z_i||z_j| \le 2k\sum_i|z_i|^2.
$$

For an upper test, subtract $2k$ from the remaining diagonal to make the test harder. If the resulting form is positive definite, the exact residual is positive definite. For a lower test, add $2k$ instead. If the result has a negative value, so does the exact residual, and choosing the eliminated variable to cancel its square gives a negative value for the original form. Continue while the pivot is positive. At the final coordinate check the requested strict sign. No estimate on the accumulation of previous errors is needed, since every step is a one-sided implication. The proof of this operation is in [PencilSound.lean](../lean/WeightedHilbert/PencilSound.lean).

## Where the candidate comes from

This part may be replaced by any search. For each length solve $(xI-A_n-tK_n)v=\mathbf1$ approximately and write $R_n=\sum v_j-(n+1)t$. At the desired solution the two residuals vanish by Section 8.1. On a neighborhood where the systems are invertible, differentiating the equations gives

$$
\partial_x R_n=-\sum |v_j|^2,\qquad
\partial_t R_n=\sum h_j|v_j|^2-(n+1).
$$

These are the two columns of a two-variable Newton iteration. The script rounds intermediate entries to integers on a common scale and uses guard digits. The search uses no eigenvalue routine and its convergence is never an assumption in the proof.

## Lean and a second check

[Precision.lean](../lean/WeightedHilbert/Precision.lean) proves the implication for arbitrary integers satisfying the tests. [HundredChecks.lean](../lean/WeightedHilbert/HundredChecks.lean) and [Hundred.lean](../lean/WeightedHilbert/Hundred.lean) verify the 100-place interval by kernel reduction. The identification of this minimax value with the sharp constant uses the separate upper-bound proof. The optional 100-place refinement can be checked on its own.

```sh
cd lean
lake build WeightedHilbert.Hundred
```

The [second Python calculation](../secondary/hundred.py) uses exact fraction-free elimination of the bordered forms, with a parameter rounded to 100 places and additional comparisons on both sides. It gives the same interval. The [two-list calculation](../anc/pair.py) gives the first forty places of the lower endpoint directly from the insertion inequality.

