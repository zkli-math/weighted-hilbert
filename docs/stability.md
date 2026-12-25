# How the two lengths share the weight

[Preprint, Section 10](../hilbert.pdf) · [Formal statements](../lean/WeightedHilbert/Announcement.lean) · [Numerical record](../logs/mixture.txt)

Write $\mu=C_\ast$. Suppose that $x_1<\cdots<x_N$ are real, $N\ge2$, the coefficients $u_j$ are complex and some $u_j$ is nonzero. Write $b_j$ for the nearest spacing, $w_j=|u_j|^2/b_j$ and $W=\sum w_j$. Use the original points, including the ones at which the coefficient vanishes.

There are three ways to look at data close to equality. Each concerns the **weighted mass** $W$. One can add arbitrarily many points of weight zero far away, so a statement about the number of points would have a very different meaning.

## Where is the weight?

Mark a block $[l,r]$ if all the following tests pass.

* $r-l+1$ is 42 or 43, $l>1$ and $r<N$.
* $b_{l-1}<3b_l/16$ and $b_{r+1}<3b_r/16$.
* On each pair of neighbors inside the block the smaller spacing is strictly greater than $15/16$ of the larger one.

The blocks are disjoint. Let $W_n$ be the total weight in all the marked blocks of length $n$ and put $W_0=W-W_{42}-W_{43}$. Define the loss $\Delta=\mu W-|H_X(u)|$. Then

$$
 (\mu-3.1581133) W_0\le\Delta.
$$

In particular choose an index at random with probability $w_j/W$. As $\Delta/W$ goes to zero the probability of missing the blocks goes to zero too.

## How much of each kind is needed?

Let $a$ be the crossing in the [two-curve formula](../README.md). Put

$$
 d=f'_{42}(a)-f'_{43}(a), \qquad
 \omega=-f'_{43}(a)/d,\qquad
 g_p(t)=p f_{42}(t)+(1-p) f_{43}(t).
$$

Then $d>0$ and $g'_\omega(a)=0$. The probability of finding oneself in a block of length 42 tends to $\omega$. The probability for length 43 tends to $1-\omega$.

One can ask for the best constant $C(p)$ when $W_{42}=p W$ is prescribed exactly. For $p$ in an open interval about $\omega$, Section 10.3 proves

$$
 C(p)=\min_{t>0} g_p(t), \qquad
 \lim_{p\to\omega}\frac{\mu-C(p)}{(p-\omega)^2}
 =\frac{d^2}{2B},\qquad B=g''_\omega(a)>0.
$$

The same supremum results if one also requires $W_{43}=(1-p)W$. The exact formula is local. For every $0\le p\le1$, the paper gives a uniform inequality $\Delta\ge c_0 W(p-\omega)^2+(\mu-3.1581133)W_0/2$ with some absolute $c_0>0$. The asymptotic coefficient $d^2/(2B)$ is not asserted to work for $c_0$.

## What does a typical block look like?

On a marked block $I=[l,r]$ write $W_I=\sum_{j\in I} w_j$ and $n=r-l+1$. Let $v$ solve the system of Section 8 at $t=a$ and level $\mu$ for this length. Write $M=\sum_i |v_i|^2$. The contribution from a block of positive weight to the left side of Proposition 10.4, divided by its weight, is

$$
 e_I=
 \sum_{j=l}^{r-1}\left(1-\frac{\min(b_j,b_{j+1})}{x_{j+1}-x_j}\right)
 +
 \sum_{i=1}^n
 \left(\sqrt{\frac{w_{l+i-1}}{W_I}}-\frac{|v_i|}{\sqrt M}\right)^2.
$$

Both terms use the **original** data. Including the gap in the denominator of the first term matters. For example, there can be a very large gap between two pairs of points with spacing 1, even though all four nearest spacings are the same.

The estimate is $\sum_I W_I e_I\le K\Delta$. Zero-weight blocks contribute zero. One may take $K=10^{18}$ by `Paper.stability`. Thus the probability that the chosen point lies in a block with $e_I>\varepsilon$ is at most $K\Delta/(\varepsilon W)$. If $e_I$ tends to zero, each gap in the block divided by either of its two nearest spacings tends to 1. Since there are at most 42 gaps, normalizing the first gap to 1 makes all the others tend to 1 too. The second term controls the individual weight fractions. This estimate concerns magnitudes and gaps. It gives no information by itself on the arguments of the coefficients.

## Checking the numerical values

Run these commands from the root with Python 3.12 or later.

```sh
python3 -BES secondary/hundred.py
python3 -BES checks/mixture.py
python3 -BES checks/curvature.py
```

The first checks the crossing interval. [mixture.py](../checks/mixture.py) then uses integer elimination and a residual estimate for the slopes. [curvature.py](../checks/curvature.py) uses a second calculation with intervals whose endpoints are integer multiples of $2^{-120}$. No numerical differentiation is needed. Here is the formula behind the latter calculation.

Let $h_i=1/i+1/(n+1-i)$ and let $Q$ have diagonal $f_n(t)-t h_i$ and off-diagonal entries $-\mathrm i/(i-j)$. Solve $Qv=\mathbf 1$. The derivative of $f_n$ equals

$$
 s=\frac{\sum_i h_i |v_i|^2-(n+1)}{\sum_i |v_i|^2}.
$$

Differentiating the system, solve $Qv'=y$ with $y_i=(h_i-s)v_i$. Differentiating the quotient gives

$$
 f_n''(t)=\frac{2\mathop{\mathrm{Re}}\sum_i\overline{y_i}v'_i}{\sum_i |v_i|^2}.
$$

Using the boxes from the crossing calculation at both lengths gives

$$
 0.5946437364895\le\omega\le0.5946437364896,\qquad
 0.000003031929263341\le d^2/(2B)\le0.000003031929263456.
$$

These additional decimals are supplied for convenience. The Lean proof and the proof in the article use the exact formula for the quadratic coefficient. The rounded values in this guide are Python calculations.

