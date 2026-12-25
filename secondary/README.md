# A second check with the Python standard library

This directory verifies the calculations needed for the sharp constant, including the active lengths. It shares the four text files under [anc](../anc) with the preprint's checker and implements the estimates a second way. The analytic argument is the one in [the preprint](../hilbert.pdf). The optional test for the algebraic degree is a separate command.

## Run it

Use Python 3.12 or later with assertions enabled. From the top of the repository run either command.

```sh
python3 secondary/verify.py
python3 secondary/verify.py --fast
```

The first run needs only Python. The second compiles a short local loop in [dot.c](dot.c) with `cc` on a system supporting `__int128`. It replaces just the long scalar products. Before calling C, [dot.py](dot.py) checks that there are at most $4096$ terms and every factor has absolute value below $2^{57}$. Even the sum of the absolute values is then below $2^{126}$. Python reconstructs the signed result from its two 64-bit halves.

The driver starts fresh interpreters in a temporary directory with site packages disabled. There is no network access. The [standard-library run](../logs/secondary.txt) took about two hours on the reference system. The [run with the C loop](../logs/fast.txt) took about fourteen minutes. Pauses of several minutes can occur between progress messages.

To check the real-root isolation and the degree in Appendix A using the standard library, also run

```sh
python3 -BES anc/algebra.py
python3 -BES secondary/degree.py
```

The first uses the main article’s integer sign routine. The `-S` flag keeps site packages out of both calculations. The second implements the modular test independently. It reduces the two arrays by paired row and column operations, expands leading determinants along their last columns, computes resultants by the Euclidean algorithm, uses Lagrange interpolation and performs the four gcds and the final polynomial modular power for each of the two variables. A polynomial is a list in ascending order. For fast multiplication, coefficients are stored as base $2^{64}$ digits of one integer, with the bound against carries checked explicitly. The [degree guide](../docs/degree.md) explains a third route used by Lean.

## Reading the code

### The crossing

[hundred.py](hundred.py) uses the fraction-free method of Section 4.1. Let $c,L$ now be the rational numbers denoted by `c/Q` and `L/Q` in that file, and put $\epsilon=10^{-100}$, $d=10^{-30}$. For both lengths the first two signs show $L<f_n(c)<L+\epsilon$. The next two signs give $f_{42}(c-d)<L$, $f_{43}(c+d)<L$ and $f_{42}(c+d),f_{43}(c-d)>L+\epsilon$. As in Lemma 4.1, convexity confines the minimum to $(c-d,c+d)$ and gives $L<\mu<L+\epsilon$. The wider intervals in [interval.py](interval.py) contain this box.

### Elementary functions

[arith.py](arith.py) encloses $\pi$ using Machin's formula and two alternating series with the next-term bounds. For logarithms reduce to $1\le r\le2$ by inversion and powers of two. With $z=(r-1)/(r+1)\le1/3$,

$$
 0\le \log r -2\sum_{j=1,3,\ldots,79}\frac{z^j}{j}
 \le \frac{3}{81\cdot3^{81}}<2^{-120}.
$$

The sums use directed integer arithmetic with unit $1/S=2^{-120}$. If $u=\lfloor Sz\rfloor$ and $q=\lfloor u^2/S\rfloor$, then $q\le Sz^2<q+2$. Rounding outwards at both ends bounds every term.

For a step of height $k/N$ with $N=2^{90}$, a floating point calculation proposes an integer $h$ with $F(k/N)\le h/N$. To accept it we prove

$$
 \exp(-k/N)+\exp(-h/N)\le1.
$$

Start from $\exp(-1/N)\le N/(N+1)$ and square successively, rounding up in units of $2^{-192}$. For each group of sixteen consecutive binary places, store upper bounds for the products over all subsets. Six entries suffice for any integer below $2^{96}$. Two products of six integers are compared with $2^{1152}$. No accuracy assumption on the proposal enters this comparison.

### The ordinary strings

[decode.py](decode.py) checks the 1,954 lists. It recovers the two endpoint labels and the side of the mark for each of the 4,977 rows. The four outward labels $0,1,2,3$ in the paper are encoded by $0,-1,61,-5$. [stepdata.py](stepdata.py) enumerates placements of the mark on every internal gap at lengths 33 through 55, including when an end label is nonzero. In the latter case it also allows the mark at that end. This gives a larger family of checks, with 6,415 directed pairs before separating the ranges of the ratios. The two orientations and the repeated middle row of length 62 have the same meaning as in Section 9.

[expand.py](expand.py) proposes the integers. The tests on all 9,954 step functions include positivity, comparison of the two functions in each row, the end conditions and bounds on both costs. The step areas and mean kernels are rounded upwards in units $2^{-42}$ and $2^{-32}$ respectively, as in Appendix D.

[ordinary.py](ordinary.py) substitutes $y=(l+rX)/(1+X)$ in the difference of the two sides of each test, clears positive denominators and recovers the coefficients of a polynomial of degree at most six. If $p$ is such a polynomial, then

$$
720\thinspace p(X)=\sum_{j=0}^{6}p(j)(-1)^{6-j}\binom{6}{j}
                    \prod_{0\le i\le 6,\ i\ne j}(X-i).
$$

This follows by evaluating both polynomials at $0,\ldots,6$. The program checks every coefficient for nonnegativity. The seven sampled values by themselves would give no sign guarantee between the samples. Bisections leave 1,662 intervals. At the jump the interval on the left gives the actual value.

### The regular strings

Use the variable level of Appendix C at lengths 42 and 43. At each other regular length the level is fixed at $3.1581133$. [masses.py](masses.py) truncates the box centers to 24 decimal places and solves the linear system by exact elimination. For this approximate system $Q_0v^0=\mathbf 1$, it tests $Q_0-10^{-6}I>0$, substitutes the solution into the original equations and checks $\Vert v^0\Vert_2<20$. Throughout the box the diagonal entries change by less than $10^{-22}$. Hence

$$
 \Vert v-v^0\Vert_2\le \frac{20\cdot10^{-22}}{10^{-6}-10^{-22}}<10^{-14},
 \qquad \big||v_i|^2-|v_i^0|^2\big|<41\cdot10^{-14}.
$$

At the two active lengths the equality for the sum of the entries is the exact argument in Section 8.1. The small program [mixture.py](../checks/mixture.py) uses these same enclosures to verify the interval for the limiting proportion in Section 10.2. From the repository root run `python3 -BES checks/mixture.py`. It rounds printed interval endpoints outwards.

[moments.py](moments.py) uses the same 608 intervals as Appendix C. On each interval $[z-h,z+h]$ remove the singular term $-2\log v$ below 1 and integrate that term exactly. For the remaining smooth function $k$, Taylor's formula and the nonnegative weights give

$$
 \int_{z-h}^{z+h}\frac{1\pm(v-z)/h}{2}\thinspace k(v)\thinspace dv
 \in h k(z)\pm\frac{h^2}{3}k'(z)+\frac{h^3}{6}k''([z-h,z+h]).
$$

The enclosure of $k''$ is obtained by differentiating the denominators in Section 8.2 twice, with the set of later points fixed on each open interval. Using the endpoints in this enclosure means taking limits from within the interval.

### A different proof for small $y$

The proof of Appendix C.2 in the preprint uses a logarithmic derivative. This second program only uses integrals of the individual functions $K_i$. Here are the details.

For $i^*=n+1-i$ put

$$
 B_i=\int_0^\infty(K_i+K_{i^\ast})(v)\thinspace dv,\qquad
 C_i=2\int_0^\infty v(K_{i^\ast}-K_i)(v)\thinspace dv .
$$

The difference must be taken before integration. In fact, with $M=\sum m_i$,

$$
 \frac{m_i}{v^2}-\frac{m_iM}{v^4}
 \le\frac{m_i}{v^2+M}\le K_i(v)\le\frac{m_i}{v^2}.
$$

Use $x/(1+x)\le\log(1+x)\le x$ in Section 8.2. Every later point is at distance at least $v$. Consequently, beyond $V=2^{18}$ the error in replacing the two tails of $B_i$ by $2m_i/V$ is at most $2m_iM/(3V^3)$. The error in ignoring the tail of $C_i$ is at most $2m_iM/V^2$ since $m_{i^*}=m_i$. The exact sum satisfies $\sum_i B_i=2\pi E\le(n+1)D$ by the telescoping identity of Section 8.2.

We use the following estimate for the two kernels in $J_i$.

$$
 J_i(y)\le B_i+C_i y+\frac{20}{3}m_iM y^3.
$$

Indeed, after subtracting the first two terms on the right the multipliers of $K_i,K_{i^*}$ are, with $u=yv$,

$$
 r_+(u)=(1+u)^{-2}-1+2u,\qquad
 r_-(u)=f(u)-1-2u ,
$$

where $f(u)=(1-u)^{-2}$ for $u<1/2$ and $0$ otherwise. The first elementary integral in Appendix C.2 says that the integral of $(r_++r_-)/u^2$ on the positive half-line vanishes. We may thus subtract $m_i/v^2$ from **both** functions without changing the answer. Now $r_+$ is nonnegative, as is $r_-$ below $1/2$. By the pointwise bound on $K_i$ the only possible positive contribution is bounded above by

$$
  m_iM\int_{1/(2y)}^\infty(1+2yv)v^{-4}\thinspace dv=\frac{20}{3} m_iM y^3.
$$

For $0<y\le 1/200$ the test is $(1-y)\mathcal B_1(y)\le D$. The recursion in Section 8.2 gives

$$
 \mathcal B_1(y)=\frac{D}{1+ny}
     +\sum_{i=1}^n\frac{y}{(1+(i-1)y)^2}J_i\left(\frac{y}{1+(i-1)y}\right).
$$

After inserting the estimate for $J_i$, multiply the test by $(1+ny)/y$ and move the terminal term to the right. Write $a_0=(n-1)/2$, $L_0=1+a_0$, $v_i=i-1-a_0$ and $t=y/(1+a_0y)$. It suffices to bound the following expression by $(n+1)D$.

$$
 (1-L_0^2 t^2)\sum_i\left(
 \frac{B_i}{(1+v_it)^2}+\frac{C_i t}{(1+v_it)^3}
    +\frac{20m_i M t^3}{3(1+v_it)^5}\right).
$$

Pair reflected indices. The quantities $B_i,m_i$ are even and $C_i$ is odd in $v_i$. For $y\le1/200$ we have $t\le1/216$ and $b=v_i^2t^2\le(27/227)^2<1/70$. Use $1-L_0^2t^2\le 1-b$. The even average of $(1\pm v_it)^{-2}$ is $1+b(3-b)/(1-b)^2$, so after multiplication it is at most $1-L_0^2t^2+3.03b$. The absolute odd part of the third powers of the reciprocals, after the same multiplication, is at most $|v_i|t(3+b)/(1-b)^2\le3.11|v_i|t$. The corresponding even part for the fifth powers is at most $(1+10b+5b^2)/(1-b)^4\le1.22$. Thus the sum is at most $\sum B_i-t^2\Delta$, where

$$
 \Delta=\sum_i\left((L_0^2-3.03v_i^2)B_i-3.11|v_i C_i|\right)-0.038 M^2 .
$$

The scalar bounds are checked in [regular.py](regular.py), and the moments give $\Delta>500$ at all 23 lengths. This proves the entrance inequality at small arguments. The alternative reduction is also proved in [RegularEntranceFast](../lean/WeightedHilbert/RegularEntranceFast.lean).

### The remaining tests

[kernels.py](kernels.py) bounds the integral kernels on the 4,352 parameter intervals of Appendix C.3. In the outward derivative term it adds 1 to $(1-z)/(1+z)^3$, then subtracts the corresponding integral after taking the scalar products. This keeps the factors nonnegative. Rounding is outwards in units $2^{-48}$. For estimates from below on a whole cell the code takes the maximum with zero. The fixed-parameter lower bounds before taking ranges are already nonnegative. Indeed $y(r-l)\le(1+yl)/32$ on the outward side, and $y(r-l)\le1/32$ on the inward side. The outward shifted derivative kernel is at least $26/27$. On the inward side both kernels are at least one, and the larger chord error is at most $6(3+1/2)2^5/(8\cdot32^2)<1$. For the outward value kernel the error is at most $6/(8\cdot32^2)(1+yl)^{-2}$, less than its smaller endpoint value. These bounds also justify the clipping when combining intervals of parameters.

Finally [regular.py](regular.py) implements the recurrence of Appendix C.3. It works in increasing order of the parameter intervals and in decreasing order of the indices. This is possible because $y/(1+y)\le y$. The script checks the inequalities needed in the argument. Its printed margins can differ from those obtained by the higher-order Taylor calculation in the preprint.
