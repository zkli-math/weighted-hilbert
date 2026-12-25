# Why both degrees are 1890

The value $\mu$ of the two-curve minimax problem and its unique minimizing parameter $a$ generate the same degree-1890 extension of the rationals. There are two independent proofs. Neither needs the estimates for arbitrary spacings. To identify this number with the sharp constant for arbitrary finite sets, one also needs the upper bound.

## Short proof in the preprint

Appendix A describes an even polynomial $R(X)=G(X^2)$ over the rationals. A root comes from a common parameter for the two bordered determinants. The sum of the column numbers minus the sum of the row numbers in the Sylvester determinant is $43\cdot44=1892$. The coefficient of $t^0$ in each polynomial is a derivative, so row zero saves another two degrees. The formal version is in [ResultantWeights](../lean/WeightedHilbert/ResultantWeights.lean) and [ResultantDegree](../lean/WeightedHilbert/ResultantDegree.lean).

With `python-flint` installed, run the following command at the top level.

```sh
python3 anc/verify.py --only degree
```

Modulo 8513, take $i=1203$. The calculation interpolates $G$ at 946 points, checks a further value and proves irreducibility by four gcds and one modular power. It uses no approximate zeros or polynomial factorization. For the polynomial in the level the constant and leading coefficients are 1243 and 2801 modulo this prime. Interchange the two variables and remove the factor $t$ at zero. The second interpolation is at the 946 nonzero squares of $1,\ldots,946$. With the normalization in the paper the resulting polynomial in $t$ has constant and leading coefficients 2772 and 7735. The same irreducibility test proves $[\mathbb Q(a):\mathbb Q]=1890$. At level $\mu$ the two specialized polynomials have just one common root, and it is simple. Their monic greatest common divisor over $\mathbb Q(\mu)$ is $t-a$. Thus $a\in\mathbb Q(\mu)$, whence equality of fields by dimension. The separate `--only algebra` test concerns isolation of the real zero in the article. Lean uses [a single coordinate change at each length](cells.md) to establish the required signs. An alternative that uses Python integers and the standard library for the modular calculation is `python3 -BES secondary/degree.py`.

## Lean proof using a different prime

The result is [`answer_degree`](../lean/WeightedHilbert/Degree.lean). To check this result on its own after setting up Lean, run `lake build WeightedHilbert.Degree` from `lean/`. This target uses neither `native_decide` nor Python.

### Eliminate the parameter

For $n=42,43$ let $r_j=j(n+1-j)/(n+1)$ and adjoin one index $\infty$ to $1,\dots,n$. In the notation of Section 4 the level is $X$ and the common parameter is $t$. Adjoin a coordinate $u_\infty=-i\sum_{j=1}^n u_j/((n+1)t)$. Define $D_j=r_j$, $D_\infty=0$, and let $A$ have zero diagonal and entries

$$
 A_{jk}=\frac{r_j}{j-k},\quad
 A_{j\infty}=r_j,\quad
 A_{\infty k}=\frac1{n+1}.
$$

Then the equations at the active lengths take the form

$$
 (X D_j-t)u_j=i\sum_k A_{jk}u_k.
$$

In [DegreeBlocks](../lean/WeightedHilbert/DegreeBlocks.lean) each $D,A,t$ has been multiplied by $43\cdot44\cdot42!$ to work over the integers. The level is the same. Use primes for the second system. Multiply the first equation by $v_l$ and the second by $u_j$ and subtract. The $43\cdot44$ numbers $w_{jl}=u_jv_l$ solve

$$
 X(D_j-D'_l)w_{jl}-i\left(\sum_k A_{jk}w_{kl}-\sum_m A'_{lm}w_{jm}\right)=0.
$$

A nonzero solution forces the determinant $P(X)$ to vanish. This step works over the complex numbers and over any field with a square root of $-1$. See [DegreeTensor](../lean/WeightedHilbert/DegreeTensor.lean).

The entry at the intersection of row and column $o=(\infty,\infty)$ is zero. The rest of that row and column is independent of $X$. Multiply both by $X$. This multiplies the determinant by $X^2$ and leaves every entry at most linear, proving $\deg P\le1890$. The coefficient of $X^{1890}$ is the determinant of the new matrix of linear coefficients. In the field below every $D_j-D'_l$ away from $o$ is nonzero. In its nullspace all coordinates with neither index infinite vanish. Those with one infinite index must equal $i w_o$. The last equation then reads $(42\cdot44-43\cdot43)42!\thinspace w_o=0$. Thus this coefficient survives reduction. See [DegreeAffine](../lean/WeightedHilbert/DegreeAffine.lean) and [DegreeHead](../lean/WeightedHilbert/DegreeHead.lean).

### Supply a root of large degree

Take $p=196321861$, $s=53408186$, $c=132414167$ and $d=1890$. Lean checks primality and the relations

$$
 s^2=-1,\qquad p-1=103874d,\qquad c^{103874}=\omega=141436750\pmod p.
$$

The $d$ powers $\omega^j$, $0\le j<d$, are distinct. For a root $y$ of $Y^d-c$ in the algebraic closure we have $y^p=\omega y$. In particular $y$ has degree $d$. The witness in [DegreeSeed](../lean/WeightedHilbert/DegreeSeed.lean) consists of polynomials of degree less than $d$ for a level $Z$, a parameter and both vectors. Both added coordinates are 1. The coefficient of $Y$ in $Z$ is 25390813. The numbers $Z(\omega^j y)$ are therefore distinct. Indeed equality for two exponents would give a polynomial of degree less than $d$ vanishing at $y$, and comparing its linear coefficient gives equality of the exponents. Thus $Z(y)$ also has degree $d$. See [DegreePrime](../lean/WeightedHilbert/DegreePrime.lean) and [DegreeOrbit](../lean/WeightedHilbert/DegreeOrbit.lean).

Lean verifies directly that both systems hold at this level over the finite field extension. The parameter used in this test need have no specified relation to the real one. The integer polynomial $\mathop{\mathrm{Re}}P+s\mathop{\mathrm{Im}}P$ vanishes at the real value $\mu$, since both parts vanish there. Modulo $p$ it specializes to the determinant just checked, with $i$ represented by $s$. Its degree is at most $d$, and its nonzero reduction has a root of degree at least $d$. Gauss's lemma now shows that $\mu$ has degree exactly $d$. See [DegreeReduction](../lean/WeightedHilbert/DegreeReduction.lean) and [DegreeLift](../lean/WeightedHilbert/DegreeLift.lean).

### Eliminate the level instead

[ParameterPencil](../lean/WeightedHilbert/ParameterPencil.lean) reuses the same two vectors. Multiply the equation in the first index by $D'_l v_l$ and that in the second by $D_j u_j$. Subtract them to get

$$
 t(D_j-D'_l) w_{jl}
 +i\left(D_j\sum_m A'_{lm}w_{jm}-D'_l\sum_k A_{jk}w_{kl}\right)=0.
$$

Both the row and the column at $o=(\infty,\infty)$ now vanish. Restore the entries in that row and column from the previous determinant and replace $w_o$ by zero. The restored row holds by the earlier equation at $o$, since the corner entry vanishes there. The restored column contributes nothing. The vector is still nonzero, since for $t\ne0$ a solution supported on the added coordinate would vanish. The diagonal and these two restored lines are the only entries used in the earlier leading coefficient calculation, so the new determinant has exactly the same leading coefficient.

The linear coefficient of the polynomial for the negative of the scaled parameter modulo $196321861$ is 1188132. The same orbit argument gives the full degree. [ParameterDegree](../lean/WeightedHilbert/ParameterDegree.lean) removes the nonzero rational scale. [ParameterField](../lean/WeightedHilbert/ParameterField.lean) checks that every conjugate of $a$ over $\mathbb Q(\mu)$ would be another common parameter at the same level. The real-root tests exclude this. [NumberField](../lean/WeightedHilbert/NumberField.lean) concludes that the two fields coincide. These checks use kernel reduction.

### Check a row with integers

[DegreeChecks](../lean/WeightedHilbert/DegreeChecks.lean) uses kernel reduction. The data store the negative of the scaled parameter. All entries in the equations can therefore be represented by nonnegative coefficients by reducing scalar multipliers modulo $p$. The computation multiplies polynomials as integers in base $2^{160}$. Lean checks the 32-bit bounds on all input digits and proves that every coefficient of a row before reduction is below $2^{112}$. The degree is less than $2d$. Fold the high part into the low part using $Y^d=c$ and check divisibility by $p$ coefficient by coefficient, using bounds on the quotient digits so there are no hidden carries. The general argument is in `DegreeRadix`, `DegreePacking`, `DegreeFold` and `DegreeRow`.

To reproduce the **discovery** of the proposed data, run `python3 lean/tools/make_degree.py` on a copy of the repository with `python-flint` installed. The program interpolates the resultant at this larger prime, recovers the two vectors using repeated applications of a linear map, and changes to the binomial basis. It rewrites `DegreeSeed.lean`. The Lean proof does not assume that this algorithm works. In particular, Lean does not trust the computed resultant or the basis conversion. Finally [Irreducible](../lean/WeightedHilbert/Irreducible.lean) matches the degree of the minimax value to the degree bound for the exact resultant in the paper. The isolation proof shows that the resultant is nonzero. Therefore the resultant is the minimal polynomial up to a nonzero rational factor. This last step also uses only kernel-checked proofs.
