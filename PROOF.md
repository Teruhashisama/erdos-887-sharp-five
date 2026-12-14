# Five divisors near the square root: the sharp bound for Erdős #887

**Teruhashisama, 14 December 2026**

**Theorem.** For each fixed $C>0$, all sufficiently large positive integers $n$ have at most five divisors in $(\sqrt n,\sqrt n+C n^{1/4})$. This bound is sharp by the [existing formalized family with at least five divisors](https://github.com/mnn31/erdos-lean/blob/5cb725981b3ad137103ef908eb6ecff9e7ed9bdf/ErdosLean/Erdos887.lean#L538).

## 1. Six divisors give a surface

Suppose $d_1<\cdots<d_6$ are divisors in the interval. Let $a_i=d_i+n/d_i$ and $b_i=d_i-n/d_i$. The $a_i$ increase strictly and

$$a_i^2-b_i^2=4n,\qquad 0<a_i-2\sqrt n=\frac{(d_i-\sqrt n)^2}{d_i}<C^2.$$

The integer shifts $s_i=a_i-a_1$ therefore range over finitely many tuples $0=s_1<s_2<\cdots<s_6<C^2$. Fix one tuple. With $x=a_1$ and $N=b_1^2$, we have

$$b_i^2=N+2s_ix+s_i^2,\qquad x=\frac{b_2^2-b_1^2-s_2^2}{2s_2},\qquad n=\frac{x^2-N}{4}.$$

Eliminating $x$ and homogenizing gives the intersection $X\subset\mathbb P^6$ of the four quadrics

$$s_2b_i^2-s_i b_2^2+(s_i-s_2)b_1^2-s_2s_i(s_i-s_2)z^2=0 \qquad (3\le i\le6).$$

It is nonempty over $\mathbb C$: take $z=1$ and $b_1=b_2=0$, then choose the other squares. For the Jacobian rank, use the diagonal $b_i$ columns for rows with $b_i\ne0$, $i\ge3$. If $b_k=0$ is the only remaining row, it is nonzero because $b_1,b_2,z$ cannot all vanish. If $b_k=b_l=0$, the equations give

$$b_1^2=s_ks_lz^2,\qquad b_2^2=(s_k-s_2)(s_l-s_2)z^2.$$

Here $z,b_1,b_2$ are nonzero. Their minor in the $b_1,b_2$ columns is $4b_1b_2s_2(s_l-s_k)\ne0$, and a third vanishing $b_j$ would give a different value for $b_1^2$. Thus $X$ is a smooth complete intersection surface. It is geometrically connected, hence geometrically integral, and adjunction gives $K_X=\mathcal O_X(1)$.

## 2. From rational points to Laurent polynomials

Apply [OpenAI’s truncated Vojta theorem](https://raw.githubusercontent.com/openai/math/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L238-L249) to $X$ with empty boundary, degree bound one, $A=K_X$ and $\epsilon=1/2$. The rational points outside the proper closed exceptional set have bounded $K_X$-height. Since $K_X$ is ample, Northcott’s theorem makes this set of points finite. Thus $X(\mathbb Q)$ lies in a proper closed subset. If our fixed tuple produced infinitely many $n$, infinitely many of the corresponding integer points in $z=1$ would lie on one curve in that subset. The curve can be taken geometrically integral and defined over $\mathbb Q$: otherwise its distinct conjugates would intersect it in only finitely many points.

Outside its singular points, the integral points lift to rational points on the normalization and remain integral outside a fixed finite set of primes. Indeed, the normalization over the affine chart is finite, and its coordinates are integral over the original coordinate ring after inverting finitely many primes. By Siegel's theorem, the smooth projective normalization has genus zero and at most two points over $z=0$. Over $\mathbb C$ we may put those points in $\{0,\infty\}\subset\mathbb P^1_t$. The coordinates $b_i$, and hence $x,N$, are Laurent polynomials satisfying

$$b_i^2=N+2s_ix+s_i^2,\qquad Y=x^2-N\not\equiv0.$$

Here $Y$ is nonzero because $Y=4n>0$ at the selected integer points. If $(x,N)$ were constant, all $b_i$ would be constant as well. We now rule out such a Laurent-polynomial curve.

## 3. A ramification bound and its equality case

**A preliminary observation.** A nonconstant Laurent polynomial $f$ has at most two finite values whose preimages in $\mathbb C^\times$ all have even multiplicity. If $D=\deg f$ as a map $\mathbb P^1\to\mathbb P^1$ and $a$ is its number of poles, the pole fiber contributes $D-a$ to ramification. Each of the $r$ finite fibers contributes at least $(D-\delta_j)/2$, where $\delta_j$ counts its points in $\{0,\infty\}$. Since $\sum_j\delta_j\le2-a$, Riemann–Hurwitz gives $(r/2-1)D\le a/2-1\le0$.

If $x$ is constant, the six shifts give at least three distinct constants $2s_ix+s_i^2$; applied to $N$, the observation gives a contradiction. For nonconstant $x$, let $E$ be the normalized projective curve given by

$$g(s,t)=s^2+2x(t)s+N(t)=(s+x(t))^2-Y(t)=0.$$

We allow two components when $Y$ is a square in $\mathbb C(t)$. The projection to $t$ has total degree two. If $s$ is constant on one component, say $s=c$, then $g=(s-c)(s+c+2x)$. The squares $g(s_i,t)$ for $s_i\ne c$ give at least five distinct finite values of $2x$ with even multiplicities in $\mathbb C^\times$: multiplication by the nonzero constant $s_i-c$ does not change zero orders. Thus the projection to $s$ is nonconstant on each component.

For $e=0,\infty$, let $p_e$ be the maximum pole order of $x,N$ at $e$, or zero if neither has a pole. A generic finite $s$ gives $g(s,t)$ of order $-p_e$ at each end and is not a value of $s$ at any point above the ends. Its zeros in $\mathbb C^\times$ give the degree $M=p_0+p_\infty>0$ of the projection to $s$. Let $V,U$ count the distinct zeros of $Y$ in $\mathbb C^\times$ of odd and positive even multiplicity, respectively. Then

$$V+2U\le -\operatorname{ord}_0(Y)-\operatorname{ord}_\infty(Y)\le2M.$$

If $b$ of the two ends are branch values for the projection to $t$, Riemann–Hurwitz for that projection gives $\sum(2g(E_j)-2)=V+b-4$, summed over the components $E_j$. There are $4-b$ points above the ends. Let $A_\infty$ be the number of poles of $s$, and let $A_i$ count the points above the ends with $s=s_i$. The monic equation for $s$ precludes poles over $\mathbb C^\times$, so

$$A_\infty+\sum_i A_i\le4-b.$$

We bound the unramified points of the projection to $s$ in the six fibers $s_i$:
- At $t\in\mathbb C^\times$ with $Y(t)\ne0$, the other root is distinct, so the order of $s-s_i$ equals the positive even order of $g(s_i,t)=b_i^2$.
- At an odd-order zero of $Y$, the even order of $g(s_i,t)$ forces $2j<\operatorname{ord}_tY$, where $j=\operatorname{ord}_t(s_i+x)$. On the double cover, $s+x$ has order $\operatorname{ord}_tY$, while $s_i+x$ has order $2j$. Their difference therefore has positive even order in the fiber.
- At an even-order zero of $Y$, only one $s_i$ can occur there, namely $-x(t)$, and there are at most two points over that zero.

Hence the six fibers have at most $2U+\sum_i A_i$ unramified points in total. A point of index $e\ge2$ contributes $e-1\ge e/2$ to ramification, so the six fibers contribute at least $3M-U-\frac12\sum_i A_i$. The pole fiber contributes $M-A_\infty$. Riemann–Hurwitz for the projection to $s$ now gives

$$V+b-4\ge2M-U-A_\infty-\tfrac12\sum_i A_i.$$

The boundary bound implies $2M\le V+U$. But $V+U\le V+2U\le2M$, so every inequality is an equality. In particular $\sum_i A_i=0$ and $A_\infty=4-b$. Also $\operatorname{ord}_e(Y)=-2p_e$ at both ends, since their sum reaches the pole-order bound. These orders are even, hence $b=0$ and $A_\infty=4$.

In fact each end supports at most one pole of $s$. If $p_e=0$, both roots of the monic equation are regular. Otherwise the order of $Y=x^2-N$ forces $x$ to have pole order $p_e$, since $N$ has pole order at most $p_e$. The sum of the two meromorphic roots is $-2x$, so one has pole order at least $p_e$. Their product is $N$, ruling out a pole on the other root. Thus $A_\infty\le2$, a contradiction.

The contradiction excludes infinitely many $n$ at any fixed tuple. There are only finitely many tuples for each $C$, proving the theorem.

## Scope and credits

The proof uses the publicly released truncated Vojta theorem for nondensity, without assuming a separate Bombieri–Lang conjecture. The [independent audit](https://math.mit.edu/~drew/vojta/) reports that the upstream solutions passed the kernel replays and statement comparisons. Its stricter `lake comparator` check rejected an auxiliary proof-term mismatch, not a change in the theorem statement. We do not give an effective threshold in $n$.

The lower bound comes from m-czech's infinite family, credited in the [Formal Conjectures problem file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/887.lean). The upper bound was developed with AI assistance. The [Lean check](Lean/Bookkeeping.lean) verifies the integer and order bookkeeping in Section 3, treating the geometric inequalities and valuation laws as inputs. It is not an end-to-end formalization. No priority claim is made.
