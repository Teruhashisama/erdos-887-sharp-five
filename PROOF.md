# The sharp five-divisor bound for Erdős problem 887, conditional on weak Bombieri–Lang

**Teruhashisama · 14 December 2026 · research note**

## Theorem

Assume weak Bombieri–Lang for smooth geometrically integral projective surfaces of general type over Q: their Q-rational points are not Zariski dense. Then, for every fixed real C > 0 and every sufficiently large positive integer n (depending on C), the open interval

$$ (\sqrt n,\ \sqrt n+C n^{1/4}) $$

contains at most five divisors of n. The constant five is optimal, in view of the [existing formalized infinite family with at least five upper divisors](https://github.com/mnn31/erdos-lean/blob/5cb725981b3ad137103ef908eb6ecff9e7ed9bdf/ErdosLean/Erdos887.lean#L538), cited in the [Formal Conjectures problem file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/887.lean).

## 1. Reduction to finitely many surfaces

Suppose that six distinct divisors d_i lie in the indicated interval. Put a_i=d_i+n/d_i and b_i=d_i−n/d_i, ordering the divisors increasingly. The a_i increase strictly, and

$$ a_i^2-b_i^2=4n,\qquad 0<a_i-2\sqrt n=(d_i-\sqrt n)^2/d_i<C^2. $$

Thus the shifts s_i=a_i−a_1 range over finitely many tuples of integers with 0=s_1<s_2<⋯<s_6<C². For each fixed tuple set x=a_1 and N=b_1². Then b_i²=N+2s_i x+s_i², and x=(b_2²−b_1²−s_2²)/(2s_2). The integer tuple b determines n=(x²−N)/4 uniquely.

Homogenizing after eliminating x gives four quadrics in P⁶ with coordinates [b_1:⋯:b_6:z]:

$$ s_2 b_i^2-s_i b_2^2+(s_i-s_2)b_1^2-s_2s_i(s_i-s_2)z^2=0,\qquad i=3,4,5,6. $$

Their intersection X is nonempty over C (take z=1, b_1=b_2=0 and solve for the other squares). To check smoothness, peel off the rows with b_i nonzero using their diagonal derivatives. If just one remaining b_k vanishes, its row is nonzero since b_1,b_2,z cannot all vanish. If b_k=b_l=0 for k≠l, solving the two equations gives b_1²=s_k s_l z² and b_2²=(s_k−s_2)(s_l−s_2)z². In particular z,b_1,b_2 are nonzero, and the two rows are independent in columns b_1,b_2 since s_2(s_l−s_k)≠0. A third vanishing b_j would force two different values of b_1², so is impossible. This proves full Jacobian rank everywhere. The resulting smooth complete intersection surface is geometrically connected, hence geometrically integral. Adjunction gives K_X=O_X(8−7)=O_X(1), which is ample.

## 2. The arithmetic input

By weak Bombieri–Lang the rational points of X have proper Zariski closure. If infinitely many distinct n arose at this fixed tuple, some irreducible curve in that closure would carry infinitely many of the integral points in the chart z=1, with x²−N>0. The component can be taken geometrically integral and defined over Q: a component supporting infinitely many rational points must coincide with its Galois conjugates, since distinct curves intersect in a finite set.

Remove the finitely many singular points of the curve. Its normalization is finite, and after inverting a fixed finite set of primes the normalization and the regular coordinate functions over the affine part have a finite model over the original affine model. The lifts of the remaining integral points are S-integral: coordinates integral over the localized integer ring are in that ring when rational. Siegel's theorem therefore gives genus zero and at most two points over z=0 on the smooth projective normalization. Over C identify that normalization with P¹ and put its boundary inside {0,∞}. The affine coordinate functions b_i, and hence x,N, are Laurent polynomials. They obey

$$ b_i^2=N+2s_i x+s_i^2,\quad Y=x^2-N\not\equiv0,\quad (x,N)\text{ not constant}. $$

Indeed, the selected points have Y>0, and a constant pair would make every b_i constant.

**Scope of the arithmetic assumption.** The proof only needs the rational-point nondensity just used. If one takes [Theorem A of the 11 December 2026 OpenAI Vojta preprint](https://raw.githubusercontent.com/openai/math/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L238-L249) as input, it gives this directly with D empty, r=1, A=K_X and ε=1/2. Rational points outside the proper closed exceptional set then have bounded ample height and form a finite set by Northcott. The note does not verify the preprint's proof or claim an effective threshold for n.

## 3. Laurent polynomial lemma: six distinct shifts are impossible

Work over C. First, for any nonconstant Laurent polynomial f of degree D as a map P¹→P¹, at most two distinct finite values can have all their preimages outside {0,∞} of even multiplicity. To see this, write a for the number of poles, and δ_j for the number of boundary points over the j-th such value. Its fiber contributes at least (D−δ_j)/2 to ramification, while the pole fiber contributes D−a. Since ∑δ_j≤2−a, Riemann–Hurwitz gives (r/2−1)D≤a/2−1≤0 for r such values.

If x is constant, the shifts produce at least three distinct constants 2s_i x+s_i², so the preceding lemma applied to N gives a contradiction. Now let x be nonconstant and take the normalized projective curve E of

$$ g(s,t)=s^2+2x(t)s+N(t)=(s+x(t))^2-Y(t)=0. $$

Allow E to have two components if Y is a square in C(t). The map π_t:E→P¹ has total degree two. If s is constant, say c, on a component, then g(s,t)=(s−c)(s+c+2x(t)). For every s_i≠c this gives a square up to a nonzero constant, hence at least five distinct even-multiplicity values for 2x, impossible by the same lemma. Hence π_s:E→P¹ is nonconstant on each component.

Write p_e=max(0,−ord_e(x),−ord_e(N)) at e=0,∞ (the identically zero function contributes no pole). Let M=deg π_s, i.e. sum of degrees on the components; M≥1. A generic s gives g(s,t) of exact boundary order −p_e at each end, with all its zeros in C* and simple, away from the branch and coincidence fibers. Therefore M=p_0+p_∞. Let V and U count, respectively, the distinct zeros of Y in C* of odd and positive even multiplicity. The pole-order bound on Y gives

$$ V+2U\le Z_*(Y)=-\operatorname{ord}_0(Y)-\operatorname{ord}_\infty(Y)\le2M, $$

where Z_* counts zeros with multiplicity in C*. Let b be the number of branch values of π_t among 0,∞ (zero for a split cover). Riemann–Hurwitz for π_t gives sum(2g−2)=V+b−4, with genus summed over components. The total number of points above the two boundary points is 4−b.

Let A_∞ count the poles of s and A_i count boundary points over s_i. The function s is integral over the Laurent polynomial ring, so all its poles lie above the boundary; hence A_∞+∑A_i≤4−b. Count the unramified points of π_s in the six fibers s_i:

- Away from the zeros of Y and away from the boundary, the other root is distinct, so the order of s−s_i equals the order of g(s_i,t)=b_i². At a point in the fiber it is positive and even.
- At an odd-order zero of Y, put j=ord(s_i+x) in the t-coordinate, allowing infinity when the function is identically zero. Evenness of the order of b_i² forces 2j<ord Y. On the double cover the orders of s_i+x and s+x are then 2j and ord Y, respectively; the order of their difference is 2j. In the fiber it is positive and thus at least two.
- At a positive even-order zero, only one of the six values can occur (s_i=−x(t)), and at most two unramified points occur there, since the entire t-fiber has two points.

Thus the six finite fibers contain at most 2U+∑A_i unramified points in total. A ramified point with index e contributes e−1≥e/2. The pole fiber contributes M−A_∞. Summing these bounds in Riemann–Hurwitz for π_s gives

$$ V+b-4\ge 2M-U-A_\infty-\tfrac12\sum_i A_i. $$

As A_∞+∑A_i≤4−b, it follows that

$$ 2M\le V+U\le V+2U\le Z_*(Y)\le2M. $$

**The equality case.** Every inequality is an equality. In particular A_∞+(1/2)∑A_i=4−b, so ∑A_i=0 and A_∞=4−b. Equality Z_*(Y)=2M forces ord_e(Y)=−2p_e at **each** end. Both orders are even, so b=0 and A_∞=4.

In fact each end contributes at most one pole of s. If p_e=0 both roots of the monic equation are integral. Otherwise ord_e(Y)=−2p_e and N has pole order at most p_e, so x has pole order exactly p_e. The two roots are meromorphic at the two points over this end (the discriminant has even order). Their sum −2x has pole order p_e, so at least one root has a pole of order at least p_e. Their product N has pole order at most p_e, which rules out poles of both roots. This gives A_∞≤2, contradicting A_∞=4. The argument applies without change to a split cover.

The lemma excludes the curve from §2. There are finitely many shift tuples for any fixed C, so only finitely many n can have six or more divisors in the interval. The existing lower bound proves optimality under the stated arithmetic assumption.

## Credits and verification

The five-divisor lower bound is credited to m-czech and its cited Lean formalization. The present contribution is the upper bound, in particular exclusion of equality in the six-fiber ramification estimate. The proof is a human-readable research note developed with AI assistance. It is not an end-to-end Lean proof, and no priority claim is made.
