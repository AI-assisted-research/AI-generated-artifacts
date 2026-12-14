# Non-uniform equivalence of CDH and discrete logarithms

**Scope.** Classical, adaptive oracle reductions in cyclic groups of known prime order. We assume the Riemann hypothesis (RH) for the Riemann zeta function, as permitted in this project. The analytic input in §2 can also be obtained under a weaker zero-free half-plane hypothesis using Zhou's preprint [1].

**Conclusion.** For each prime $p$, one string of $O(\log p)$ bits suffices to reduce discrete logarithms to computational Diffie–Hellman in every group of order $p$. The reverse reduction is uniform. Thus the problems are polynomial-time equivalent with advice indexed by the order. The same conclusion holds with ordinary polynomial advice indexed by the security parameter whenever only polynomially many prime orders are possible per parameter. For unrestricted primes of a given bit length, the order-indexed theorem alone leaves the ordinary circuit question unresolved.

## 1. Statement and quantifiers

Let $G=\langle g\rangle$ have known prime order $p$, and set $\ell=\lceil\log_2 p\rceil$. Use efficient group operations and equality. Count group operations, equality tests, oracle queries and ordinary bit operations. The two functions are

$$
\operatorname{DLog}_g(g^a)=a\in\mathbb F_p,
\qquad
\operatorname{CDH}_g(g^u,g^v)=g^{uv}.
$$

An exact oracle answers every valid query correctly, including adaptively chosen queries. Advice may be chosen without a time bound. Its length and the online running time are bounded. All constants are independent of $p$, $G$, $g$ and the instance.

**Theorem 1 (order-indexed equivalence).** Under RH there exist a single deterministic oracle algorithm $R$ and an absolute constant $c$ such that

$$
\begin{gathered}
\forall p\text{ prime}\quad\exists\sigma_p\in\{0,1\}^{\le 30\ell+12}
\quad\forall G=\langle g\rangle,\ |G|=p
\quad\forall a\in\mathbb F_p,\\
R^{\operatorname{CDH}_g}(p,g,g^a,\sigma_p)=a
\quad\text{in time } O((1+\ell)^c).
\end{gathered}
$$

The same string works for every representation, generator and exponent at that order. Conversely, $\operatorname{CDH}_g$ reduces deterministically to $\operatorname{DLog}_g$ with one oracle call and no advice. Indeed, given $X=g^u$ and $Y=g^v$, return $Y^{\operatorname{DLog}_g(X)}$.

Zhou [1, Theorem 1] states the forward reduction in randomized expected polynomial time. Sections 2–3 give a proof of that version using Younis under RH. Section 4 adds a deterministic choice of a short list of shifts and accounts for its advice cost. This refinement is an argument in this note, not a claim about what Zhou states. Section 5 gives an independent elementary way to obtain deterministic polynomial-size circuits.

## 2. Existence of the auxiliary group

Let $\Psi(x,y)$ count the positive integers at most $x$ with every prime divisor at most $y$. Write $\log$ for the natural logarithm. Put

$$
x=p^2-\tfrac12p^{3/2},\qquad h=p^{3/2},
\qquad y=(\log x)^K
$$

for a fixed integer $K>\max\{4,K_{\mathrm{Younis}}(3/4)\}$. This choice is made once for the whole reduction. Since $x^{3/4}<h=o(x)$, Younis [2, Theorem 1.3] under RH gives

$$
\Psi(x+h,y)-\Psi(x,y)
=(\alpha(x,y)+o(1))\frac{h}{x}\Psi(x,y),
$$

where $\alpha(x,y)=1-1/K+o(1)$. The classical smooth-number estimate $\Psi(x,(\log x)^K)=x^{1-1/K+o(1)}$ therefore gives

$$
\Psi(x+h,y)-\Psi(x,y)=p^{3/2-2/K+o(1)}>p
$$

for every sufficiently large prime $p$.

Lenstra, Pila and Pomerance [3, Theorem 1.1] show that at most $p$ integers in $[x,x+h]$ fail to occur as the number of rational points on the Jacobian of a genus-2 curve $Y^2=f(X)$ with $f$ a squarefree quintic over $\mathbb F_p$. At least one of the smooth integers just counted is therefore realizable. If $d$ is the leading coefficient, replace $f(X)$ by $d^{-6}f(dX)$ to make it monic without changing the isomorphism class.

Fix such a polynomial for each sufficiently large $p$. Its Jacobian group $J=J_f(\mathbb F_p)$ has order $N\le 2p^2$ and all prime factors at most $B=(2\ell)^K$, since $y\le B$. The rank is at most four by the torsion bound for an abelian surface. Choose a direct-sum basis

$$
J=\bigoplus_{i=1}^{4}\langle B_i\rangle,\qquad
n_i=\operatorname{ord}(B_i),
$$

padding with trivial factors. No cyclicity assumption on $J$ is needed.

This is the only use of RH. More generally, the proof just needs more than $p$ smooth integers in this window at some fixed polylogarithmic threshold, or any other proof of existence of one suitable model. Zhou [1, Theorem 3 and Proposition 6] obtains the count from a fixed zero-free half-plane, with $K=25$ for a zero-free region $\Re s>7/8$. The RH route here avoids independently certifying that external half-plane result. It also avoids the inaccurate multiplicity factor in [1, Theorem 5] by using only the exceptional-set bound in [3].

## 3. From an advised Jacobian to discrete logarithms

For the randomized version, the advice specifies the five free coefficients of $f$, the four basis elements in reduced Mumford representation, their four orders, and a quadratic nonresidue $\xi$. A reduced pair $(U,V)$ has $U$ monic and $\deg V<\deg U\le2$, with the identity represented by $(1,0)$. Four field elements and two degree bits suffice per pair. For all sufficiently large $p$ the advice uses at most

$$
5\ell+4(4\ell+2)+4(2\ell+1)+\ell=30\ell+12
$$

bits. The finitely many remaining primes can be handled by direct enumeration with a fixed cutoff. No efficient search for $f$ or its basis is assumed.

**Implicit field arithmetic.** Regard $s(z)=g^z$ as an encoding of $z\in\mathbb F_p$. The group law implements addition, inversion in $G$ implements negation and the CDH oracle implements multiplication. An explicit constant $c$ is encoded as $g^c$. Inversion of a nonzero field element uses exponentiation by $p-2$. Equality is available. Thus a field computation that branches on equality can run on encoded values. In particular, square testing, Tonelli–Shanks with the supplied nonresidue, and fixed-genus Cantor arithmetic are available [1, §§2, 4].

**Embedding.** For an input $s(a)$, try shifts $r$ until $f(a+r)$ is zero or a square. Let $b^2=f(a+r)$. The point $(a+r,b)$ determines a class $D$ in $J$ whose unique reduced representation is $(X-(a+r),b)$, held implicitly. For a uniform shift, the success probability is at least $(p-4\sqrt p)/(2p)$ by the Weil bound for the curve. This is at least $1/3$ for all sufficiently large $p$. Random shifts are the only random step in this version.

**Recovering the basis coordinates.** Factor $N=\prod_i n_i$ by trial division up to $B$. For each $q^e\parallel N$ put $m_q=N/q^e$, $R_q=m_qD$ and $C_i=m_qB_i$. The $C_i$ generate the direct summands of the $q$-primary subgroup with orders $q^{f_i}$, where $f_i=v_q(n_i)$. The target $R_q$ is implicit and the $C_i$ are explicit.

For completeness, write $R=R_q$ and descend from $j=\max_i f_i-1$ to $0$. Start with zero coefficients at level $\max_i f_i$. Given a representation $q^{j+1}R=\sum_i k_i q^{j+1}C_i$, the difference

$$
\Delta=q^jR-\sum_i k_i q^j C_i
$$

belongs to $q^jJ[q^\infty]$ and is killed by $q$, where $J[q^\infty]$ denotes the $q$-primary subgroup. Consequently

$$
\Delta=\sum_{i:f_i>j} c_i q^{f_i-1} C_i,
\qquad 0\le c_i<q.
$$

The digits are unique on the active indices. Set all inactive digits to zero. Compare with at most $q^4$ explicit possibilities, using equality of the unique reduced representations after encoding the candidate coordinates. Adding $c_i q^{f_i-1-j}$ to each active $k_i$ gives the representation at level $j$. At the end these are the coordinates modulo $q^{f_i}$.

The Chinese remainder theorem recovers the coordinates modulo each $n_i$. If $E$ is the resulting explicit class, then $m_q(D-E)=0$ for every $q\mid N$. Since $\gcd_{q\mid N}m_q=1$, this proves $E=D$. Its first Mumford polynomial gives $a+r$, hence $a$.

There are $O(\ell)$ digit levels in total because $\log N=O(\ell)$. Each has at most $B^4$ candidates and polynomial overhead. Thus the expected running time is polynomial in $\ell$ for fixed $K$. This establishes the randomized version.

## 4. Deterministic reduction with linear advice

We show that three blocks of $\ell$ shifts can cover all $a\in\mathbb F_p$ simultaneously. The blocks have a common step, so four field elements describe them. We can omit the four basis orders to make room.

**Lemma (covering shifts).** For every sufficiently large odd prime $p$ and monic squarefree quintic $f$ over $\mathbb F_p$, there exist $d\ne0$ and $t_1,t_2,t_3\in\mathbb F_p$ such that for every $a$ some $f(a+t_i+jd)$ is zero or a square, with $1\le i\le3$ and $0\le j<\ell$.

**Proof.** Put $k=\ell$. Choose $d\ne0$ so that the $k$ polynomials $f(X+jd)$ are pairwise coprime. A collision of roots requires
$(j-j')d=\beta-\beta'$ for two roots of $f$ in the algebraic closure and distinct indices. Since $k<p$, each choice rules out at most one $d$. At most $25\binom{k}{2}$ nonzero field elements are forbidden, fewer than $p-1$ eventually.

Let $\chi$ be the quadratic character with $\chi(0)=0$, and $U$ the set of starts $z$ for which all $k$ values $f(z+jd)$ are nonsquares and nonzero. Then

$$
|U|\le 2^{-k}\sum_{z\in\mathbb F_p}
\prod_{j=0}^{k-1}(1-\chi(f(z+jd))).
$$

For each nonempty subset $S$ of the indices, the polynomial $\prod_{j\in S} f(X+jd)$ is squarefree of degree $5|S|$. The Weil character-sum bound [5] bounds the absolute value of its complete quadratic character sum by $(5|S|-1)\sqrt p$. Expanding and using $\sum_S |S|=k2^{k-1}$ gives

$$
|U|\le p2^{-k}+\tfrac52 k\sqrt p.
$$

Draw $t_1,t_2,t_3$ independently and uniformly. The expected number of $a$ for which all three blocks fail is

$$
p\left(\frac{|U|}{p}\right)^3
=O\left(\frac{\ell^3}{\sqrt p}\right)<1
$$

for large $p$. Some triple has zero failures. This proves the lemma. $\square$

**Advice accounting.** Retain $f$, the basis and $\xi$. Supply $d,t_1,t_2,t_3$ instead of the orders $n_i$. To recover the orders deterministically, form

$$
M=\prod_{\substack{q\le B\\q\ {\rm prime}}}
 q^{\lfloor\log_q(2p^2)\rfloor}.
$$

Every $n_i$ divides $M$, whose bit length is $O(B\ell)$. Its factored representation is available by enumerating primes up to $B$ and using integer comparisons for the powers. For each basis element, start with $m=M$ and remove a prime factor $q$ whenever $(m/q)B_i=0$. Each removal preserves divisibility by $n_i$. When none remains possible, $m=n_i$, since otherwise a prime dividing $m/n_i$ could still be removed. The number of tests and the bit sizes of all scalars are polynomial in $\ell$.

Testing the $3\ell$ shifts in order now replaces the randomized search. The resulting deterministic advice uses at most

$$
5\ell+4(4\ell+2)+\ell+4\ell=26\ell+8
$$

bits for large $p$, within the stated bound. This completes Theorem 1. The proof uses existence of the covering shifts for the chosen curve. It gives no polynomial-time construction of that curve from $p$ alone.

## 5. When does this give ordinary non-uniform equivalence?

The usual circuit convention supplies one polynomial-size circuit for each input length, or one polynomial-length advice string for each security parameter [6]. For function problems the relevant comparison is by polynomial-size **oracle circuits** or, equivalently here, polynomial-time Turing reductions with advice. Fix a standard efficient encoding with polynomially bounded instance sizes.

**Corollary 2.** Suppose parameter $\lambda$ permits a set $\mathcal P_\lambda$ of at most $\operatorname{poly}(\lambda)$ known prime orders, each of bit length at most $\operatorname{poly}(\lambda)$. Then CDH and DLog on this family are equivalent under deterministic polynomial-size non-uniform oracle reductions.

**Proof.** Hardwire the list of pairs $(p,\sigma_p)$ for $p\in\mathcal P_\lambda$, with lengths or delimiters. Its size is polynomial. Select the entry matching the input order, then invoke Theorem 1. The converse needs no advice. If the family has one order per security parameter and $\ell=O(\lambda)$, only $O(\lambda)$ advice bits are needed. $\square$

There is a shorter proof of the polynomial-size conclusion that avoids §4. By §3, a list of $m$ independent uniform shifts fails at a given $a$ with probability at most $(2/3)^m$. The union bound over $p$ exponents gives $p(2/3)^m<1$ for $m=3\ell$. Hardwire one successful list, costing $O(\ell^2)$ bits. This also establishes deterministic polynomial-size equivalence for the families in Corollary 2.

**The quantifier issue.** For the unrestricted family of $\ell$-bit primes, the statements

$$
\forall \ell\quad\forall p\text{ of length }\ell\quad
\exists\sigma_p\quad\forall\text{ instances at }p
$$

and

$$
\forall \ell\quad\exists s_\ell\quad
\forall p\text{ of length }\ell\quad\forall\text{ instances at }p
$$

differ. The first is what Theorem 1 proves. The second requires a common polynomial-length string or circuit that can use $p$ as input. The number of $\ell$-bit primes is exponential in $\ell$, so the literal table argument fails. This gives no lower bound against a more succinct shared circuit. A polynomial-size circuit producing suitable advice from $p$ would suffice, as would a different direct length-indexed reduction.

| Setting | Consequence of the proof |
|---|---|
| One fixed prime order per parameter, with any number of groups of that order | Ordinary non-uniform equivalence |
| Polynomially many possible prime orders per parameter | Ordinary non-uniform equivalence by the table argument |
| An unrestricted prime supplied at run time, with advice indexed by that prime | Order-indexed equivalence |
| All primes of a given bit length sharing one polynomial-size circuit | Unresolved by this argument |
| One uniform polynomial-time algorithm with no advice | Unresolved by this argument |

## 6. Interpretation for cryptographic assumptions

The theorem is an adaptive Turing equivalence with exact oracles. It does not assert a one-query reduction in both directions. It also does not give a feasible concrete running time or an algorithm for either task in isolation.

For a fixed public group and generator, one can also compare the usual random-instance assumptions. Suppose a stateless CDH solver with fresh coins succeeds with probability at least $\varepsilon$ on independent uniform exponents. The amplification theorem of Maurer and Wolf [4, Theorem 1] yields answers at any prescribed inputs with error at most $\beta$ at cost polynomial in $1/\varepsilon$, $\ell$ and $\log(1/\beta)$. If the exact reduction makes at most $Q$ calls, take $\beta=1/(3\max(1,Q))$. With fresh randomness a union bound over the first incorrect answer gives success at least $2/3$. An output can be verified by exponentiation. In the reverse direction, success on a random DLog input immediately gives at least the same success on a random CDH pair by using the first component.

Consequently, for a fixed efficiently represented prime-order group family with one group and generator per security parameter, non-negligible success for one problem yields non-negligible success for the other against non-uniform polynomial-size adversaries. Random coins can be fixed separately per parameter to preserve average success. For a solver that succeeds only on average over a distribution of groups or orders, the conditional success probabilities and available advice must be accounted for separately. The theorem does not automatically give a common circuit for an exponentially large support of orders.

The prime-order assumption is material. In the generic model large repeated prime factors can obstruct the analogous statement for composite orders [7]. Nothing here settles the existence of polylogarithmically smooth integers in every elliptic Hasse interval. Genus two gives an interval of exponent $3/4$ relative to its center, sufficient for the argument above.

## References

1. Yuwen Zhou, [*A Little Advice Suffices: Diffie–Hellman Is as Hard as Discrete Logarithm*](https://arxiv.org/html/2611.22290v1), arXiv:2611.22290v1, especially Theorem 1, §§3–4, Corollary 12 and Appendix A.
2. Khalid Younis, [*Asymptotics for smooth numbers in short intervals*](https://arxiv.org/html/2409.05761v1), Theorem 1.3 and §1 on the saddle point and classical density estimates.
3. H. W. Lenstra Jr., J. Pila and C. Pomerance, [*A hyperelliptic smoothness test, II*](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2002b/art.pdf), Theorem 1.1.
4. Ueli Maurer and Stefan Wolf, [*Diffie–Hellman Oracles*](https://crypto.ethz.ch/publications/files/MauWol96c.pdf), CRYPTO 1996, Theorem 1. See also [Maurer's original reduction](https://crypto.ethz.ch/publications/Maurer94.html).
5. R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 5.41, multiplicative Weil bound. See also [this statement, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35).
6. S. Arora and B. Barak, [*Computational Complexity*, chapter on circuits and advice](https://users.cs.duke.edu/~reif/courses/complectures/books/AB/circuitschap.pdf).
7. Ueli Maurer and Stefan Wolf, [*Lower Bounds on Generic Algorithms in Groups*](https://crypto.ethz.ch/publications/files/MauWol98e.pdf), EUROCRYPT 1998, Theorem 8.

This is a mathematical write-up, not a machine-checked proof. The deterministic refinement in §4 is separable from the polynomial-size corollary in §5.

