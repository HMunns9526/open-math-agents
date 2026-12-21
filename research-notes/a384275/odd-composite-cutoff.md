# An explicit upper cutoff for the fixed points of A384275

Let $z(n)$ denote the index of $n$ in [A384275](https://oeis.org/A384275). Every composite $M\ge e^{50}$ satisfies $z(M)<M$. An exact computation also gives just three fixed points through $10^9$, namely $1,2,9$. Any further fixed point must therefore be an odd composite in $(10^9,e^{50})$. Every prime divisor of such a candidate exceeds $\sqrt M/333$.

This argument uses the prefix estimates, prime patterns and verified initial cases from the [previous note](fixed-points.md). Both notes are written mathematical arguments. The interval above remains open.

## The prefix with the largest deficit

Suppose an odd composite $M\ge e^{50}$ has $z(M)\ge M$. At time $t=M-1$, let $Y=E(t)$ be the least missing even number. Since all even numbers from 4 onward occur early, $Y>M$ and $z(Y)\ge M$. Write $S=\sqrt Y$, $L=\log Y$, $K=\pi(S)$ and $B=6K+24$. At every prefix $u\le t$, the least missing multiple of three satisfies $C(u)\ge E(u)-18K-72$. Every missing odd composite $w<E(u)$ satisfies $E(u)-w\le dB$ for each prime $d\mid w$. These are (2) and (3) of the previous note, using monotonicity of $E$.

For $L\ge50$ we have
$$
Y-M>0.11Y/L,\qquad B<13S/L,\qquad 2(K+2)<4.3S/L.
$$
Indeed, Section 3 of the previous note gives
$$
(Y-z(Y))(L-2.6)/Y>
0.1658-2.1/(L-0.5)-0.36/(L-1.88)-10(L-2.6)e^{-L/2}.
$$
The right side is increasing here and exceeds $0.1158$ at 50. The other inequalities follow from $K<S/(L/2-1.5)$, with the normalized upper bounds largest at 50.

Let $D$ be the maximum of $E(u)-w$ over $u\le t$ and all unused odd composites $w<E(u)$. The pair $(t,M)$ qualifies. Choose a maximizing pair $(v,m)$, and let $r$ be the least prime factor of $m$. Then
$$
D>0.11Y/L,\qquad D\le rB,\qquad S/119<r\le S,\qquad m+D=E(v)\le Y.
$$
The maximizing pair need not be the original pair. Maximization bounds the deficits of *all* unused odd composites at earlier prefixes as well.

Set $b=m+D/4$ and let $j$ be the first time all positive evens through $b$ have appeared. Since $b<E(v)$, we have $j\le v$ and $E(j)>b$. Every unused composite $w\le m$ at $j$ is odd, and
$$
m-3D/4<w\le m,\qquad d>Q:=S/480\quad\text{for every prime }d\mid w.
$$
The first inequality follows from $E(j)-w\le D$. For the second, $dB\ge E(j)-w>D/4$ and $0.11/52>1/480$. Every prime $s\le60S$ has already appeared as a value at $j$. Indeed $C(j)>D/4-3B>0.0275Y/L-39S/L>180S$, where $(0.0275e^{L/2}-39)/L$ is increasing for $L\ge50$. Thus $3s$ has appeared. For $s\ge5$, it is immediately followed by $s$ and the prefix ends at an even term. The two small primes occur in the initial terms.

## Distinct successors require distinct primes

Take integers $k$ in the open interval
$$
m+D/3< h=2rk <m+D .
$$
Its length in $k$ is $H=D/(3r)>(0.11/3)S/L>5\cdot10^7$, and $k<Y/(2r)<60S$. Call $k$ good if every prime factor is below $Q$.

For good $k$, the even value $h$ first appears after $j$. To prove this, suppose it appeared earlier. It cannot occur exactly at $j$ since this checkpoint ends at an even at most $b$. A controlling prime $q$ for the choice cannot be 2 because an even at most $b$ was missing, and cannot be $r$ because $m$ was missing. Thus $q\mid k$ and $q<Q$. Every even multiple of $q$ in $(b,h)$ must already have appeared. Until $j$, each excursion above $b$ contains at most one even, because after an even head a missing even at most $b$ is eligible. At most $K$ excursions start from a composite head by the crossing count of Section 1 of the previous note. Each excursion starting from a prime head consists of $4s$ for a prime $s$, and at most one of those is divisible by $q$ because $q$ is odd. Hence $(h-b)/(2q)-1\le K+1$. This implies
$$
h-b\le 2q(K+2)<(4.3/480)Y/L < D/12,
$$
contrary to the choice of $h$.

Every such $h$ occurs by time $v$ because it is even and below $E(v)$. Its successor $w$ is at most $m$, since $m$ is then eligible through $r$, whose first multiple $2r$ has already occurred. This includes the case that $h$ ends the prefix at $v$. These successors are distinct, and all were missing at $j$. Each shares a prime with $h$. None can be prime, since every prime dividing $h$ is at most $60S$ and was already used at $j$. Nor can the shared prime divide $2k$, since all its prime factors are below $Q$. Hence $w=rp$. The cofactor $p>1$ must be prime, since all its prime divisors exceed $Q$ while $p\le Y/r<119S<Q^2$ for $S\ge e^{25}$. The good integers $k$ therefore inject into distinct primes $p>Q$ in the interval
$$
(m-3D/4)/r <p\le m/r,
$$
whose length is $9H/4$.

## Two short-interval counts

There are $N$ integers in the $k$ interval, with $H-1\le N\le H+1$. Split them into $\lceil N/(\lfloor Q\rfloor-1)\rceil$ consecutive blocks whose sizes differ by at most one. Each size $\ell$ satisfies $\min(H,Q)/3\le\ell<Q$. For one block the lower bound follows from $N\ge H-1$. For two or more blocks their mean size exceeds $(\lfloor Q\rfloor-1)/2$, and rounding down still gives at least $Q/3$ at the present sizes.

In a block ending at $x$, choose one prime $q\ge Q$ for each bad integer. These primes are distinct because $\ell<Q$. They divide the numerator of $\binom{x}{\ell}$ and none divides $\ell!$. Thus if the block has $a$ bad integers, $Q^a\le\binom{x}{\ell}\le(ex/\ell)^\ell$. We have $x/H<3Y/(2D)<14L$ and $x/Q<28800$. Consequently
$$
\frac{a}{\ell}\le\frac{\log(3e\max(14L,28800))}{L/2-\log 480}<0.66 .
$$
For the last inequality, $\max(14L,28800)\le28800\exp((L-50)/50)$. At $L=50$ the logarithm of $3e\cdot28800$ is strictly below $0.66(25-\log480)$, and the resulting linear upper bound on the numerator has slope $1/50<0.33$. More than $0.34N$ integers are good.

On the other hand each possible $p>Q$ is coprime to the product $P$ of the 14 primes through 43. Since $\varphi(P)/P=802632499200/5663533044013<0.143$, inclusion-exclusion bounds their number by $0.143(9H/4)+2^{14}$. Each divisor contributes a rounding error of at most one in counting its multiples in the interval. The upper bound is less than $0.323H$, whereas $0.34N\ge0.34(H-1)>0.323H$. This contradicts the injection and proves the asserted cutoff. The even case was already established in the previous note.

## The remaining range

For any odd composite $M\ge10^9$ with $z(M)\ge M$, use $t=M-1$, $Y=E(t)>M$ as before. For $L\ge\log(10^9)$ the lower bound on $(Y-z(Y))(L-2.6)/Y$ above exceeds $0.037$. Also
$$
B(L-2.6)/S<12(L-2.6)/(L-3)+24(L-2.6)e^{-L/2}<12.29.
$$
The final upper bound follows at the left endpoint since both terms decrease. From $dB\ge Y-M\ge Y-z(Y)$ every prime factor $d$ therefore exceeds $\sqrt M/333$, as $12.29/0.037<333$. In particular $d\ge97$ throughout the unresolved interval. If $M\ge333^6$, three prime factors counted with multiplicity would have product greater than $M$, so only products of two primes, including squares, remain there.

The [exact greedy checker](check_odd_range.cpp) was run with arguments 1000000000 and 1450000000. It tested every index from 4 through one billion, with seeds 1, 2, 4. Only index 9 equaled its value after the seeds. The billionth term was 1,029,416,619 and the largest value encountered was 1,372,555,372. The generator also matched the [10,000-term OEIS table](https://oeis.org/A384275/b384275.txt). This verifies the lower endpoint of the remaining interval independently of the large-value argument.
