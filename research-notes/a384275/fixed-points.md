# Fixed points of A384275

Let $z(v)$ be the position of the value $v$ in A384275. We use the established permutation theorem for this particular sequence. The results below are a mathematical argument with a reproducible finite computation. They have not been checked by the Lean kernel.

- Every even $v\ge4$ has $z(v)<v$.
- For every sufficiently large composite $v$, $z(v)<v$.
- Consequently the set of fixed points is finite. The computation gives exactly $1,2,9$ through $10^8$. The proof for odd composites does not locate the eventual cutoff below $10^8$.

[Sequence and greedy rule](https://oeis.org/A384275/internal) · [Project problem and permutation proof](https://lefttosolve.com/api/problems/oeis-a384275)

## 1. Which prime can control a step?

After the seed $1,2,4$, the sequence chooses the least unused positive integer sharing a factor greater than one with the head (the most recent term) and with a term strictly before the head. Call a prime divisor of the head *old* if it occurs as a divisor before the head. If a candidate is selected through an old prime $q$ dividing both head and candidate, every smaller positive multiple of $q$ has already appeared. We call $q$ a controlling prime for that choice.

We use two previously obtained prefix facts. A newly appearing odd prime $p$ first divides a term $qp$, where $q<p$ is an old prime of the preceding head. All $q,2q,\ldots,(p-1)q$ were used earlier. New prime divisors appear in increasing order. For completeness, write the first multiple as $cp$. Its two common-factor witnesses survive removal of $p$, so $c>1$ and every $jc$, $1\le j<p$, was already used. In particular $c$ was used. If $c$ is the head, use the other witness to find a prime $q\mid c$ shared by the head and an older term. If $c$ is earlier than the head, use the head witness and $c$ itself to get such a $q$. The unused eligible value $pq$ forces $c=q$. Every prime $s<p$ already divides the earlier value $sc$, giving increasing order of first appearances, whence $q<p$. Also there are at least $p$ earlier terms, the $p-1$ multiples and $1$. This excludes all odd prime fixed points. In particular the least prime factor of every head from 4 onward is old. If there is any fresh prime in the head, its smaller cofactor is old. [ZedingZhang and contributors, first-multiple argument](https://github.com/lefttosolve2/open-math-agents/pull/249273)

Consider an upward crossing from a head below a level $X>9$ to a value above $X$, before $X$ appears. Its least prime factor $q$ can be charged for the crossing even if it does not divide the successor. Every unused multiple of $q$ below $X$ would beat the chosen value. No later crossing can be charged to the same $q$, since its head would be an unused multiple below $X$. Composite heads account for at most π(√X) crossings. Here π counts primes at most its argument. The same estimate holds for crossings from at most $X$ to greater than $X$ if $X$ has already appeared; apply the argument to multiples at most $X$. The initial two edges do not cross these levels. This adapts the threshold argument of Hofman and Pilipczuk for the different, one-witness EKG sequence. [Their lemmas 4.1, 4.5 and 4.6](https://cs.uwaterloo.ca/journals/JIS/VOL11/Hofman/hofman1.pdf)

## 2. First and second multiples

**Every odd prime $p$ first occurs as a factor in $2p$.** If the first term were $qp$ with $q\ge3$, all the earlier even multiples of $q$ strictly between $2p$ and $qp$ would force a downward crossing of $2p$: after an even head the unused $2p$ is eligible via 2. There are at least $p/6-2$ such terms, by counting even multipliers below $p$ and above $2p/q$. But all upward crossings before $qp$ charge distinct primes below $p$, and the sequence starts below $2p$. For $p>25000$, π(p) < p/(log p − 1.5) < p/6 − 2. The smaller primes are checked below. The logarithms in this note are natural. [Rosser–Schoenfeld, inequalities (3.3)–(3.5)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6)

Every greedy choice now has an old controlling prime. The only possible exception is immediately after $2s$ first introduces $s$. For $s\ge5$ other than 7, the next prime $s'$ satisfies $2s'<3s$. This follows from the same prime estimates by comparing π(1.5s) and π(s) for $s\ge250$; for $5\le s<250$ it is a finite prime-gap check. The unused $2s'$ is eligible. Below $3s$ the only positive multiples of $s$ are $s$, which lacks the second witness, and $2s$ itself. The next step therefore uses 2. The exceptional fresh-prime steps are $6\to8$ and $14\to16$, directly from the initial terms.

**For every prime $p\ge5$ the second term divisible by $p$ is $3p$, chosen through 3. The next two terms are $p,4p$.** Once $3p$ is chosen through 3, every smaller multiple of 3 has been used. The least eligible value following $3p$ is then $p$; its successor is $4p$ since $2p,3p$ have been used. To establish the premise, take the earliest second occurrence violating it, for any prime at least five. The finite check ensures its prime $p$ is above 25000. Before this step the only used multiple of $p$ is $2p$. The controlling prime cannot be $p$, by the preceding paragraph. If it is 2, the second multiple must be $4p$. If it is another prime $r$, the available $rp$ forces the choice to equal $rp$. A violation has $r\ge5$.

In the first case all even numbers below $4p$ have been used, including at least $p/6-2$ multiples of 6 above $3p$. In the second all multiples of $r$ below $rp$ have been used, including at least $p/3-p/r-2\ge2p/15-2$ multiples of $3r$ above $3p$. Each forces a downward crossing because $3p$ is still available. Upward crossings from composite heads contribute at most √(3p). An earlier prime head $s\ge5$ has its already established pattern $3s,s,4s$. It must have $s<p$, since choosing $3s>3p$ through 3 would require $3p$ to have appeared. A crossing requires $s>3p/4$. At most $p/12+2$ integers in this interval are coprime to 6, by counting residues 1 and 5 modulo 6. For $p>25000$, √(3p) + p/12 + 2 < 2p/15 − 2. This contradicts the crossing count.

## 3. Counting terms before an even value

Fix an even $X\ge10^8$ and consider the prefix strictly before $X$. An excursion above $X$ contains at most one even value, at its end, because an even head makes $X$ eligible. An excursion starting at a prime head consists solely of its successor $4s$. Put $K=\pi(\sqrt X)$. At most $K$ high even terms belong to excursions started by composite heads. Call these ordinary high evens. All other high evens are prime successors.

If a prime $s\ge5$ has appeared as a value, or has already controlled a choice, its second multiple $3s$ has appeared. Before $3s$ all smaller multiples of 3 were used. Every multiple of 6 in $(X,3s)$ is an ordinary high even, since it cannot equal $4t$ for a prime $t\ge5$. Counting multiples of 6 gives $s\le B=X/3+2K+2$. This bounds every controlling prime and every prime value in the prefix. At most $S=\pi(B)-\pi(X/4)$ high prime successors can therefore occur.

For an odd value $y>X$, choose a controlling prime $r$. It is odd, $r\le B<X$, and the even value $y-r$ was used earlier. If $y-r\le X$, there is at most one possible $y$ per $r$. Otherwise put $h=y-r$. An even prime successor $h=4s$ can account for just one odd $y$, since $s$ is its only odd prime divisor. An ordinary high even $h$ can account for at most ω(h) odd values, where ω counts distinct prime factors. To bound its size, choose a controlling prime $u\le B$ for $h$. All even multiples of $u$ in $(X,h)$ have occurred. There are at most $K+S<2X$ high evens in total, hence $h\le X+2u(K+S+1)<5X^2$. Thus ω(h) ≤ log(h)/log 2 < 4 log X.

Write $L=\log X$. The number of earlier values above $X$ is at most $\pi(B)+2S+(1+4L)K$. The number of missing values below $X$ is at least π(X) − π(B), just from missing primes. Subtracting those two counts gives $z(X)-X$. In particular

$$
X-z(X)\ \ge\ \pi(X)+2\pi(X/4)-4\pi(B)-(1+4L)K.
$$

Here are explicit margins. We have $L>18.4$, $B<0.33355X$, and the Rosser–Schoenfeld bounds above give
$$
\pi(X)+2\pi(X/4)-4\pi(B)
> X\left[\frac1{L-0.5}+\frac{0.5}{L-1.88}-\frac{1.3342}{L-2.6}\right]
> \frac{0.026X}{L-2.6}.
$$
For the last inequality, multiply the bracket by $L-2.6$. The result is $0.1658-2.1/(L-0.5)-0.36/(L-1.88)>0.026$. Also $K<\sqrt X/(L/2-1.5)$ gives $(1+4L)K<10\sqrt X$. Since $(L-2.6)/\sqrt X$ decreases on this range and is below $0.0016$ at $10^8$, we obtain
$$
z(X)<X-\frac{0.010X}{\log X-2.6}\qquad (X\ \text{even},\ X\ge10^8). \tag{1}
$$
The finite check completes the assertion for all even values from 4 onward.

## 4. How far an unused composite can be below the least missing even value

At prefix length $t$, let $E(t)$ be the least missing positive even and $C(t)$ the least missing positive multiple of 3. Both are nondecreasing. For a real level $b$, let $T(b)$ be the first time all positive evens at most $b$ have appeared. Set $Y=E(t)$ and $K=\pi(\sqrt Y)$. Uniformly over these prefixes,
$$
D:=\max_{u\le t}(E(u)-C(u))_+\ \le\ 18K+72. \tag{2}
$$
Further, if an odd composite $m<Y$ is still missing at time $t$, and $r$ is any prime factor of $m$, then
$$
Y-m\ \le\ 2r(3K+12). \tag{3}
$$

To count crossings, delete every prime term $s\ge5$, so its two incident steps become the single step $3s\to4s$. Consider a prefix ending at $u\le t$ with an unused odd composite $m<E(u)$, or take $m=C(u)\ge9$ and $r=3$. Every used even multiple $h$ of $r$ strictly between $m$ and $E(u)$ forces a return to at most $m$ on its next step. Indeed $r$ divides $m$ and is old at $h$: for a composite $m$ its proper odd prime factor has $2r\le m$, and the first multiple was $2r$. When $m=C(u)\ge9$ the same holds for 3. This exit survives deletion, since a deleted prime has an odd predecessor. Hence distinct such $h$ belong to distinct excursions above $m$, including a possible final unfinished excursion.

There are at most $\pi(\sqrt m)$ upward crossings from ordinary composite heads. An upward step $3s\to4s$ before $T(m)$ is a one-term excursion: a still missing even at most $m$ is eligible after $4s$. It can account for one of the specified $h$ only if $r=s$, at most once. For a step $3s\to4s$ after $T(m)$ we have $C(T(m))\le3s\le m$. The transition cannot straddle $T(m)$ since that time ends at an even value at most $m$. Also $C(T(m))\ge m-D$ by definition of $D$. The interval for $s$ has length at most $D/3$; residues modulo 6 bound its primes $s\ge5$ by $D/9+2$. Seed steps contribute none at $m\ge9$.

For (2), choose a prefix attaining a positive maximum $D$ and take $m=C(u)$, $r=3$. If $C(u)<9$, inspection up to the first occurrence of 3 gives $D\le14$. Otherwise at least $D/6-1$ multiples of 6 are in the interval. Thus $D/6-1\le K+1+D/9+2$, giving (2). For (3) count multiples of $2r$ instead. There are at least $(Y-m)/(2r)-1$ of them in the interval, which proves (3) on inserting (2).

In particular, if an odd composite $m\ge10^8$ has $z(m)\ge m$, apply (3) at $t=m-1$. Every even through $m$ has already appeared, so $Y>m$ and $z(Y)\ge m$. From (1) and (3),
$$
0.010Y/(\log Y-2.6)<Y-m\le r(6K+24).
$$
Writing $L=\log Y$, the prime-count bound gives $(6K+24)(L-2.6)/\sqrt Y < 12(L-2.6)/(L-3)+24(L-2.6)/\sqrt Y < 13$. Thus **every prime factor of such an $m$ exceeds $\sqrt m/1300$**. This explicitly excludes all multiples of 3, 5 or 7 from being additional fixed points, after the finite prefix is taken into account. For $m\ge1300^6$ it leaves only products of two primes, allowing equal factors.

## 5. Finiteness of late composite values

Suppose there is a sequence of composite values $m\to\infty$ with $z(m)\ge m$. They are odd by (1) and the finite check. Look at time $t=m-1$, when $m$ is missing. Since each even value from 4 occurs early, $Y=E(t)>m$. By (3) with the least prime factor $r\le\sqrt m$,
$$
Y-m=O\big(\sqrt m\,\sqrt Y/\log Y\big),\qquad Y/m\longrightarrow1.
$$
But $z(Y)\ge m$, so (1) gives $Y-m>0.010m/\log m$ for sufficiently large $m$. Applying (3) again gives $r\ge c\sqrt m$ for some absolute $c>0$. Put $\delta=m/\log m$.

Take $b=m+0.0025\delta$ and $j=T(b)\le t$. We have $b<E(j)\le Y$. Every composite $w\le m$ missing at $j$ is odd. By (3) every prime divisor $d$ of $w$ satisfies
$$
d\ge\kappa\sqrt m,\qquad m-w=O(\delta),
$$
with an absolute $\kappa>0$: for the first assertion use $E(j)-w>0.0025\delta$; for the second use the least prime divisor $d\le\sqrt m$. Also **every prime of size $O(\sqrt m)$ has already occurred at $j$**, in the sense of any fixed constant times $\sqrt m$ for all sufficiently large $m$. Indeed (2) implies $C(j)\ge E(j)-O(\sqrt m/\log m)$. All the corresponding $3s<C(j)$ have appeared, and $3s$ is immediately followed by $s$ for $s\ge5$. Time $j$ ends at an even term. The small primes are covered by the seed and initial terms.

Consider integers $k$ satisfying
$$
m+0.005\delta < h=2rk < m+0.0075\delta.
$$
Their interval has length $H=0.0025\delta/(2r)=\Theta(\sqrt m/\log m)$. Each $k=O(\sqrt m)$. Fix a sufficiently small absolute $\eta>0$, in particular $\eta<\kappa$. All but $o(H)$ of these integers have every prime factor below $\eta\sqrt m$. To see this, each exceptional $k=dq$ with $q$ prime, $q\ge\eta\sqrt m$, has $d$ in a fixed finite set. In any interval of length tending to infinity the number of primes is $o(\text{length})$ uniformly in the location of the interval. For a direct proof, sieve by the product $W$ of a fixed initial segment of primes. The upper density is at most $\varphi(W)/W+O(W/\text{length})$ plus the finitely many sieving primes divided by the length. Let the length tend to infinity first, then use Euler's product to let $\varphi(W)/W$ tend to zero.

For each of the remaining $k$, **the value $h$ occurs strictly after $j$**. Otherwise it was selected before $j$ (it exceeds $b$), while an even at most $b$ was missing. A controlling prime $q$ for $h$ cannot be 2 for that reason. It cannot be $r$ because the smaller multiple $m$ of $r$ was still unused. Hence $q\mid k$. All even multiples of $q$ between $b$ and $h$ must have been used earlier. Until $j$, every excursion above $b$ that starts from a prime is a singleton $4s$ because a missing even at most $b$ remains available. At most one of these singletons is divisible by the odd prime $q$. There are at most $\pi(\sqrt b)$ other excursions, with at most one even term each. Therefore
$$
(h-b)/(2q)-1\le \pi(\sqrt b)+1.
$$
As $h-b>0.0025\delta$, this forces $q\ge c'\sqrt m$ for some absolute $c'>0$. Choosing $\eta<c'$ contradicts the construction of $k$.

Every such $h$ has appeared by time $t$, since it is even and below $Y$. Its successor $w$ is at most $m$ because $r$ is old and $m$ is eligible (this also applies if $h$ is the last term at $t$). Distinct $h$ have distinct successors, all missing at $j$. These $w$ are odd since the evens through $m$ were used by $j$. They share a prime with $h=2rk$. No prime divisor of $k$ can be shared: those primes are below $\eta\sqrt m$, too small to divide a missing composite $w$, and as prime values they already occurred. A prime $w=r$ is likewise unavailable. Consequently $w=rv$ is composite. Every prime divisor of $v$ is at least $\kappa\sqrt m$, but $v\le m/r=O(\sqrt m)$. Thus $v$ is prime for sufficiently large $m$. The bound $m-w=O(\delta)$ confines $v$ to an interval of length $O(\delta/r)=O(H)$. It contains only $o(H)$ primes by the uniform sieve estimate. This cannot supply distinct successors for $H-o(H)$ choices of $h$.

This contradiction proves that only finitely many composite values have $z(m)\ge m$. It does not determine their largest value. In particular the uniform sieve limit above is not a verification that its inequalities already hold at $10^8$.

## Finite verification

The accompanying [prefix checker](check_prefix.cpp) generates the exact greedy sequence for 100,000,000 indices. For each prime of the preceding value it checks unused multiples in increasing order. If that prime is fresh, it additionally tests for a divisor occurring before the head. It takes the minimum across these lists. The cached cursor skips only used values. The sieve bound is a checked limit: the program stops with an error if no eligible value is found within it. The prior computation matched every term of the [10,000-term OEIS reference table](https://oeis.org/A384275/b384275.txt).

The run checked first appearances for 2,761 odd primes through 25,000, and second appearances for 2,760 primes from 5 through 25,000. All 49,999,999 even values from 4 through 100,000,000 appeared strictly before their own indices. The only fixed indices through that cutoff were 1, 2 and 9.
