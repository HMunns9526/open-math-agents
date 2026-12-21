# The remaining odd composites in A384275

**Claim.** The only positive fixed points of A384275 are 1, 2, and 9. This is a computer-assisted mathematical proof. It uses the prefix lemmas and finite checks in the [first note](fixed-points.md), the [billion-term check](odd-composite-cutoff.md), and the [integer interval checker](check_windows.cpp) accompanying this note. The theorem as a whole has not been verified in Lean.

Write $z(n)$ for the position of $n$. We prove $z(M)<M$ for every odd composite $M\ge10^9$. The existing finite check settles smaller fixed points, the first-multiple argument excludes larger primes, and every even $M\ge4$ occurs early. All logarithms are natural.

## 1. A stronger bound for even positions

For an unused even $X\ge10^9$, take the prefix just before its occurrence and put $S=\sqrt X$, $L=\log X$, $K=\pi(S)$, $B_0=X/3+2K+2$. Recall these consequences of Sections 1–3 of the first note.

* Every term selected after the seed has a controlling prime $q$ shared with its predecessor. At selection all smaller multiples of $q$ have already appeared.
* An excursion above $X$ has at most one even term, at its end. At most $K$ excursions start from composite heads. A prime-started excursion consists of a single even $4s$ for a prime $s$. At most $\pi(B_0)-\pi(X/4)$ such high evens occur. All prime values already used are at most $B_0$.
* Each even term $h>X$ from a composite-started excursion has fewer than $4L$ distinct prime divisors.

For an odd term $y>X$ with controller $q$, every even multiple of $q$ strictly between $X$ and $y$ has appeared. There are at most $K+1$ such multiples, because at most one prime successor $4s$ is divisible by the odd prime $q$. Thus
$$
y\le X+2q(K+2).
$$
Call a controller large if $q>2S$. A high odd term selected through a small controller is below $2X$, since $4S(K+2)<X$. It has at most one large prime divisor. A high odd term selected through a large controller $q$ has $y/q\le X/q+2(K+2)<S$. Hence its only large prime divisor is $q$. Here and below $K<S/(L/2-1.5)$, valid on this range by the prime estimates in the first note.

Let $A$ count the high odd terms selected through a small controller. The even number $y-q$ was used earlier. If $y-q\le X$, at most one such $y$ is possible for each $q$, since $X<y\le X+q$. If $y-q>X$, it cannot be a prime successor $4s$, since that would force $s=q\le2S$, making $4s<X$. Each other high even can be charged for at most $4L$ choices of $q$. Therefore $A\le\pi(2S)+4LK$.

At most $K+A$ distinct large controllers occur on high odd terms. Indeed, in each excursion, consider maximal consecutive runs of high odd terms selected through large controllers. Each run starts the excursion or follows a high odd term selected through a small controller. A high even ends its excursion. Only composite-started excursions can contain these runs, and throughout a run the controller stays the same by the uniqueness of the large divisor just proved.

Now count high odd terms of either type using $y-q$ again. The case $y-q\le X$ contributes at most $\pi(2S)+K+A$. An ordinary high even contributes at most $4L$ charges. If $y-q=4s>X$, then $q=s>X/4>2S$ and $y=5s$, at most one charge per distinct large controller. In total the number of high odd terms is at most
$$
\pi(2S)+2(K+A)+4LK \le 3\pi(2S)+(12L+2)K.
$$
Subtracting all earlier high terms from the missing values below $X$, including at least $\pi(X)-\pi(B_0)$ missing primes, gives
$$
X-z(X)\ge \pi(X)-2\pi(B_0)+\pi(X/4)-3\pi(2S)-(12L+3)K
>0.47X/L. \tag{1}
$$
For details on the constants, $B_0<0.33355X$ and the same Rosser–Schoenfeld bounds as in the first note give a normalized lower bound on the first three terms of
$$
L/(L-0.5)-0.6671L/(L-2.6)+0.25L/(L-1.88).
$$
For $\log(10^9)\le L\le30$ this is at least $0.5829+0.97/30-1.735/(L-2.6)>0.519$. For $L\ge30$ it exceeds $0.5829-1.735/27.4>0.519$. The remaining terms cost less than $32S$ since $\pi(2S)\le S+1$ and $K<S/(L/2-1.5)$. Their normalized cost $32L/S$ is below $0.021$.

## 2. The deficit and the successor injection

Suppose $M\ge10^9$ is an odd composite with $z(M)\ge M$. At time $t=M-1$ put $Y=E(t)$, the least missing even. Then $Y>M$ and $z(Y)\ge M$. Use $S=\sqrt Y$, $L=\log Y$ and $K=\pi(S)$ from here on. By (1), $Y-M>0.47Y/L$.

We strengthen the crossing estimate of Section 4 of the first note. In an interval of length $h$, the number of primes at least 5 is at most $0.192h+68$: inclusion-exclusion for the six primes through 13 costs at most 64, and at most four primes from 5 through 13 are lost in sieving. The product of the six surviving fractions is below 0.192. In the crossing argument, the *late* contracted crossings $3s\to4s$ have $s\ge5$ in an interval of length at most $D_0/3$, where $D_0=\max_{u\le t}(E(u)-C(u))_+$ and $C$ is the least missing multiple of 3. Substituting this count for the residue count in that argument gives
$$
D_0/6-1\le K+1+0.064D_0+68,\qquad
B=2(K+70+0.064D_0).
$$
The first inequality is only needed when the maximizing $C(u)\ge9$, since otherwise $D_0\le14$. Every missing odd composite $w<E(u)$ at any $u\le t$ satisfies $E(u)-w\le dB$ for every prime $d\mid w$: count the even multiples of $d$ as in (3) of the first note. The same bound on late crossings applies. Using $D_0\le(K+70)/(1/6-0.064)$, we have
$$
B<7.8S/L,\qquad 2(K+2)<4.7S/L .
$$
At $L=\log(10^9)$ the normalized upper bounds obtained by inserting $K<S/(L/2-1.5)$ are below 7.75 and 4.69 respectively. Both decrease with $L$.

Choose $u=v$ and an unused odd composite $m<E(v)$ maximizing $D=E(v)-m$ among all such pairs through $t$. Write $r$ for the least prime divisor of $m$. Then $D\ge Y-M>0.47Y/L$, $D\le rB$, $S/17<r\le S$, and $m+D\le Y$. Let $j$ be the first time all evens through $b=m+D/4$ have appeared. At $j\le v$, every missing composite $w\le m$ is odd and satisfies
$$
m-3D/4<w,\qquad d>Q:=S/67\quad\text{for every prime }d\mid w.
$$
Indeed $E(j)>b$, $E(j)-w\le D$ by maximality, and $dB\ge E(j)-w>D/4$. All primes up to $S$ have occurred as values by $j$. From the original bound (2), $C(j)>D/4-18K-72>3S$ (use $0.1175S/L>170$ and $(18K+72)/S<2.1$). For primes $s\ge5$ the term $3s$ is immediately followed by $s$, and $j$ ends at an even term. The initial terms cover 2 and 3.

Define the real parameters $x=(m+D)/(2r)$ and $H=3D/(10r)$. For integers $k$ in $(x-H,x)$ whose prime divisors are all below $Q$, take $h=2rk$. Thus $m+2D/5<h<m+D$. This $h$ first occurs after $j$. Otherwise its controller is neither 2 (a smaller even is missing) nor $r$ (the smaller multiple $m$ is missing), hence is an odd divisor $q$ of $k$. Every even multiple of $q$ in $(b,h)$ is earlier. As in Section 1, at most $K+1$ such evens can appear before $j$ by the crossing count at $b$. But then $h-b\le2q(K+2)<(4.7/67)Y/L<3D/20$, a contradiction. Nor is $h$ the term at $j$ because $h>b$.

The even $h$ occurs by $v$, and its successor $w$ is at most $m$, which was still available through the old prime $r$. This includes the last term of the prefix at $v$. Each successor is distinct and missing at $j$. It cannot be prime because it shares a prime with $h$, and every prime of $h$ is at most $S$ and has already appeared. Since the other factors of $h$ are below $Q$, we get $w=rp$ with every prime divisor of $p$ greater than $Q$. We only need this divisibility restriction. Translating the interval for $w$ gives an injection
$$
\{k\in(x-H,x):\ \text{all prime divisors of }k<Q\}
\hookrightarrow
\{p\in(2x-35H/6,\,2x-10H/3]:\ \text{all prime divisors of }p>Q\}.
\tag{2}
$$
Both sets consist of positive integers. The right interval has length $5H/2$. Useful uniform bounds are
$$
S/34<x<8.5S,\qquad H>0.141 S/L,\qquad H>0.282x/L,\qquad H<3x/5 .
$$
They follow from $m\ge r^2$, $S/17<r\le S$, $m+D\le Y$, and the lower bound on $D$.

## 3. Certificate for $\sqrt{10^9}\le S\le20{,}000{,}000$

On this range, $900<x<170{,}000{,}000$, $H>210$, and $H>x/125$, since $L<34$. The first lower bound on $H$ uses that $S/\log(S^2)$ increases here. The [checker](check_windows.cpp) covers all real pairs satisfying these bounds and $H<3x/5$ using closed rectangles. Here is the complete certificate specification.

For each band $\mathrm{lo}\le x\le\mathrm{hi}$, use the integer $q=\lfloor\max(31622,\lfloor 2\,\mathrm{lo}/17\rfloor)/67\rfloor\le Q$. Sieve a lower set of positive integers with all prime factors $<q$, and an upper set of positive integers with no prime factor $<q$. For a rectangle $[a,b]\times[c,d]$, count lower-set integers from $b-c+1$ through $a-1$, and upper-set integers from $2a-\lceil35d/6\rceil$ through $2b-\lfloor10c/3\rfloor$. The former are all on the left of (2), while the latter include its entire right side. A strict surplus rules out the rectangle. A failed comparison causes subdivision into two closed rectangles until the strict surplus is found or the program explicitly fails.

The bands start at 900 and end at 170,000,000, with consecutive endpoints touching. Within each band, rows start at $\max(210,\lfloor\mathrm{lo}/125\rfloor)$ and continue until their lower endpoint exceeds $3\,\mathrm{hi}/5$. A rectangle may be skipped only if $c>3b/5$. These tests cover the entire required region including noninteger parameters. The checker uses integer comparisons and exact sieve counts throughout. Its completed run tested 392,145 rectangles and ruled out every pair in this range.

## 4. Analytic count for $S\ge20{,}000{,}000$

There are $N\ge H-1$ consecutive integers in $(x-H,x)$. Split them into $J=\lceil N/(\lfloor Q\rfloor-1)\rceil$ balanced consecutive blocks. Each block size $\ell<Q$ satisfies
$$
x/\ell \le 1.02(x/Q+x/H).
$$
Indeed $\ell\ge N/J-1$, $J/N\le1/(Q-2)+1/N$, $N\ge H-1$, $Q>298000$ and $H>83000$. Taking reciprocals and accounting for the final subtraction of one gives the stated bound.

If $a$ block members have a prime factor at least $Q$, choose one such prime per member. They are distinct, divide the block product and do not divide $\ell!$. If the block ends at $n$, then $Q^a\le\binom n\ell\le(en/\ell)^\ell$. Thus the excluded fraction per block is at most
$$
\frac{\log(1.02e(x/Q+L/0.282))}{L/2-\log67}.
$$
For $x\le3S$ use $x/Q\le201$, giving a fraction $<0.54$. For $x>3S$ use $x/Q<570$, giving a fraction $<0.60$. To check uniformity it suffices to insert $L_0=2\log(20{,}000{,}000)$: the ratios there are below 0.539 and 0.5994. The numerator derivative after replacing $x/Q$ by the indicated constant is less than $1/L$, whereas the derivatives of 0.54 and 0.60 times the denominator are 0.27 and 0.30.

For $x\le3S$, sieve the right side of (2) by the nine primes through 23. Its cardinality is at most $0.164(5H/2)+512$, strictly below $0.46(H-1)$ for $H>83000$. For $x>3S$, sieve by the 14 primes through 43 to get at most $0.143(5H/2)+16384$. Here $H>0.846 S/L>500000$, so this is below $0.40(H-1)$. These follow from inclusion-exclusion with at most one rounding error per divisor. Each case contradicts (2). Together with the finite certificate this excludes every additional fixed point.

## Verification status

The finite prefix generator and interval checker are ordinary compiled programs. The [accompanying Lean file](WindowLemmas.lean) formalizes supporting lemmas for the argument. A project submission for the 14-point step still requires the entire reasoning, including its uses of the earlier notes and its finite checks, to be accepted by the Lean kernel.
