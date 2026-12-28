# Results and proof ideas

[Back to the papers](README.md) · [Collected volume](output/pdf/collection.pdf) · [Lean sources](Conjectures.lean)

Numbers refer to Hoàng Xuân Thanh’s [*Greedy Sequences Avoiding Linear Expressions*, v2.1](https://doi.org/10.5281/zenodo.25410610). Each paper explains the scope of its formalization.

## Common model

Let $c=(c_0,\ldots,c_d)$ have integer entries with $c_d\ne0$. Set $S=\sum c_j$, $a_i=i+1$ for $0\le i<d$, and $f_k=\sum_{j=0}^d c_j a_{k+j}$. At step $k+d$ let $v(x)$ be the proposed $f_k$ with last input $x$. Take the least integer larger than the last selected term such that

$$
x\notin\{f_j:j<k\},\qquad v(x)\ne x,\qquad v(x)\notin\{a_j:j<k+d\}.
$$

A run dies if no such candidate exists. The book also assumes $c_0\ne0$. Our [general model](Conjectures/Greedy/Model.lean) permits $c_0=0$ and uses predecessor 0 when $d=0$. Write $A$ for the set of selected terms and $g_i=a_{i+1}-a_i$. The predicates `Form.Legal` and `Form.Run` include all three exclusions and the least-choice rule. In particular the premise `F.Run a` does not include any bound, density, automaticity or periodicity assumption.

## Signed coefficients and positive sums

**Conjectures 1.17 and 1.18.** For $S\ge2$ every infinite run has a uniform, effective bound on its gaps. The indicator of $A$ is $S$-automatic. The implication from bounded gaps to automaticity is already Theorem 1.9 of the book. [Paper 01](output/pdf/signed.pdf) proves the gap bound and formalizes the automaticity construction and a finite survival test.

The counting argument tolerates collisions and changes of direction. Write $C=\sum|c_j|$ and $w_i=a_{i+d}-a_i$. Suppose $f_i$ belongs to one interval of length $L$ for each $i\in I$, with $w_i\le dBL$. Set $D=d(1+(2C+1)dB)+1$ and $T=4D$. Short windows with $w_i\le T$ have $Sa_i$ in an interval of length $L+2CT$, so their number is at most $1+(L+2CT)/2$. For long windows use the potential $Q_i=\sum_{j<d}a_{i+j}$. Its increment is $w_i$. The values of $Q_i$ on those windows have diameter at most $DL$ and are separated by at least $T$. Adding the bounds gives

$$
4|I|\le 3L+16CD+8.
$$

For large enough $L$ the old outputs cannot cover the next $L$ candidates. A separate argument finds a window whose width is small relative to its first term. From that point, a short candidate has $v(x)>x$ and the counting argument propagates the bound. See [packing](Conjectures/Greedy/Packing.lean), [induction](Conjectures/Greedy/Bounded.lean), [survival](Conjectures/Greedy/Survival.lean) and [automaticity](Conjectures/Greedy/Automatic.lean).

For the pairs $(-t,t+2)$, $t\ge1$, the trial value $2x+t(x-a_i)$ is always greater than $x$. The interval argument then applies from the first step and yields the bound $16(2t+2)(4t+7)+9$. A [separately compiled Lean example](examples/Pairs.lean) gives explicit bounds for $(-7,9)$ and $(-9,11)$ from Appendix A.2, item 6. This example is not part of the 170 exported library targets.

**Conjecture 1.22.** For $S\ge2$ eventual gap periodicity is equivalent to agreement on a tail with a nonempty periodic $P\subseteq\mathbb Z$ satisfying $H_c(P)=\mathbb Z\setminus P$, where $H_c$ applies the form to consecutive points of $P$. Multiple residue classes are allowed. A shift by $q$ in selected points produces a shift by $Sq$ in outputs. One finite residue test therefore suffices for the fixed-point condition. Actual agreement with the greedy initial conditions is required. [Paper 10](output/pdf/traps.pdf) also gives an effective test from the coefficients and [finite certificates](Conjectures/Traps/Certificate.lean). General periodicity testing for automatic sets has a long history, including [Honkala's theorem](https://www.numdam.org/item/ITA_1986__20_4_395_0/).

**Nonnegative coefficients.** For $d\ge1$ with positive endpoints and nonnegative internal entries, the only vector giving ultimately periodic gaps is $(1,1)$. For these vectors the forbidden values are strictly increasing and enumerate the holes. A tail shift can be pulled back to the start. A minimal shift $a_{i+h}=a_i+q$ gives a shorter shift $f_{i+t}=f_i+q$, $0<t<h$. The boundary inequality $f_{h-1}\le Sq$ forces $c_0\ge\sum_{j=1}^d j c_j$. Unless there are just two equal coefficients, strict dominance forces $g_{i+t}=g_i$, contradicting minimality. Equal coefficients greater than one give the same contradiction using the first two gaps. This treats the nonnegative part of §3.9, question 7. See [paper 11](output/pdf/positive.pdf) and [the classification](Conjectures/Positive/Theorem.lean).

## Sums at equally spaced positions

Use one-based subscripts in this paragraph. For $s\ge2$, $d\ge1$ and $P=s(s-1)d/2$, put

$$
\Lambda(k)=\sum_{j=0}^{s-1}a(k+jd)-(s+1)k,\qquad
\Delta(n)=\left\lfloor\frac{(s+1)n-1}{s}\right\rfloor-a(n).
$$

Both sequences are nonnegative and $s$-automatic in the term index. Their maxima are $P-1$ at $k=1$ and $\lfloor(P+s-2)/s\rfloor$ at $n=P+s-1$, respectively. Summing over $d$ consecutive starting positions turns spaced samples into one interval. Comparing areas for a discrete inverse controls the block sums. A bounded window of the resulting error sequence then suffices to read the index one digit at a time.

For $s=2$ this covers the outstanding case $4\mid d$, $d\ge36$ of **1.21 and 2.20(a)**. It also gives both upper bounds in **1.24**, some cases of which were already known. **2.20(b) is false.** Positions $0,3,6$ coincide modulo 3, yet $3\le\Lambda(k)\le8$ with both endpoints attained. More generally all $s\ge3$, $\gcd(s,d)>1$ give counterexamples. See [paper 03](output/pdf/progressions.pdf), [general theorem](Conjectures/Progressions/Theorem.lean), [counterexample](Conjectures/Progressions/Counterexample.lean) and [certified digit evaluation](Conjectures/Progressions/Automatic.lean).

## Sum one

**Conjecture 1.20 is false.** For $c=(6,-6,6,-8,-10,16,-3)$ a run exists since the trial map has slope $-3$. Return to zero-based indexing. For every $r\ge0$ the following formulas locate an actual gap.

$$
3n_r=112\cdot4^r-10+12r,\qquad 3Y_r=224\cdot4^r-32+15r,\qquad
a_{n_r}=Y_r,\quad a_{n_r-1}=Y_r-14\cdot4^r-1 .
$$

At $a_n=y$ retain the six most recent terms
$(y-3m-7,y-3m-4,y-3m-2,y-3m-1,y-3m,y)$ with $m\ge5$, $y\le18m-22$ and all old outputs at most $y$. For the last five gaps $d_j$, most recent first, trial gap $g$ at $u$ gives output $u+12d_1+2d_2-6d_3-6d_5-3g$. A finite seed check gives $(n,y,m)=(34,64,5)$. Following a fixed initial block, a string of $12m-13$ copies of $(2,1)$ and a fixed closing block, a jump of $12m-3$ restores the conditions at

$$
(n+24m-4,\ y+48m-11,\ 4m-1).
$$

The run has lower density $1/2$ and upper density $8/13$. Its indicator is not automatic in any integer base $b\ge2$. See [paper 04](output/pdf/jumps.pdf), [gap formulas](Conjectures/Jump/Theorem.lean), [densities](Conjectures/Jump/Density.lean) and [nonautomaticity](Conjectures/Jump/Nonautomatic.lean).

Three positive results complement this example.

- [Paper 05](output/pdf/unit.pdf) gives two sufficient conditions for periodic gaps in an infinite run with $S=1$. They include all two-term forms. [Lean statements](Conjectures/Unit/Theorem.lean).
- [Paper 02](output/pdf/dyadic.pdf) proves **6.11**. For $(-t,t+1)$ with $t=2^e-2$, $e\ge2$, the gap word is precisely $G_e$ repeated from the start. The least period is $t(t+1)+(e-2)2^{e-1}+1$, and the span is $2t(t+1)$. [Word definitions](Conjectures/Dyadic/Words.lean) and [proof](Conjectures/Dyadic/Theorem.lean).
- [Paper 06](output/pdf/backward.pdf) treats $(p,1-p)$ for every $p\ge2$. On positive compositions of $H=p-1$ use the permutation $[H]\mapsto1^H$, $[x,y]w\mapsto w[x+1]1^{y-1}$. The least gap period is twice the first return time of $1^H$. For $Q=2^e$, the period and span are $(3^e-1,Q^2-1)$ at $p=Q$ and $(3^e+1,Q^2+Q+1)$ at $p=Q+1$. See [first-return algorithm](Conjectures/Orbit/Compute.lean) and [closed families](Conjectures/Pascal/Theorem.lean).

## Spectral and dynamical questions

**Both clauses of 1.19 fail** for minimal most-significant-digit-first membership machines with leading zeros. For $(t,t)$, $t\ge2$, base $b=2t$, the spectrum is $\{b,1,-1\}$ but the running maximum of $|(b+1)(i+1)-ba_i|$ has order $\log X$ for $a_i\le X$. Even the parity of the terms is not $b$-automatic. In contrast, $(1,0,1,1,1,0,1)$ has base 5, spectrum $\{5,3,1,0,-1\}$ and $1\le 6(i+1)-5a_i\le19$. Both endpoints occur. See [paper 08](output/pdf/spectral.pdf), [the three-state family](Conjectures/Spectral/Theorem.lean) and [the 15-state example](Conjectures/Hidden/Theorem.lean).

**Appendix A.2, question 5.** For exact digit transitions on windows, sufficiently long digit suffixes make the refined window independent of the choice of a lift of a given coarse state. The final strongly connected components correspond bijectively and have unchanged periods. With a unique aperiodic final class in the joint machine this yields frequencies and reversal identities for words of every length. Separate single-class assumptions on the two sides are not used as a substitute for the joint hypothesis. See [paper 09](output/pdf/windows.pdf), [window lifts](Conjectures/Windows/Lift.lean) and [reversal](Conjectures/Windows/Reversal.lean).

**Nonpositive sums.** For $S<0$ an infinite run is cofinite. For $S=0$ existence of natural density, bounded gaps and eventual gap periodicity are equivalent, with a sound and complete finite witness for periodicity. This does not imply that every infinite zero-sum run is periodic. See [paper 07](output/pdf/nonpositive.pdf), [negative sums](Conjectures/Nonpositive/Theorem.lean), [density](Conjectures/Nonpositive/Density.lean) and [witnesses](Conjectures/Nonpositive/Verify.lean).

## A nonregular increasing enumeration

**Appendix A.2, question 9 has a negative answer.** For $(1,-2,2,1)$ the value set has a minimal 89-state binary membership automaton. Neither the parity of the increasing enumeration nor its gaps are 2-automatic, even after prepending a finite sequence. In particular the enumeration is not 2-regular. The proof checks a local rule on 183 triples of consecutive states. It then locates a special selected multiple of four immediately before a long interval of ordinary period four. In index coordinates this marker drifts an unbounded but sublinear distance from a fixed dyadic boundary. Any proposed finite coloring of prefixes forces two aligned blocks to agree, yet the increments over three successive gaps are 3 and 4 at corresponding locations.

Let $A(n)$ count selected integers up to and including $n$. The density is $3/4$, and

$$
n-A(n)-\lfloor n/4\rfloor=\Theta(n^{\log_2\lambda}),\qquad
1.781668504740113<\lambda<1.781668504740114,\qquad \lambda^6<32.
$$

The factor is the unique root of an explicit degree-23 polynomial in this interval. An integer certificate compares a real eigenvector to the weight of a complete block of length $2^{17}$. This gives uniform bounds on each dyadic annulus. The exponent is about $0.833229$, strictly below $5/6$. The book had numerical evidence for this distinction. See [paper 12](output/pdf/enumeration.pdf), [the negative answer](Conjectures/Index/Theorem.lean#L56), [minimality](Conjectures/Index/Minimal.lean#L69), [growth bounds](Conjectures/Index/Rate.lean#L104) and [evaluation by rank](Conjectures/Index/Select.lean#L95). The additional collision counts in sections 4 and 10 use the written argument and [a separate finite check](scripts/check_collisions.py).
