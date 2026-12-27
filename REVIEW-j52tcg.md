# Checking the near-core construction

For [j52tcg](https://erdosproblemaday.com/submission/j52tcg), the written task is to construct **one** $3t$-set $K$ with

$$
2t\le |E\cap K|+8550z\quad\text{for every edge }E,\qquad
z=r+2-5t,\quad 100000z\le t .
$$

This is exactly the missing input of [nearCore](formal/Core.lean#L422-L433), which concludes False. The [separate denseCore theorem](formal/Core.lean#L412-L420) assumes $|K|+3t+2\le3|E\cap K|$ on all edges and concludes $16t\le3r$. Only the latter theorem needs that stronger trace hypothesis.

## From the local hypothesis to the lists

The [finite Instance](formal/Core.lean#L229-L238) uses avoidance of every set of size at most $t$. Given $\tau>t$, build a depth-$t$ branching tree, choosing at each node an edge avoiding the points already chosen, including at the last level. A transversal of size at most $t$ could follow fresh points down to a disjoint edge. This gives a finite witness family. For span, apply the local hypothesis to all its edges contained in the proposed set. If there are none, any point of an edge witnesses the vacuous implication.

Use $m=t+s$ for the least pair intersection and write $\Delta=z-3s$. [Section 2](paper.tex#L76-L114) gives $s\ge1$ and $\Delta\ge0$. The triple estimate there applies only when the triple intersection is at most $t$. The following checks track that restriction.

* [Lists](paper.tex#L183-L231). For $P=B\cap C$ of size $m+x$, the selected blocks in $P$ have size $s+x$ and disjoint supports. A list entry meets $P$ in a nonempty subset of its block because all triples meet. In particular $|B\cap C\cap E|\le s+x\le s+4\Delta<t$. The estimate at $B$ gives $m+x+|B\cap E|-|P\cap E|\le2t+s+\Delta$, hence $l_E+|B\cap E|-m\le\Delta$. For two distinct entries the common intersection of all four edges is empty. Their excess is exactly
  $m+x+|E\cap V|+|F\cap V|+|(E\cap F)\setminus V|$
  where $V=B\cup C$. Substitution gives the off-union bound. Adding the mean of the two entry sizes in $V\setminus P$ gives $|E\cap F|\le 2t+\Delta-x$, since $l_E\le\lambda_E$ and likewise for $F$.
* **Two sampling conventions.** The outside-overlap estimate uses independent draws with replacement. Its diagonal correction over $\Delta+x$ costs at most $(3t+2s-2)/N$. For distinct lists, use the pointwise inequality $2pq\le p^2+q^2$ on the two inclusion probabilities. The [retained pair](paper.tex#L232-L259) instead starts as a uniform ordered pair of distinct entries. Its two marginals are uniform before retention. Conditional on the first entry, a rejection has probability at most $N/(100(N-1))$. Indeed $s+x\le4z$ gives $N\ge(100000-38)/4>20000$.
* **Representatives after trimming.** If the row $R$ is trimmed, the retained first entry has at least $N/100$ large neighbours. The first two bounds in [the trimming argument](paper.tex#L265-L289) give $|R\setminus A|\le2\Delta$ because $l_E\le\lambda_E$. In particular two neighbours share at least $2t-4\Delta$ points on $R$ and at most $5\Delta$ off it. Since $H,H'$ are disjoint on $R$, six neighbours with $|A\cap H\cap H'|>t$ would use more than $6t-75\Delta>r$ points of $H$ off $R$. Excluding those at most five neighbours still leaves two representatives. Now the triple estimate is legal, and the $t-3\Delta$ points on $R$ shared by $A,H'$ cannot belong to $H$. This gives $\alpha\le4\Delta$ and symmetrically $\beta\le4\Delta$.
* **Comparison.** In [the row comparison](paper.tex#L290-L321), both representatives use at least $d-b-\Delta-a-s-7\Delta$ points in a region of size at most $d+\Delta$, with overlap at most $5\Delta$. Thus $d\le2a+2b+2s+22\Delta$. A supported target loses a further $j-a$ points and the other loses $j'-b$, giving $t-2j-2j'-22z$. For a target of expected single-entry deficit $b_0$, the unconditioned sum of the two deficits is $2b_0$. Divide the nonnegative cost including trimming by the retention probability to get $j\le(2b_0+\Delta)/0.989$.

## From three units to arbitrary splits

In [the rounding lemma](paper.tex#L322-L350), the mass used to test $f_p$ is $f_{1-p}$, which explains the reversed error terms. On a non-axial supporting face the maximizing units differ only on ties. Order the two extreme units by the first coordinate and exchange tied elements. Just before the first crossing of the desired first coordinate, the second is at least its target because the supporting line has negative slope and contains a dominating point. At the crossing it loses at most one. This produces a single unit satisfying both inequalities.

[Section 5](paper.tex#L351-L400) uses independent draws from the three lists. With $X=\sum_i x_i$, the bound $d_i\le w+2x_i$ gives $2w+2\sum d_i\le8w+4X$. The weighted sum of the three $v_i$ is at most $4z+0.04s+6.015X$. After the two rounding errors the total is at most
$8w+4z+10.015X+2.04s\le14.015z$
using $w\le z-2s-X$ and $X\le z$. Hence $(2\cdot14.015+1)/0.989<30$. The three starting units are disjoint because they lie in disjoint regions.

For [each split](paper.tex#L401-L476), fix its representative and the two avoiding edges before choosing the common completion $L$. Here $c\le38z<t$. The loss in moving from $L_0$ to $L$ is the larger of the forbidden overlap with the starting target and the positive excess over $t$, since forbidden points can be discarded first. Both are bounded by $\max(j,\Delta)$. The four regions in the overlap estimate cost together at most

$$
2(c+\Delta-\gamma)+2a+s+4\Delta+|R\setminus A|
       +1.004z+2.005(\alpha+\beta).
$$

Without trimming this is bounded by $4a+3s+12.01\Delta+1.004z\le4a+13.02z$. With trimming use $a=0$, $c\le s+7\Delta$, $|R\setminus A|\le2\Delta$ and $\alpha+\beta\le8\Delta$, giving $3s+38.04\Delta+1.004z\le39.05z$. Adding the deficit of $P$ and the cost of moving to $L$ gives at most $2j+5a+15.02z$ in the first case when $j\ge\Delta$ and at most $2\Delta+5a+15.02z$ otherwise. Both are below $230z$. In the second case the bound is at most $60z+8z+39.05z$. Thus $(460+1)/0.989<470$. The row choices for the two completed targets can differ. The completion $L$ is the same. Their comparison loss is $\eta=(4\cdot470+22)z=1902z$.

## Why the two exchange sizes suffice

Fix one completion for every exchange, using that same completion in reversed comparisons. In [Section 7](paper.tex#L477-L561) the equal-size bound makes adjacent missing sizes differ by at most $2\eta$. The dichotomy puts each size at most $4\eta$ or at least $a-4\eta$, where now $a=\lfloor t/2\rfloor>15\eta$. The two ranges cannot be crossed in one adjacent move. All argument pairs are connected by such moves because one may introduce a set in the third unit and change the two original arguments in succession.

In the large alternative, the four missing sets have six pair overlaps. For fixed first or second argument the two respective caps are $3\eta$ and $7\eta$. For a diagonal pair an overlap exceeding $3\eta$ permits a smaller exchange of size $b'=\min(4\eta,\text{overlap})$. Its missing set must meet two disjoint $a$-sets in at least $b'-\eta$ points each while having size at most $b'+\eta$. Thus $b'\le3\eta$, a contradiction. Subtracting the six overlaps gives $4a-42\eta\ge 2t-2-79884z>t$. This rules out the large alternative.

Finally [Section 8](paper.tex#L562-L588) loses $471z+4\eta=8079z$ on a balanced complement. For each edge the removed unit can be chosen to collect at least $t-471z$ more hits. The union $K$ of the three original units is fixed independently of that choice. This gives $2t-8550z$ hits throughout, precisely the input to nearCore.
