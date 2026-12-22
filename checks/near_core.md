# Finite checks of the near-core construction

Run the following command in this directory using Python 3.10 or later. The script uses the standard library, exact rational averages and no external files.

~~~sh
python3 -B near_core.py
~~~

## Two explicit families

For each $t=3,4$, take $B=\{0,\ldots,3t\}$. For every $t$-subset $O$ of $B$, make one edge containing $B\setminus O$ and $3t+1$ exterior points. Use private exterior points with one exception. For the three omissions $(\{0,\ldots,t-1\}\setminus\{j\})\cup\{3t\}$, $j=0,1,2$, use one common exterior point in place of one private point each. This creates intersections requiring trimming in Section 4.

The script checks the traces, exterior multiplicities and omission counts. These facts give $\tau=t+1$. If a proposed transversal of size $t$ has $k$ points in $B$, the $\binom{3t+1-k}{t-k}$ edges omitting those points outnumber $3(t-k)$. Each exterior point meets at most three of them. Any $t+1$ points of $B$ meet every edge.

For locality, an empty intersection requires the omissions to cover $B$, so at least four edges are needed. For four, at most $\lfloor(t-1)/3\rfloor$ points can belong to all four omissions. If two edges use the common exterior point, their omissions together have size $t+1$. The other two omissions must partition the complement, leaving no commonly omitted point. Three marked edges among four cannot cover $B$ by their omissions. For five or more edges the exterior contribution alone is at least $5(3t+1)-2$. The script checks the resulting union lower bounds against $3r-3$.

## What is exercised

The seed omissions are three consecutive disjoint blocks of size $t$. The script builds the lists from actual edges, checks all ordered pairs in each list, takes every possible one-point trim into the row comparisons, and rounds the two inclusion functions in each region. Here the two functions have the same unit of full mass. For one starting target the chosen trim keeps the exterior point. Both representatives are checked. Every unordered equal split of each starting target then receives a common completion and two new lists witnessing support. The same completion is reused for the reverse order.

The script checks the signed comparison in Section 7 for every permutation of the units and every nested pair of exchange sizes through $\lfloor t/2\rfloor$. For $t=4$, 1,728 comparisons use two distinct positive sizes. It tests all balanced complements against every edge, performs the deletion in Section 8, and independently minimizes the number of hits in the constructed $K$.

| $t$ | $r$ | Edges | Splits | Splits using a trimmed row | Nested comparisons | Core size | Minimum hits |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 17 | 120 | 30 | 10 | 222 | 9 | 6 |
| 4 | 22 | 715 | 105 | 35 | 3,726 | 12 | 8 |

Seven negative controls per family cover a smaller edge size with an explicit locality violation, omitted trimming, duplicate representatives, an intersecting completion, a wrong target, a changed exchange identity and a corrupted core.

**Scope.** These examples have $z=4$, lists of size $t$ and the extra structure of dense traces on $B$. They violate the contradiction assumption $100000z\le t$. They exercise specific choices on genuine local families. They do not prove the long-list estimates, general rounding argument, large-defect exclusion or the improved constant.
