# A direct check at the exceptional activity

The range-five charge is **Zhang and Cui's example**, supplied in [minus.json](https://github.com/DelicateNorman/pc-open-questions-20261216/blob/a273f64d40f29fd4430cf1324846f724d16511a8/square/minus.json). We verify it independently with the original transfer matrix. The following finite check covers every circumference $N>5$. It is separate from the proof excluding other activities.

## A local commutator entry

Fix two legal rows $x,y$. Encode their bits by $p_i=x_i+2y_i$, so two consecutive symbols are admissible precisely when their bitwise AND is zero. Divide the entry of $QT-TQ$ by $(-1)^{|y|}$. Pad each term by identities on the right to length $r=5$.

For a fixed translate, take the $r+2$ symbols consisting of its support and the two immediate neighbors. An overlap of $x$ and $y$ outside this window kills both terms, since a local operator cannot change the overlap. Otherwise the value is a function $d$ of this window. For a word of coefficient $c$, let $a$ be its target bits and $b$ its source bits on nonidentity sites.

* For $QT$, if $x$ agrees with $a$, replace those bits by $b$. Add $c$ if the new row is legal and disjoint from $y$.
* For $TQ$, if $y$ agrees with $b$, replace those bits by $a$. Subtract $c(-1)^{|a|-|b|}$ if the new row is legal and disjoint from $x$.

It is enough to check legality inside the window, since neither outer bit changes. This is `local` in [check_telescope.py](check_telescope.py).

## All sizes from eleven on

**Disjoint rows.** Use the graph of legal words of length six on symbols $0,1,2$. Every legal word of length seven is an edge from its prefix to its suffix. Starting at the all-zero vertex, set its potential to zero and propagate by adding $d$ on each edge. Every vertex is reachable by appending its six symbols to the all-zero word. The program checks that all 239 vertices are visited and that all 577 edges agree with the potential difference. The windows along any cyclic pair of rows therefore sum to zero by telescoping.

**Overlapping rows.** Choose any common occupied site. Only the five translates covering it can contribute. All their windows lie in the patch of eleven sites centered there. If there is a further common site outside the patch, every contribution vanishes. Otherwise each window contributes $d$ precisely when it contains all overlaps in the patch, and zero otherwise. The program checks that the sum vanishes on all 4,096 legal patches with central symbol 3. This includes every possible cyclic patch when $N\ge11$, even if there are additional restrictions at its seam.

Reflection commutes with the transfer matrix. Hence both orientations commute. They are nonscalar for $N>10$ by the independent orbit sums of Section 4 of the paper, since the nonempty word `UDIUD` has coefficient one in the given orientation.

## Small sizes and control

For $6\le N\le10$, [check_exception.py](check_exception.py) builds both full matrices, tests every entry of their commutator and exhibits nonzero off-diagonal entries of each charge. It also checks $N=11,15$ and rejects the same charges at $+1$ using the empty input column. All arithmetic here is integral. Each row or column of $Q$ has absolute sum at most $N\sum |c|$, and each transfer entry has absolute value at most one. These bounds are far below the signed 64-bit limit for the sizes tested.
