# Two lower bounds for prescribed colour counts

[Statements and quantifiers](README.md) · [Declaration map](CLAIMS.md) · [Earlier work](PRIORITY.md)

Let $F_t$ consist of $t$ triangles on $2t+1$ vertices sharing one centre. A rainbow copy has $3t$ **distinct** colours. In particular, distinct blades cannot reuse even one colour. Edges between the blades play no role.

Let $S$ be the vertex set of a complete graph, $n=|S|$. A symmetric map $c$ supplies the colours. The diagonal is ignored. Choose a palette $B$ of small colours. Each small colour occurs on at most $b$ undirected edges, and every colour on at most $A$ undirected edges, where $b\ge1$ and $A\le b^2$ are integers. For $T\subseteq S$, let $M(T,B)$ be the number of small edges inside $T$. In Lean, `mass c T B` counts both orientations and equals $2M(T,B)$.

The difficulty with prescribing $M(S,B)$ is that it can be concentrated at a small set of vertices. A deletion argument must control the number lost even when the next vertex has many incident edges of some large colour.

## 1. Triangles at a centre

Mark every rainbow triangle through $v$ by its two other vertices and its three colours, using disjoint types of marks. Two disjoint mark sets give precisely a rainbow butterfly with centre $v$. A maximal disjoint family in a colouring with no rainbow $F_t$ has at most $t-1$ members. Their marks hit every triangle through $v$. A vertex mark can be replaced by its spoke colour, since two triangles sharing an outer vertex share the edge to it. Thus every centre has a list $D_v$ meeting the colours of each of its rainbow triangles. We can take the convenient bound $|D_v|\le q=5t+12$.

For $t=2$ we need more. At $v$ the triples of colours themselves are pairwise intersecting. Choose one triple $P$. For each $d\in P$ that can be avoided, add a triple avoiding $d$. Let $D_v$ be the union, of size at most 12. Let $E_v$ be the subset of $P$ common to all triples. Take both sets empty if there is no triangle. We use two consequences.

* Every $d\in E_v$ occurs in every rainbow triangle through $v$.
* If a rainbow triangle through $v$ contains a spoke colour $d\notin E_v$, one of the **other** two colours lies in $D_v$. Indeed the triangle intersects a chosen triple avoiding $d$. Use $P$ itself when $d\notin P$.

See [Windmill](Rainbow/Windmill.lean), [Guard](Rainbow/Guard.lean) and [SmallRow](Rainbow/SmallRow.lean). The [undirected equivalence](Rainbow/FanGraph.lean) checks both directions against the adjacency relation.

## 2. A degree estimate

Suppose $|D_v|\le q$, $q\ge12$, for all $v$. In a subset $T$, assume that for each colour of $I$, no vertex has more than $s$ neighbours in that colour, with $s\ge b$. Then each vertex has at most $2qs$ neighbours in $I$.

Fix $v$ and discard spokes with colours in its list, losing at most $qs$. Let $W$ be the other $I$-neighbours. Among ordered pairs $(x,y)\in W^2$, at most $|W|s$ have equal spoke colours, including the diagonal. At most $2|W|s$ others have joining edge of one of the two spoke colours. For every remaining pair the triangle at $v$ forces the joining edge into $D_v$. Hence

$$
|W|^2\le 3s|W|+2qA\le 3s|W|+2qs^2.
$$

This implies $|W|\le qs$. We use this [estimate](Rainbow/SmallRow.lean) both to find a star and to control the loss at the end of the argument. In particular the full degree in $B$ is at most $2qb$. For the butterfly we use the looser $100b$.

## 3. Butterfly bound

We show, without an additional restriction on the host order,

$$
M(S,B)\le 10^{12}b^2+500000000 A(1+\ln n).
$$

Take $n\ge1$ here and below when writing a logarithm. Lean also handles the empty set with its convention for $\log 0$.

### Choosing the centre

Fix a current set $T$ of $x>10^6 b$ vertices. Let $f_T(i)$ count the vertices $y\in T$ with $i\in D_y$. Then $\sum_i f_T(i)\le12x$. Call $i$ frequent if $10000 f_T(i)>x$. There are at most 120000 frequent colours. Remove from the possible centres all endpoints of **any** small edge of frequent colour, including edges to $S\setminus T$. At most $240000 b$ vertices are lost. Denote the remaining set by $U$, so $2|U|\ge x$.

Let $P$ consist of colours with $x f_T(i)>10^6 A$. All $P$-edges in $T$ have oriented mass at most $24 x^2/10^6$, by summing the frequency condition and using the cap $A$ (the zero-cap case is immediate).

There is a vertex $v\in U$ with more than $x/400$ neighbours in $T$ of some colour $r\notin P$. Otherwise apply Section 2 on $U$ with all colours outside $P$ that occur there and $s=\lfloor x/400\rfloor$. Each row sees at most $100s$ such neighbours and hence at least $x/5$ neighbours in $P$. Summing over $U$ contradicts the mass estimate. Thus for the star leaves $R$ and its red colour $r$,

$$
|R|>x/400,\qquad x f_T(r)\le10^6 A,\qquad 10000 f_T(r)\le x .
$$

The last inequality uses $x>10^6 b$ and $A\le b^2$. Red is not small. All small edges from $v$ have infrequent colours. See [Frequency](Rainbow/Frequency.lean) and [Selection](Rainbow/Selection.lean).

### Charging to a short palette

Call $y$ active if $E_y$ contains a small colour. We apply the same step in two situations.

1. All of $T$ is active. Count the small neighbours $u$ of $v$ **anywhere in $S$**.
2. All of $T$ is inactive. Count the small neighbours $u$ of $v$ **inside $T$**. Set aside those with $r\in D_u$. Their number times $x$ is at most $10^6 A$.

For each counted $u$ still under consideration, write $d=c(v,u)$. Use the palette $J$ consisting of red and all frequent colours. Consider $y\in R$ and put $e=c(u,y)$. Exclude leaves listing $r$ or $d$ (at most $2x/10000$) and those with $e\in B$ (at most $100b$). If $e\notin J$, then $vuy$ is rainbow. The list at $y$ forces $e\in D_y$.

In case 1 a common small colour at $y$ has to be $d$, since $r,e$ are not small. This contradicts the exclusion of leaves listing $d$. In case 2, $d\notin E_u$, and $r\notin D_u$, so the strengthened intersection property forces $e\in D_u$. Each infrequent colour of $D_u$ is listed by at most $x/10000$ leaves. This last exception thus costs at most $12x/10000$.

In both cases at least $x/1000$ leaves send a $J$-edge to $u$. Across distinct $u$ these ordered pairs are distinct, and their total is at most $2|J|A$. Restoring the exceptions, the degree being counted satisfies

$$
x\cdot\text{degree}\le (10^6+2000\cdot120001)A\le 250000000 A .
$$

This is [butterfly_step](Rainbow/ButterflyStep.lean). The list at the leaf is essential. Without it each $u$ could use its own twelve colours for all its edges to $R$.

### Summation

Delete active vertices from the set of active vertices, counting their **full** rows each time. This overcounts some edges, which is harmless for an upper bound. At size $10^6 b$ or below the remaining sum costs at most $10^8 b^2$. Apply the second deletion to the subgraph induced by the inactive vertices. Its terminal cost is at most $10^{12}b^2/2$ undirected edges. Each deletion sequence pays at most $250000000 A(1+\ln n)$ before reaching its terminal size, by summing $1/x$. The two estimates yield the displayed bound. See [ButterflyBound](Rainbow/ButterflyBound.lean) and [Harmonic](Rainbow/Harmonic.lean).

## 4. More blades

For arbitrary $t\ge1$ suppose additionally that

$$
An\le b^3,\qquad n^2\le b^3.
$$

The conclusion of [fan_bound](Rainbow/FanBound.lean) is $2M(S,B)\le C_t b^2$ when the colouring avoids $F_t$. The stronger intersection property from Section 1 is unavailable in this argument.

Put $q=5t+12$, $m=100q(q+4)$. Call a small edge doubly marked if its colour is on both endpoint lists. For each small colour $i$ let $a_i=f_S(i)$. Its doubly marked oriented mass $e_i$ is at most $\min(a_i^2,2b)$. In either case $n a_i\le b^2$ or $n a_i\ge b^2$, we have $n e_i\le2b^2 a_i$. In the second case use $n^2\le b^3$ to get $n\le ba_i$. Summing gives the relaxed bound $4qb^2$ on doubly marked mass. For the other edges we count at least one orientation $v\to u$ with $c(v,u)\notin D_u$. Write $z_v$ for this outgoing count in the full graph. Thus $2M(S,B)\le4qb^2+2\sum_v z_v$. See [Double](Rainbow/Double.lean).

### The change of scale

Let $T$ have size $x>m^2b$. The local test for frequency becomes $mf_T(i)>x$. Remove centres incident to small edges of these colours, at most $2mqb$ vertices. For selecting the red colour use a **global** test, excluding the palette

$$
P=\{i:x^2 f_S(i)>m b^3\}.
$$

Its oriented mass in $T$ is at most $2qx^2/m$, since $\sum_i f_S(i)\le nq$ and $An\le b^3$. As in Section 3, apply Section 2 with $s=\lfloor x/(16q)\rfloor$ on the remaining half or more of the set. If no star exists, every remaining vertex has at least $x/5$ neighbours in $P$, contradicting $m\ge100q$. We therefore obtain a centre $v$ with an $r$-star of size greater than $x/(16q)$ such that

$$
x^2 f_S(r)\le m b^3,\qquad mf_T(r)\le x.
$$

See [Incidence](Rainbow/Incidence.lean) and [FanStar](Rainbow/FanStar.lean).

For each $v\to u$ with $r\notin D_u$, the argument of Section 3 works with ordinary lists alone because $d=c(v,u)\notin D_u$. When $e=c(u,y)$ is outside red and the frequent colours, excluding leaves listing $r,d$ and excluding small $e$ forces $e\in D_y\cap D_u$. At most $qx/m$ leaves are lost to these infrequent colours, $2x/m$ to the listed $r,d$, and $2qb\le x/m$ to the small edges. Since $m\ge16q(q+4)$, at least $x/m$ leaves remain to charge. Red and the locally frequent colours cost at most $2(mq+1)A$ oriented edges in all.

Set $J=m+2m(mq+1)$. Restoring the at most $f_S(r)$ exceptions and using $xA\le b^3$ gives the [inverse-square step](Rainbow/FanStep.lean)

$$
x^2 z_v\le J b^3.
$$

The count $z_v$ still includes targets outside $T$. This explains the use of $f_S$ instead of $f_T$ for this test.

### Integer potential

Write $K=(2qm^2+J)b^2$. For $x=|T|\ge m^2b$ we prove

$$
x\sum_{v\in T} z_v+Jb^3\le xK .
$$

At the cutoff use $z_v\le2qb$. Above it, delete the selected $v$, use the inequality at $x-1$ and $x^2z_v\le Jb^3$. The step is the integer form of $1/x^2\le 1/(x-1)-1/x$. Below the cutoff the same row bound suffices directly. Consequently $\sum_v z_v\le K$. The code takes $C_t=4q+2(2qm^2+J)+1$. See [FanBound](Rainbow/FanBound.lean).

## 5. From counts to the least eventual order

Both lower bounds use half the labels for small colours, up to rounding. Assign $b$ edges to each of $\lfloor k/2\rfloor$ such labels and distribute the remaining edges as evenly as possible among the rest. Both use $A=\lfloor n^2/k\rfloor+1$. The proofs check the integer remainders and exhibit a symmetric realization without any avoidance requirement.

* For $F_2$ put $f(k)=\sqrt{k^3/\ln k}$, $n=\lfloor f(k)/10^{12}\rfloor$, $b=\lfloor k/(2\cdot10^{13})\rfloor$. The [cycle project's budget lemma](Rainbow/Budget.lean) applies with $R=10^{12}$, $T=500000000$, $U=0$. For all sufficiently large $k$ the small total exceeds the bound in Section 3. See [FanThreshold](Rainbow/FanThreshold.lean).
* For $F_t$ take $R=C_t$, $P=4R$, $L=4P$, $n=\lfloor k^{4/3}/L\rfloor$, $b=\lfloor k/P\rfloor$. Now $n^3L^3\le k^4$ and eventually $n\ge2k$. The rounding estimates in [FanBudget](Rainbow/FanBudget.lean) give both additional cap conditions and a small total exceeding $R b^2$. This contradicts even the relaxed bound of Section 4.

Every realization of the corresponding vector therefore has the required rainbow graph. A universal threshold $N$ must exceed this one bad order. For integer $N$, $N>\lfloor a\rfloor$ implies $N>a$. This reasoning requires no monotonicity of feasibility at a single order.

For the other direction the [upper construction](Rainbow/Upper.lean) and [realization](Rainbow/Realize.lean) already supply, for every sufficiently large $k$ and every $n\ge800 f(k)$, all distributions without any rainbow cycle. Each nonempty windmill contains a triangle. Rounding the cutoff gives the coefficient $801$ for the least threshold. [Results](Rainbow/Results.lean) transfers these statements to the undirected graph.
