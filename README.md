# Prescribed colour counts force a rainbow butterfly

[中文说明](README.zh-CN.md) · [Proof](PROOF.md) · [Claim audit](CLAIMS.md) · [Prior work](PRIORITY.md) · [Kernel transcript](verification/check.txt)

Let $F_t$ be $t$ triangles sharing exactly one vertex and otherwise vertex-disjoint. The butterfly $F_2$ has five vertices and six edges. A rainbow copy uses a different colour on **every edge of the whole copy**. Extra edges are allowed.

For each $k$, let $g(H,k)$ be the least integer $N$ such that for every $n\ge N$ and every ordered vector of $k$ nonnegative integers summing to $\binom n2$, there is an edge colouring of $K_n$ with exactly those colour-class sizes and no rainbow copy of $H$. Use infinity if no such $N$ exists. This is [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606v1#page=2).

## Results

Write $f(k)=\sqrt{k^3/\ln k}$. The bounds below hold for all sufficiently large $k$.

| Graph | Bounds for the least eventual threshold | Lean declaration |
|---|---|---|
| Butterfly | $10^{-12}f(k)<g(F_2,k)\le801 f(k)$ | [Rainbow.Graph.butterfly](Rainbow/Results.lean#L51) |
| Friendship graph with any fixed $t\ge1$ | $k^{4/3}/L_t<g(F_t,k)\le801 f(k)$ for a positive integer $L_t$ | [Rainbow.Graph.friendship](Rainbow/Results.lean#L58) |

Thus **$g(F_2,k)=\Theta(k^{3/2}/\sqrt{\ln k})$**. For $t\ge3$ the lower bound is superlinear and the exact order remains undetermined here. The constants are sufficient choices. The triangle order and the upper order for all these graphs were already known.

[Jun Yan's seminar of 19 May 2023](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) asks about all graphs of degeneracy two. [Wu and Yan, Question 1.5 and Theorem 1.9](https://arxiv.org/pdf/2309.05606v1#page=2), give a linear lower bound and the upper order above in that class. The butterfly is a specific case. The full classification is outside this result.

## What changes when cycles meet

The [cycle project at f1f600d](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) treats at most one cycle per connected component. Its graph definitions, integer distribution construction and cut upper bound are reused. We checked [the exact graph and the failure of that earlier sparsity hypothesis](Rainbow/FanGraph.lean).

At a fixed vertex, the rainbow triangles in a butterfly-free colouring have pairwise intersecting colour triples. The same observation appears in [earlier Lean work on locally balanced colourings](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/lean/Erdos811/TwoK3Bowtie.lean#L2719). To handle arbitrary distributions, we build short lists of colours at each vertex and measure how frequently each colour appears on these lists. This lets us choose a large monochromatic star even when the lists change with the vertex.

If every colour has at most $A\le b^2$ edges and a specified palette consists of colours with at most $b$ edges each, [the butterfly estimate](Rainbow/ButterflyBound.lean#L68) limits the total number of edges in that palette to

$$
10^{12} b^2 + 500000000 A(1+\ln n)
$$

in a butterfly-free colouring. Here $b$ is a positive integer and avoidance always means rainbow avoidance. Prescribing more such edges gives the [forcing vector](Rainbow/FanThreshold.lean#L31). For more blades, [a second estimate](Rainbow/FanBound.lean#L74) uses two extra size conditions and bounds a sum of outgoing counts. See [the argument](PROOF.md) and [the statement-by-statement comparison](CLAIMS.md).

## Checked on 12 December 2026

[Both theorem statements and their axioms](verification/check.txt#L830) were checked in the same build. The [transitive audit](verification/check.txt#L1206) covered 796 distinct project declarations. Its axiom union was `propext`, `Quot.sound`, `Classical.choice`. The [kernel replay](verification/check.txt#L1256) accepted all 45 modules and 624 theorem declarations, including private and generated lemmas. Two repeated equation theorems agreed in both type and proof. The verifier also checked 202 explicitly named public results and recorded [51 input hashes](verification/check.txt#L1257).

## Reproduction

Use Git, Python 3.10+ and [elan](https://github.com/leanprover/elan). The pinned toolchain is Lean 4.19.0, commit 6caaee842e94. [The manifest](lake-manifest.json) fixes mathlib at [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and eight other packages.

~~~sh
git clone https://github.com/QingCaiA/rainbow-windmill-budgets.git
cd rainbow-windmill-budgets
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Prod Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
~~~

For an existing set of clean package checkouts at the pinned revisions, use `python verify.py --packages PATH_TO_PACKAGES` with the directory holding those packages and their build products. Add `--record` to write the transcript after success. The recorded check used that mode. The script compiles the local library in an empty temporary directory, one Lean process at a time. An alternative with a normal Lake checkout is

~~~sh
lake build
lake env lean -j1 -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true --run Replay.lean
~~~

The [transcript](verification/check.txt) records the compilation, the named theorem types, the whole-library axiom audit, the independent kernel replay and the hashes of the inputs. [Prior work](PRIORITY.md) distinguishes earlier theorems, proof techniques and code. This AI-assisted research note has not been peer reviewed. Worldwide priority and first formalization are unconfirmed.
