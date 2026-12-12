# Statement audit

All declarations below are in namespace `Rainbow`. The [verifier](verify.py) checks the list of named public results against [Audit.lean](Audit.lean). The audit prints their types and axiom dependencies and separately collects transitive dependencies of **all** local declarations. [Replay.lean](Replay.lean) replays the compiled declarations against the external imports. The [log](verification/check.txt) includes the exact versions, SHA-256 hashes of the verification inputs and the resulting axiom union.

## What is being counted

| Item | Formal reference and interpretation |
|---|---|
| Graph | [Graph.Wind](Rainbow/FanGraph.lean#L18) uses `none` for the centre and `some (i,false)`, `some (i,true)` for the outer vertices of blade $i$. [wind_sym and wind_loop](Rainbow/FanGraph.lean#L25) check symmetry and looplessness. |
| Rainbow image | [Graph.Copy](Rainbow/Graph.lean#L17) uses an injective map on the vertex set. If two image edges have the same colour, the original edges agree up to order. Host chords are unrestricted. [Graph.wind_iff](Rainbow/FanGraph.lean#L181) proves equivalence to [Fan](Rainbow/Windmill.lean#L47) for every symmetric colouring of a finite host. |
| Threshold | [Graph.Universal](Rainbow/Graph.lean#L22) quantifies over every $n\ge N$ and every ordered vector $w : \mathrm{Fin}\,k\to\mathbb N$ with the correct sum. Zero entries are allowed. [Graph.wind_universal](Rainbow/Results.lean#L40) transports the predicate. `IsLeast` includes existence and minimality. The asymptotic statements only need sufficiently large $k$. |
| Edge counts | [mass and Caps](Rainbow/Basic.lean#L16) count ordered pairs of distinct vertices. [Matches](Rainbow/Simultaneous.lean#L11) requires symmetry and exactly $2w_i$ ordered pairs per colour. A colour cap of $b$ means $b$ undirected edges. |
| Rates | [scale](Rainbow/Budget.lean#L17) is $\sqrt{k^3/\ln k}$. [cubeScale](Rainbow/FanBudget.lean#L15) uses the real exponent $4/3$. Both use casts of natural $k$ into the reals. |
| Scope of previous result | [Graph.butterfly_degeneracy and Graph.butterfly_not_sparse](Rainbow/FanGraph.lean#L185) check exact degeneracy two and failure of the cycle project's induced edge-count hypothesis at $t=2$. |

## Claimed results and supporting declarations

| Claim | Where checked |
|---|---|
| Exact order for the butterfly, with strict lower coefficient $10^{-12}$ and upper coefficient 801 | [Graph.butterfly](Rainbow/Results.lean#L51), [butterfly_threshold](Rainbow/FanThreshold.lean#L46) |
| One feasible forcing vector at order $\lfloor\mathrm{scale}(k)/10^{12}\rfloor$ | [butterfly_witness](Rainbow/FanThreshold.lean#L31), [butterfly_budget](Rainbow/FanThreshold.lean#L25) |
| If a colouring avoids a rainbow butterfly then its undirected small-edge count is at most $10^{12}b^2+500000000 A(1+\ln n)$, for the basic caps alone | [butterfly_bound](Rainbow/ButterflyBound.lean#L68), [active_sum](Rainbow/ButterflyBound.lean#L39), [butterfly_step](Rainbow/ButterflyStep.lean#L107), [listed_star](Rainbow/Selection.lean#L12) |
| Five marks per blade and exact intersection criterion at a fixed centre, with the strengthened list for two blades | [Blade.five](Rainbow/Windmill.lean#L36), [butterfly_iff](Rainbow/Windmill.lean#L57), [guards](Rainbow/Guard.lean#L93). The `common` field asserts that every listed member of $E_v$ is common. No converse is required from an arbitrary `Guard`. |
| A fixed $t\ge1$ has a positive integer $L$ independent of $k$, with $k^{4/3}/L<g(F_t,k)\le801\,\mathrm{scale}(k)$ eventually | [Graph.friendship](Rainbow/Results.lean#L58). The stronger two-blade result takes precedence. For $t=1$ this lower bound is weaker than the known triangle order. |
| Feasible windmill obstruction, with $t$ fixed before the budget | [fan_witness](Rainbow/Results.lean#L17), [fan_budget](Rainbow/FanBudget.lean#L138). The theorem quantifies existentially over $L$. The constants in Section 5 of [the proof](PROOF.md) describe the witness used in the proof. |
| Oriented small mass is at most $C_t b^2$ for windmill avoidance under the basic caps **and** $An\le b^3$, $n^2\le b^3$ | [fanConst and fan_bound](Rainbow/FanBound.lean#L69), [Petals.potential](Rainbow/FanBound.lean#L34), [Petals.step](Rainbow/FanStep.lean#L114), [Petals.listed_star](Rainbow/FanStar.lean#L12), [double_bound](Rainbow/Double.lean#L40), [targets_cover](Rainbow/Double.lean#L83) |
| General local lists and small-row estimates | [fan_transversals](Rainbow/Windmill.lean#L150), [fan_lists](Rainbow/SmallRow.lean#L26), [listed_row and small_row](Rainbow/SmallRow.lean#L124) |
| Simultaneous avoidance by the previous cut construction, applied to each positive number of blades | [fan_upper](Rainbow/FanThreshold.lean#L17), [fan_ring](Rainbow/Windmill.lean#L175), [upper](Rainbow/Upper.lean#L65), [realize](Rainbow/Realize.lean#L179) |

The proof uses the local list at a vertex even when considering a smaller set of vertices. That list is valid in the full host. Only the set over which its frequency is measured changes. In the windmill estimate the targets of an outgoing row can include previously deleted vertices.

## Provenance

The 27 source modules under `Rainbow/` in [the pinned cycle project](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749/Rainbow) are included unchanged. Their results are dependencies or earlier results, with no new priority claim. This also keeps the original graph, cap, budget and upper-bound conventions inspectable in one checkout.

The additional 17 modules are `Blocks`, `Windmill`, `Guard`, `SmallRow`, `Frequency`, `Selection`, `ButterflyStep`, `ButterflyBound`, `FanThreshold`, `FanGraph`, `Double`, `Incidence`, `FanStar`, `FanStep`, `FanBound`, `FanBudget` and `Results`. The exact division argument in `FanBudget` and logarithm calculation in `ButterflyBound` reuse the corresponding earlier private proofs. The verifier and kernel replay are inherited. The library entry point and audit include the new material.

No optimal constant, exact finite formula, exact order for $t\ge3$, result for arbitrary degeneracy-two graphs, or claim of global priority is made. Literature comparisons and version history are bibliographic observations outside the mathematical theorem list.
