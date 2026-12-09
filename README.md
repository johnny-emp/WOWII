# Written on the Wall II: Lean 4 proofs

This repo has machine-checked proofs of eight conjectures from Ermelinda DeLaViña's
*Written on the Wall II* (WOWII). It also has a counterexample to a ninth. The WOWII page
(last updated 7/23/2026) lists all nine as open, and none of them is in
google-deepmind/formal-conjectures.

Every theorem uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no `native_decide`. Paper proofs are in [PROOF.md](PROOF.md).

| # | Conjecture (as on the WOWII page) | Lean theorem | Status |
|---|---|---|---|
| 161 | Connected `G`: `L_s(G) ≥ max_v λ(v)` of the complement `Ḡ` | `SimpleGraph.conjecture161` | Proved |
| 162 | Connected `G`: `L_s(G) ≥ (frequency of min λ(v)) · ⌊1/δ(G)⌋` | `SimpleGraph.conjecture162` | Proved (n ≥ 2) |
| 178 | Connected, n ≥ 2: `L_s + b ≥ max λ(v) + max{|N(e)| : e ∈ E}` | `SimpleGraph.conjecture178` | Proved |
| 179 | Connected, n ≥ 2: `L_s + b ≥ Δ + γ + max λ(v)` | `SimpleGraph.conjecture179` | Proved |
| 256 | Connected `G`: `γ_t ≥ 2|N(A)| / max{|N(e)| : e ∈ E}`, where A is the set of min-degree vertices | `SimpleGraph.conjecture256_false` | **Disproved** (15-vertex counterexample) |
| 423 | Connected, n > 3: `i(G) ≤ |E(G[M])| + α(G[N[A]]) · α(G[V−A])` | `SimpleGraph.conjecture423` | Proved (n ≥ 2) |
| 426 | Connected, n > 3: `i(G) ≤ n − γ(G[N(M)])` | `SimpleGraph.conjecture426` | Proved (every graph, any `M`) |
| 446 | Connected, n > 3: `α₂(G) ≤ pN(A) + |V∖S|` | `SimpleGraph.conjecture446` | Proved (n ≥ 2) |
| 449 | Connected, n > 3: `α₂(G) ≤ |V∖H₃| + ⌈(|E(G[H₃])|−1)/2⌉` | `SimpleGraph.conjecture449` | Proved (every graph) |

Notation follows the WOWII glossary:
- `L_s`: the maximum number of leaves in a spanning tree.
- `λ(v)`: the independence number of `G[N(v)]`.
- `b`: the order of a largest induced bipartite subgraph.
- `γ`, `γ_t`, `i`: the domination, total domination and independent domination numbers.
- `α₂`: the 2-independence number.
- `N(e)`: the vertices adjacent to an endpoint of the edge `e`.
- `M`, `A`: the sets of maximum- and minimum-degree vertices.
- `S`: the support vertices. `pN(X)`: the number of vertices with exactly one neighbour in `X`.
- `H₃`: the vertices of degree at least 3.

The definitions of `L_s`, `b` and `γ` are copied from formal-conjectures; the rest follow
the glossary. Where a theorem says "every graph" or a smaller `n`, it drops a hypothesis
from the page, so it proves more than the page asks for.

## Build

```
lake exe cache get
lake build
```

This needs Lean `v4.37.0-rc2` (see `lean-toolchain`); the Mathlib version is pinned in
`lake-manifest.json`. To check axioms, run `#print axioms SimpleGraph.conjecture161`, and
likewise for the other theorems.
