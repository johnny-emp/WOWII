# Written on the Wall II: Lean 4 proofs

This repo has machine-checked proofs of nine conjectures from Ermelinda DeLaViña's
*Written on the Wall II* (WOWII). It also has counterexamples to two more.

Sources:
- Current list: <https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/>
  (last updated December 2, 2026). The data behind it is in `files/conjectures.json` and
  `files/comments.json`.
- Older list, used when this work started:
  <https://web.archive.org/web/20260726061534/http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html>
  (page dated 7/23/2026). The original `cms.uhd.edu` host no longer responds.

None of these conjectures is in google-deepmind/formal-conjectures. The current list
credits other people for several of them, shown in the last column below. Those credits
are for paper or Lean proofs found independently of this repository. Other people's Lean
formalizations of three of these are already in the Palomar registry:
- #162: PALOMAR-2026-11-30-000023
- #426: PALOMAR-2026-12-03-000004
- #256: PALOMAR-2026-11-27-000011, the minimal counterexamples

Every theorem uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no `native_decide`. Paper proofs are in [PROOF.md](PROOF.md).

| # | Conjecture (as on the WOWII page) | Lean theorem | Status here | Status on the current WOWII list |
|---|---|---|---|---|
| 161 | Connected `G`: `L_s(G) ≥ max_v λ(v)` of the complement `Ḡ` | `SimpleGraph.conjecture161` | Proved | open, pending review (another proof submitted Nov 2026) |
| 162 | Connected `G`: `L_s(G) ≥ (frequency of min λ(v)) · ⌊1/δ(G)⌋` | `SimpleGraph.conjecture162` | Proved (n ≥ 2) | open, pending review (another proof submitted Nov 2026) |
| 178 | Connected, n ≥ 2: `L_s + b ≥ max λ(v) + max{|N(e)| : e ∈ E}` | `SimpleGraph.conjecture178` | Proved | proven (credited to others) |
| 179 | Connected, n ≥ 2: `L_s + b ≥ Δ + γ + max λ(v)` | `SimpleGraph.conjecture179` | Proved | proven (credited to others) |
| 256 | Connected `G`: `γ_t ≥ 2|N(A)| / max{|N(e)| : e ∈ E}`, where A is the set of min-degree vertices | `SimpleGraph.conjecture256_false` | **Disproved** (15-vertex counterexample) | counterexample (credited to others; 14-vertex minimum) |
| 423 | Connected, n > 3: `i(G) ≤ |E(G[M])| + α(G[N[A]]) · α(G[V−A])` | `SimpleGraph.conjecture423` | Proved (n ≥ 2) | proven (credited to others) |
| 426 | Connected, n > 3: `i(G) ≤ n − γ(G[N(M)])` | `SimpleGraph.conjecture426` | Proved (every graph, any `M`) | open, pending review (another proof submitted Nov 2026) |
| 444 | Connected, n > 3: `α₂(G) ≤ n − ⌊dd(K₄(v))/2⌋`, where dd(K₄(v)) is the number of distinct values of the number of K₄s at a vertex | `SimpleGraph.conjecture444_false` | **Disproved** (11-vertex counterexample) | open |
| 446 | Connected, n > 3: `α₂(G) ≤ pN(A) + |V∖S|` | `SimpleGraph.conjecture446` | Proved (n ≥ 2) | open |
| 448a | Connected, n > 3: `α₂(G) ≤ |H| + |E(G[V∖H])| + p(G)`, where H is the set of vertices of degree > n/2 and p is the path covering number | `SimpleGraph.conjecture448a` | Proved (every graph) | open |
| 449 | Connected, n > 3: `α₂(G) ≤ |V∖H₃| + ⌈(|E(G[H₃])|−1)/2⌉` | `SimpleGraph.conjecture449` | Proved (every graph) | open |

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


## Palomar packaging (#444, #446, #448a and #449)

The repository follows the layout of the [Palomar registry](https://palomar-registry.org/)
for the two results that are still open on the current WOWII list:
- [Challenge.lean](Challenge.lean) states Conjectures 446, 448a and 449 as listed, and the negation of 444 (connected,
  n > 3), and in the stronger forms proved here. It imports only Mathlib and defines every
  invariant it uses.
- [Solution.lean](Solution.lean) repeats those definitions word for word and proves the
  seven theorems from the development in `WOWII161/`.
- [comparator.json](comparator.json) names the compared theorems. Only `propext`,
  `Quot.sound` and `Classical.choice` are permitted.
- [formalization.yaml](formalization.yaml) records sources, authorship, AI use and scope.
- CI runs `lake build` and `lake comparator` on Linux (the comparator sandbox needs
  `bwrap`, so `scripts/verify-comparator.sh` does not run on macOS).

Nothing has been submitted to Palomar. Submissions go through
<https://submit.palomar-registry.org/> and need a public repository.

## Build

```
lake exe cache get
lake build
```

This needs Lean `v4.37.0-rc2` (see `lean-toolchain`); the Mathlib version is pinned in
`lake-manifest.json`. To check axioms, run `#print axioms SimpleGraph.conjecture161`, and
likewise for the other theorems.
