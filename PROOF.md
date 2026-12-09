# Written on the Wall II: Conjectures 161, 162, 178, 179, 423, 426, 444, 446, 448a and 449

Both are listed as open ("O", added Aug 8 2005) on DeLaVina's *Written on the Wall II* page
(archived copy dated 2026-07-26, page "last update 7/23/26"). None of them is in
google-deepmind/formal-conjectures. All eight proofs are short. These conjectures look open
because nobody wrote them up, not because they are hard.

Notation: `L_s(G)` is the maximum number of leaves of a spanning tree. `λ(v)` is the
independence number of the subgraph induced by `N(v)`. `δ` is the minimum degree.
`L_s` is defined word for word as in formal-conjectures (`SimpleGraph.Ls`).

## Lemma (leaves ≥ degree)
In a finite tree with at least two vertices, every vertex `u` satisfies `#leaves ≥ deg u`.
Proof: `Σ deg = 2(n-1)`. Every vertex other than `u` contributes at least `2 - [leaf]`.

## #161: `L_s(G) ≥ max_v λ_{Ḡ}(v)` for connected G
`λ_{Ḡ}(v)` is the size `k` of the largest clique `K` of `G` that avoids `N[v]`. If `k ≥ 1`,
then `v ∉ K`, so connectivity gives an edge `u w` with `u ∈ K` and `w ∉ K`. So `deg u ≥ k`.
Extend the star at `u` to a spanning tree `T`. Then `deg_T u = deg_G u ≥ k`, and the
lemma gives `L_s ≥ k`.

## #162: `L_s(G) ≥ #{v : λ(v) = min λ} · ⌊1/δ⌋` for connected G
If `δ ≥ 2` the right side is 0. If `δ = 1`, then `λ ≥ 1` everywhere and `λ = 1` at a leaf,
so the right side is `|S|`, where `S` is the set of simplicial vertices.
- For `n = 2`, `G = K₂`, and both sides equal 2.
- For `n ≥ 3`, every `s ∈ S` has a neighbour `f(s) ∉ S`. Otherwise `N[s]` would be all
  of `V` and `G` would be complete, which contradicts `δ = 1`.
- Let `G'` keep the edges between non-simplicial vertices, plus the edges `s f(s)`.
- Map `r(z) = f(z)` for `z ∈ S`, and `r(z) = z` otherwise. Every edge `ab` of `G` gives
  `r(a) = r(b)` or `r(a) r(b) ∈ E(G')`, because neighbours of a simplicial vertex are
  adjacent. So `G'` is connected.
- In any spanning tree of `G'`, every `s ∈ S` has degree 1. So `|S| ≤ L_s(G)`.

## #179: `L_s(G) + b(G) ≥ Δ(G) + γ(G) + max_v λ(v)` for connected G, n ≥ 2
- `L_s ≥ Δ`: take a spanning tree that contains the star at a vertex of maximum degree.
- Fix `v` with `λ(v)` maximum. Let `I ⊆ N(v)` be independent with `|I| = λ(v)`, and let `J`
  be a largest independent subset of `R = V ∖ N[v]`.
- `I ∪ {v} ∪ J` is bipartite with parts `I` and `{v} ∪ J`, so `b ≥ λ(v) + 1 + |J|`.
- `{v} ∪ J` dominates `G`, because `J` is maximal independent in `R`. So `γ ≤ 1 + |J|`.

## #178: `L_s(G) + b(G) ≥ max_v λ(v) + max_e |N(e)|` for connected G, n ≥ 2
Here `N(uw)` is every vertex adjacent to `u` or `w`, so it includes `u` and `w`. If the page
means the open neighbourhood, that set is smaller and the result still holds.
- Lemma: in a tree, `deg u + deg w ≤ #leaves + 2`, by the degree-sum argument.
- Extend the double star of `uw` to a spanning tree. Then `deg_T u + deg_T w ≥ |N(uw)|`,
  so `L_s ≥ |N(e)| - 2`.
- Take `v` with `λ(v)` maximum and `I ⊆ N(v)` independent. If some `z ∉ N[v]` exists,
  `I ∪ {v, z}` is bipartite, so `b ≥ λ + 2`.
- Otherwise `v` is adjacent to everything. Then `b ≥ λ + 1` and
  `L_s ≥ Δ = n - 1 ≥ |N(e)| - 1`.

## #426: `i(G) ≤ n - γ(G[N(M)])`, where M is the set of maximum-degree vertices
This holds for every graph and every vertex set `M`.
- Let `J` be a maximal independent subset of `M`, and extend it to a maximal independent
  set `I`. Then `i ≤ |I|`.
- `N(M) ∖ I` dominates `G[N(M)]`. Take `u ∈ N(M) ∩ I` and its neighbour `m ∈ M`. Then
  `m ∉ I ⊇ J`, so `m` is adjacent to some vertex of `J ⊆ M`. That puts `m` in
  `N(M) ∖ I`, and `m` dominates `u`.
- So `γ(G[N(M)]) ≤ n - |I| ≤ n - i`.

## #423: `i(G) ≤ |E(G[M])| + α(G[N[A]]) · α(G[V−A])` for connected G
Here `M` is the set of maximum-degree vertices and `A` the set of minimum-degree vertices.
Write `a = α(G[N[A]])` and `b = α(G[V−A])`.
- If `G` is regular, then `M = V` and `i ≤ n−1 ≤ |E|`.
- If `a, b ≥ 2`, any maximal independent set has `|I| ≤ a + b ≤ ab`.
- Otherwise take `w ∈ N(A)∖A` and a maximal independent set `I ∋ w`.
  - If `a = 1`, `N[A]` is a clique, so `I ⊆ V−A` and `|I| ≤ b`.
  - If `b = 1`, `V−A` is a clique, so `I ⊆ N[A]` and `|I| ≤ a`.

## #446: `α₂(G) ≤ pN(A) + |V ∖ S|` for connected G
Here `α₂` is the 2-independence number, `A` the set of minimum-degree vertices, `S` the
supports, and `pN(X)` the number of vertices with exactly one neighbour in `X`.
- If `S = ∅`, then `α₂ ≤ n`.
- Otherwise `δ = 1` and `A` is the set of leaves. Supports with exactly one leaf are
  counted by `pN(A)`.
- For a support `s` with at least two leaves and a 2-independent `D`, some vertex of
  `{s} ∪ leaves(s)` lies outside `D`. These sets are disjoint, so
  `|D| ≤ n − |S₂| ≤ n − |S| + pN(A)`.

## #448a: `α₂(G) ≤ |H| + |E(G[V∖H])| + p(G)`, where `H` is the set of vertices of degree > n/2

This holds for every finite graph. Write `p = p(G)`.

*Counting lemma.* For every vertex set `X` with complement `Y`, `|X| ≤ |E(G[X])| + p + |Y|`.
Take a path cover with `p` paths. Its paths have `n - p` edges in total, all distinct.
- The path edges with both ends in `X` are distinct edges of `G[X]`.
- Every other path edge has an end in `Y`. A vertex lies on at most two edges of its own
  path, so there are at most `2|Y|` such edges.
- So `n - p ≤ |E(G[X])| + 2|Y|`, and `n = |X| + |Y|` gives the lemma.

*Proof.* Let `D` be 2-independent, `L = V ∖ H` and `e = |E(G[L])|`.
- If `D ∩ H = ∅`, then `|D| ≤ |L| ≤ e + p + |H|` by the lemma with `X = L`.
- Otherwise take `x ∈ D ∩ H`. Since `x` has at most one neighbour in `D`, at least
  `deg x - 1` of its neighbours lie outside `D`, so `|D| ≤ n + 1 - deg x`. As `2 deg x > n`,
  this gives `2|D| ≤ n + 1`.
- The lemma with `X = L` gives `n = |H| + |L| ≤ 2|H| + e + p`.
- Since `p ≥ 1`, `2|D| ≤ 2|H| + e + p + 1 ≤ 2(|H| + e + p)`.

## #449: `α₂(G) ≤ |V∖H₃| + ⌈(e(H₃)−1)/2⌉`, where `H₃` is the set of vertices of degree ≥ 3
This holds for every graph.
- Let `D` be 2-independent, `X = D∩H₃`, `Y = H₃∖D` and `W = (V∖H₃)∖D`.
- Each `x ∈ X` has at least 2 neighbours in `Y ∪ W`. The `X`–`Y` edges lie in `G[H₃]`,
  and there are at most `2|W|` `X`–`W` edges.
- So `|X| ≤ |W| + ⌊e/2⌋`, and `|D| ≤ |V∖H₃| + ⌊e/2⌋ = |V∖H₃| + ⌈(e−1)/2⌉`.

## #444 is false: `α₂(G) ≤ n − ⌊dd(K₄(v))/2⌋` fails

Take vertices `0, …, 10`.
- `0, 1, 2, 3` form a `K₄`.
- The pair `4–5` is joined as follows: 4 to 1, 2, 3, and 5 to 2, 3.
- The pair `6–7`: 6 to 0, 1, 2, 3, and 7 to 1, 3.
- The pair `8–9`: 8 to 0, 1, 2, 3, and 9 to 0, 2, 3.
- Vertex 10 is joined to 0 and 3.

The graph is connected. The numbers of `K₄`s at vertices `0, …, 10` are
`10, 9, 12, 13, 2, 1, 5, 1, 7, 4, 0`, so `dd(K₄(v)) = 10` and the bound is `11 − 5 = 6`. The
set `{4, …, 10}` induces the three edges `4–5`, `6–7`, `8–9` and the isolated vertex 10, so it
is 2-independent and `α₂(G) ≥ 7`. (In fact `α₂(G) = 7`.) The Lean proof checks the `K₄`
counts by `decide +kernel`.

## #256 is false: `γ_t(G) ≥ 2|N(A)| / max_e |N(e)|` fails
Counterexample on 15 vertices. Start from a path `h₁ – c – h₂`. Give each `hᵢ` six more
neighbours, joined in three pairs.
- `δ = 2`, so `N(A)` is everything except `c`, and `|N(A)| = 14`.
- `max |N(e)| = |N(h₁c)| = 9`.
- `{h₁, c, h₂}` totally dominates, so `γ_t ≤ 3 < 28/9`.

## Lean
`lake build` (Lean v4.37.0-rc2, Mathlib pin as in A076141).
- `SimpleGraph.conjecture161` is in `WOWII161/Conj161.lean`.
- `SimpleGraph.conjecture162` is in `WOWII161/Conj162.lean`.
- `SimpleGraph.conjecture178` is in `WOWII161/Conj178.lean`.
- `SimpleGraph.conjecture423` is in `WOWII161/Conj423.lean`.
- `SimpleGraph.conjecture446` is in `WOWII161/Conj446.lean`.
- `SimpleGraph.conjecture449` is in `WOWII161/Conj449.lean`.
- `SimpleGraph.conjecture256_false` is in `WOWII161/Conj256.lean`. The facts about the
  explicit graph are checked by `decide`, not by `native_decide`.
- `SimpleGraph.conjecture426` is in `WOWII161/Conj426.lean`.
- `SimpleGraph.conjecture179` is in `WOWII161/Conj179.lean`. Its `b` and `dominationNumber`
  are copied from formal-conjectures.
- `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. There is no
  `sorry` and no `native_decide`.

Both statements were also checked by brute force on all connected graphs with at most
7 vertices.

## Scope notes
- #161 is proved for every connected graph, including the one-vertex graph.
- #162 assumes `n ≥ 2`. On one vertex `δ = 0`, so `1/δ` is undefined.
- #423 and #446 are proved for `n ≥ 2`; the page assumes `n > 3`.
- #426 and #449 are proved for every finite graph. #426 also holds for every vertex set `M`.
