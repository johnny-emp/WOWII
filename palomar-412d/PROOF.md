# Written on the Wall II, Conjecture 412d — proved

> **Conjecture 412d** (Graffiti.pc, June 2010, listed as open "O").
> Let `G` be a connected bipartite graph on `n > 2` vertices and `H` the union of all
> maximum critical independent sets of `G`. Then `|H| ≥ γ_t(G)`.

Definitions (WOWII glossary): an independent set `S` is *critical* if
`|S| − |N(S)| ≥ |U| − |N(U)|` for every independent `U` (def. 105, `N` = open neighbourhood);
a *maximum* critical independent set is one of largest cardinality; `γ_t` is the total
domination number (def. 94).

Status before this work (checked 2026-12-12): open on the live WOWII list
(`conjectures.json`: status open, substatus null); not in google-deepmind/formal-conjectures;
not on the Palomar registry; not in lefttosolve2/open-math-agents; no GitHub hits. The
ai-village Graffiti verification ledger checked all connected bipartite graphs up to order 10
and called it "the cleanest statement in the block … I suspect true", without a proof.

## Lean

`WOWII412d.conjecture412d` in `WOWII412d/Main.lean`, statement definitions in
`WOWII412d/Defs.lean`. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`),
no `sorry`, no `native_decide`. Build: `lake build`; axioms: `lake env lean Axioms.lean`.

```lean
theorem conjecture412d (hconn : G.Connected) (hbip : G.Colorable 2)
    (hn : 2 < Fintype.card V) :
    totalDominationNumber G ≤ (criticalUnion G).ncard
```

## Proof

Write `d(S) = |S| − |N(S)|`. Let `X` be a critical independent set of **minimum** size,
`Y = N(X)`, and `R = V ∖ (X ∪ Y)`. `G` has no isolated vertices (connected, `n ≥ 2`).

1. **Surplus (minimality).** For nonempty `S ⊆ Y`, let `Z = N(S) ∩ X` (nonempty). `X ∖ Z` is
   independent and smaller than `X`, so it is not critical: `d(X ∖ Z) < d(X)`. Since
   `N(X ∖ Z) ⊆ Y ∖ S`, this gives `|S| < |Z|`, i.e. `|N_X(S)| ≥ |S| + 1`.
2. **Hall inside `R` (criticality).** There are no `X`–`R` edges. For independent `S ⊆ R`,
   `X ∪ S` is independent with `N(X ∪ S) ⊆ Y ∪ (N(S) ∩ R)`, so `d(X ∪ S) ≤ d(X)` gives
   `|S| ≤ |N(S) ∩ R|`. With `R = P ⊔ Q` split by the 2-colouring, Hall's theorem matches `P`
   into `Q` and `Q` into `P` along edges. In particular every vertex of `R` has a neighbour
   in `R`.
3. **`X ∪ R ⊆ H`.** Matching `Y` into `X` (surplus ⇒ Hall) and using the two matchings in
   `R`, every independent set `U` has `|U| ≤ |X| + |P|` and `|U| ≤ |X| + |Q|`. The sets
   `X ∪ P` and `X ∪ Q` are independent, have `N ⊆ Y ∪ Q` (resp. `Y ∪ P`) with
   `|Q| ≤ |P|` (resp. `|P| ≤ |Q|`), so `d ≥ d(X)`: they are critical, and by the bound they
   are maximum critical.
4. **Covering lemma.** With surplus one from `Y` into `X`, there are `A ⊆ Y` dominating `X`
   and `C ⊆ X` dominating `Y` with `|A| + |C| ≤ |X|`. Proof: take a matching `g : Y → X`;
   every `y` is reached by an alternating search from the unmatched vertices of `X`
   (otherwise the unreached set `S` has `N_X(S) ⊆ g(S)`, contradicting surplus). This gives
   each `y` a parent `p(y) ∈ N(y)` of smaller search rank than `g(y)`, i.e. a forest on `X`
   with edges `{g(y), p(y)}`. Peeling the deepest leaf `g(y*)` with parent `z`
   (put `y*` in `A`, `z` in `C`, delete every edge at `z`) shows by induction that some
   edge set `A₁` and a vertex cover `C` of the forest satisfy `|A₁| + |C| ≤ |V(A₁)|`;
   each vertex of `X` not covered by `A₁` gets one extra neighbour in `A`.
5. **Total dominating set.** `T = A ∪ C ∪ R` totally dominates `G` (X by `A`, Y by `C`,
   `R` by itself), and `|T| ≤ |X| + |R| ≤ |H|`.

Files: `Peel.lean` (leaf peeling), `Forest.lean` (Hall, alternating forest, covering lemma),
`Defs.lean` (statement), `Main.lean` (proof).
