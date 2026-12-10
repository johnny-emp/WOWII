# Written on the Wall II, Conjectures 444, 446, 448a and 449: upper bounds on the 2-independence number

Let $G$ be a finite simple graph on $n$ vertices. A set $D$ of vertices is *2-independent*
if every vertex of $D$ has at most one neighbour in $D$, and the 2-independence number
$\alpha_2(G)$ is the largest size of such a set. Four conjectures of Graffiti.pc in
Ermelinda DeLaViña's *Written on the Wall II* bound $\alpha_2$ from above for connected
graphs on $n > 3$ vertices. All four were listed as open since January 2012, with no
submission recorded, when this work was done
([current list](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/),
updated December 2, 2026).

This repository proves Conjectures 446, 448a and 449, each in a stronger form, and
disproves Conjecture 444 with an 11-vertex counterexample.

## Conjecture 446

Let $A$ be the set of minimum-degree vertices, $S$ the set of support vertices (vertices
adjacent to a leaf), and $pN(A)$ the number of vertices with exactly one neighbour in $A$.
Then
$$\alpha_2(G) \le pN(A) + |V \setminus S|.$$

This holds for every connected graph on at least two vertices.

*Proof.* If there are no leaves, then $S = \emptyset$ and $\alpha_2 \le n$. Otherwise
$\delta = 1$ and $A$ is the set of leaves, so a support vertex with exactly one leaf
neighbour is counted by $pN(A)$. Let $D$ be 2-independent and let $S_2$ be the supports with
at least two leaf neighbours. For $s \in S_2$, some vertex of $\{s\} \cup \mathrm{leaves}(s)$
lies outside $D$: if $s$ and all its leaves were in $D$, then $s$ would have two neighbours
in $D$. These sets are disjoint for different supports, so $|S_2| \le n - |D|$. Hence
$|D| \le n - |S_2| \le n - |S| + pN(A)$.

## Conjecture 448a

Let $H$ be the set of vertices of degree greater than $n/2$, and $p(G)$ the path covering
number. Then
$$\alpha_2(G) \le |H| + |E(G[V \setminus H])| + p(G).$$

This holds for every finite simple graph.

*Counting lemma.* For every vertex set $X$ with complement $Y$,
$|X| \le |E(G[X])| + p(G) + |Y|$. The paths of a minimum path cover have $n - p(G)$ edges.
Those with both ends in $X$ are distinct edges of $G[X]$. Every other one has an end in
$Y$, and a vertex lies on at most two edges of its path. So
$n - p(G) \le |E(G[X])| + 2|Y|$.

*Proof.* Let $D$ be 2-independent and $L = V \setminus H$. If $D \cap H = \emptyset$, the lemma
with $X = L$ gives $|D| \le |L| \le |E(G[L])| + p(G) + |H|$. Otherwise take $x \in D \cap H$.
At most one neighbour of $x$ is in $D$, so $|D| \le n + 1 - \deg x$, and $2\deg x > n$ gives
$2|D| \le n + 1$. The lemma gives $n \le 2|H| + |E(G[L])| + p(G)$, and $p(G) \ge 1$, so
$2|D| \le 2\,(|H| + |E(G[L])| + p(G))$.

## Conjecture 449

Let $H_3$ be the set of vertices of degree at least 3. Then
$$\alpha_2(G) \le |V \setminus H_3| + \left\lceil \frac{|E(G[H_3])| - 1}{2} \right\rceil.$$

This holds for every finite simple graph.

*Proof.* Let $D$ be 2-independent, $X = D \cap H_3$, $Y = H_3 \setminus D$ and
$W = (V \setminus H_3) \setminus D$. Each $x \in X$ has degree at least 3 and at most one
neighbour in $D$, so it has at least two neighbours in $Y \cup W$. The $X$–$Y$ edges lie in
$G[H_3]$, and there are at most $2|W|$ edges between $X$ and $W$ because vertices of $W$ have
degree at most 2. So $2|X| \le |E(G[H_3])| + 2|W|$, that is
$|X| \le |W| + \lfloor |E(G[H_3])|/2 \rfloor$. Then
$|D| = |D \setminus H_3| + |X| \le |V \setminus H_3| + \lfloor e/2 \rfloor$, and
$\lfloor e/2 \rfloor = \lceil (e-1)/2 \rceil$.

## Conjecture 444 is false

Let $K_4(v)$ be the number of $K_4$ subgraphs containing $v$, and $dd(K_4(v))$ the number
of distinct values it takes. Conjecture 444 claims
$\alpha_2(G) \le n - \lfloor dd(K_4(v))/2 \rfloor$.

*Counterexample.* Vertices $0, 1, 2, 3$ form a $K_4$. Attach the edge $4$–$5$, with $4$ joined
to $1, 2, 3$ and $5$ to $2, 3$. Attach the edge $6$–$7$, with $6$ joined to $0, 1, 2, 3$ and
$7$ to $1, 3$. Attach the edge $8$–$9$, with $8$ joined to $0, 1, 2, 3$ and $9$ to $0, 2, 3$.
Join vertex $10$ to $0$ and $3$. The values of $K_4(v)$ for $v = 0, \dots, 10$ are
$10, 9, 12, 13, 2, 1, 5, 1, 7, 4, 0$. These are 10 distinct values, so the bound is
$11 - 5 = 6$. But $\{4, \dots, 10\}$ induces three disjoint edges and an isolated vertex, so
$\alpha_2(G) \ge 7$. We do not claim that 11 vertices is the smallest possible order.

## Prior work and verification

The conjectures and the glossary are from the WOWII list. The path cover definitions are
copied from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(Apache-2.0). On December 9, 2026 the WOWII list marked all four conjectures open with no
submission recorded, and a search of the Palomar registry for each conjecture number found
no entry. No broader literature search was made, so whether these results appeared earlier
elsewhere is unknown. Claude (Anthropic) found
the arguments and the counterexample and wrote the Lean formalization.

## Lean verification

[`Challenge.lean`](Challenge.lean) defines every invariant used and states seven theorems:
each of the three conjectures as listed (connected, $n > 3$), each in its stronger form,
and the negation of Conjecture 444. It imports only Mathlib.
[`Solution.lean`](Solution.lean) proves them from the development in `WOWII161/`.
[`comparator.json`](comparator.json) selects the seven theorems, with only `propext`,
`Quot.sound` and `Classical.choice` permitted. [`formalization.yaml`](formalization.yaml)
records sources, authorship and scope.

```sh
lake exe cache get
lake build
```

The project uses Lean `v4.37.0-rc2` and the exact Mathlib revision in
[`lake-manifest.json`](lake-manifest.json). `scripts/verify-comparator.sh` runs
`lake comparator` on Linux, because its sandbox needs `bwrap`.

## Other results in this repository

The same development also proves or refutes other WOWII conjectures. These are not part of
the Palomar submission. Paper proofs are in [PROOF.md](PROOF.md). The current WOWII list
credits other people with several of them, independently of this repository, and three
are already in the Palomar registry: #162 (PALOMAR-2026-11-30-000023), #426
(PALOMAR-2026-12-03-000004) and #256 (PALOMAR-2026-11-27-000011).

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

Every theorem uses only the standard axioms. There is no `sorry` and no `native_decide`.
An archived copy of the older WOWII page used at the start of this work is at
<https://web.archive.org/web/20260726061534/http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html>.
