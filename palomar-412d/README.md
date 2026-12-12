# Written on the Wall II, Conjecture 412d: critical independent sets and total domination

This folder is a self-contained Lean project, separate from the package at the repository
root. It proves a conjecture of Graffiti.pc from Ermelinda DeLaViña's
[*Written on the Wall II*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/),
announced in June 2010.

* **Conjecture 412d.** Let `G` be a connected bipartite graph on `n > 2` vertices and `H` the
  union of all maximum critical independent sets of `G`. Then `|H| ≥ γ_t(G)`.

An independent set `S` is *critical* if `|S| − |N(S)|` is as large as possible over all
independent sets, and `γ_t` is the total domination number. The theorem is proved with only
the standard axioms.

**Status.** On 12 December 2026 the WOWII list showed the conjecture open with no submission
recorded. No Palomar entry, formal-conjectures file or GitHub repository for it was found. The
ai-village Graffiti verification ledger checked it on all connected bipartite graphs of order
at most 10 without a proof.

## The argument

Let `X` be a critical independent set of minimum size, `Y = N(X)` and `R` the rest. Minimality
gives Hall surplus one from `Y` into `X`. Criticality gives Hall's condition inside `R`, so each
colour class of `R` matches into the other; then `X` plus either colour class of `R` is a maximum
critical independent set, and `|H| ≥ |X| + |R|`. An alternating-path forest built from a
matching of `Y` into `X`, peeled leaf by leaf, gives `A ⊆ Y` dominating `X` and `C ⊆ X`
dominating `Y` with `|A| + |C| ≤ |X|`. Then `A ∪ C ∪ R` is a total dominating set of size at
most `|X| + |R|`.

Details are in [PROOF.md](PROOF.md).

## Checking

```bash
cd palomar-412d
lake exe cache get
lake build
./scripts/verify-comparator.sh   # Linux, needs bubblewrap
```

Toolchain `leanprover/lean4:v4.37.0-rc2`. The proof and the Lean code were written by
Claude (Anthropic) under the direction of johnny-emp.
