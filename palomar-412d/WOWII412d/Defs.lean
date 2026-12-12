module

public import Mathlib

@[expose] public section


/-!
# Written on the Wall II, Conjecture 412d: definitions and statement

> Let `G` be a connected bipartite graph on `n > 2` vertices and `H` the union of all
> maximum critical independent sets of `G`. Then `|H| ≥ γ_t(G)`.

WOWII definitions:
* (105) A *critical independent set* `S` is an independent set with
  `|S| - |N(S)| ≥ |U| - |N(U)|` for every independent set `U`, where `N(S)` is the set of
  vertices adjacent to at least one vertex of `S` (def. 46). A *maximum* critical
  independent set is a critical independent set of largest cardinality.
* (94) `γ_t(G)`, the total domination number, is the least size of a set `D` such that
  every vertex of `G` is adjacent to a vertex of `D`.
-/

open Finset

namespace WOWII412d

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `N(S)`: the vertices adjacent to at least one vertex of `S`. -/
def openNbhd (S : Finset V) : Finset V := univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

/-- The critical difference `|S| - |N(S)|`. -/
def critDiff (S : Finset V) : ℤ := (S.card : ℤ) - (openNbhd G S).card

/-- A critical independent set. -/
def IsCriticalIndepSet (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧
    ∀ U : Finset V, G.IsIndepSet (U : Set V) → critDiff G U ≤ critDiff G S

/-- A critical independent set of largest cardinality. -/
def IsMaxCriticalIndepSet (S : Finset V) : Prop :=
  IsCriticalIndepSet G S ∧ ∀ U : Finset V, IsCriticalIndepSet G U → U.card ≤ S.card

/-- `H`: the union of all maximum critical independent sets. -/
def criticalUnion : Set V := {v | ∃ S : Finset V, IsMaxCriticalIndepSet G S ∧ v ∈ S}

/-- A total dominating set: every vertex is adjacent to a vertex of `D`. -/
def IsTotalDominating (D : Set V) : Prop := ∀ v, ∃ w ∈ D, G.Adj v w

/-- The total domination number `γ_t(G)`. -/
noncomputable def totalDominationNumber : ℕ :=
  sInf {n | ∃ D : Finset V, IsTotalDominating G (D : Set V) ∧ D.card = n}

end WOWII412d
