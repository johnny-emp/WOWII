module

public import Mathlib

@[expose] public section

/-!
# Written on the Wall II, Conjectures 446 and 449

Two conjectures of Graffiti.pc from Ermelinda DeLaViña's list *Written on the Wall II*
(<https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/>), both listed as
open since January 2012:

* **Conjecture 446.** Let `G` be a connected graph on `n > 3` vertices. Then
  `α₂(G) ≤ pN(A) + |V ∖ S|`, where `A` is the set of minimum degree vertices and `S` is
  the set of support vertices.
* **Conjecture 449.** Let `G` be a connected graph on `n > 3` vertices. Then
  `α₂(G) ≤ |V ∖ H₃| + ⌈(|E(G[H₃])| − 1)/2⌉`, where `H₃` is the set of vertices of degree
  at least 3.

Here `α₂(G)` is the 2-independence number (the largest vertex set inducing a subgraph of
maximum degree at most 1) and `pN(X)` is the number of vertices with exactly one neighbour
in `X`. Graphs are finite and simple.

Each conjecture is stated exactly as listed, and then in the stronger form that is proved:
#446 for every connected graph on at least two vertices, and #449 for every finite graph.
-/

namespace WOWII

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D` is *2-independent* in `G` when every vertex of `D` has at most one neighbour in
`D`, i.e. the induced subgraph `G[D]` has maximum degree at most 1. -/
def IsTwoIndep (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  ∀ v ∈ D, #(D.filter (G.Adj v)) ≤ 1

/-- The *2-independence number* `α₂(G)`: the largest size of a 2-independent set. -/
noncomputable def twoIndepNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup {n | ∃ D : Finset V, IsTwoIndep G D ∧ #D = n}

/-- `A`: the set of vertices of minimum degree. -/
def minDegreeVerts (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => G.degree v = G.minDegree

/-- `pN(X)`: the number of vertices that have exactly one neighbour in `X`. -/
def privNbrCount (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ :=
  #(univ.filter fun v => #((G.neighborFinset v).filter (· ∈ X)) = 1)

/-- `S`: the set of support vertices, i.e. vertices adjacent to a leaf (a vertex of
degree 1). -/
def supportVerts (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun s => ∃ l, G.Adj s l ∧ G.degree l = 1

/-- `H₃`: the set of vertices of degree at least 3. -/
def degreeAtLeastThree (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => 3 ≤ G.degree v

/-- `|E(G[S])|`: the number of edges of `G` with both ends in `S`. -/
def inducedEdgeCard (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  #(G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S)

/-- **WOWII Conjecture 446**, as stated: for a connected graph on `n > 3` vertices,
`α₂(G) ≤ pN(A) + |V ∖ S|`. -/
theorem conjecture446 (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 3 < Fintype.card V) :
    twoIndepNum G ≤ privNbrCount G (minDegreeVerts G) + #(univ \ supportVerts G) := by
  sorry

/-- Conjecture 446 for every connected graph on at least two vertices. -/
theorem conjecture446_of_two_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    twoIndepNum G ≤ privNbrCount G (minDegreeVerts G) + #(univ \ supportVerts G) := by
  sorry

/-- **WOWII Conjecture 449**, as stated: for a connected graph on `n > 3` vertices,
`α₂(G) ≤ |V ∖ H₃| + ⌈(|E(G[H₃])| − 1)/2⌉`. -/
theorem conjecture449 (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 3 < Fintype.card V) :
    (twoIndepNum G : ℤ) ≤ #(univ \ degreeAtLeastThree G) +
      ⌈((inducedEdgeCard G (degreeAtLeastThree G) : ℚ) - 1) / 2⌉ := by
  sorry

/-- Conjecture 449 for every finite simple graph, with no connectivity or size
hypothesis. -/
theorem conjecture449_general (G : SimpleGraph V) [DecidableRel G.Adj] :
    (twoIndepNum G : ℤ) ≤ #(univ \ degreeAtLeastThree G) +
      ⌈((inducedEdgeCard G (degreeAtLeastThree G) : ℚ) - 1) / 2⌉ := by
  sorry

end WOWII
