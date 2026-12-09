module

public import WOWII161

@[expose] public section

/-!
# Proofs of WOWII Conjectures 446, 448a and 449, and a disproof of 444

The definitions below are copied word for word from `Challenge.lean`. Each one unfolds to
the matching definition in the `WOWII161` development (`supportVerts` after a short
`ext`), and the theorems are then the results `SimpleGraph.conjecture446`,
`SimpleGraph.conjecture448a`, `SimpleGraph.conjecture449` and
`SimpleGraph.conjecture444_false` proved there.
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

/-- `H_{n/2}`: the set of vertices of degree greater than `n/2`. -/
def highDegreeVerts (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => (Fintype.card V : ℚ) / 2 < G.degree v

/-- A family of paths covering all vertices without overlaps (copied from
google-deepmind/formal-conjectures, `FormalConjecturesForMathlib`). -/
def IsPathCover (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- The *path covering number* `p(G)`: the minimum number of vertex-disjoint paths needed
to cover the vertices (copied from google-deepmind/formal-conjectures). -/
noncomputable def pathCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf { k | ∃ P : Finset (Finset V), P.card = k ∧ IsPathCover G P }

/-- `K₄(v)`: the number of `K₄` subgraphs (4-cliques) of `G` containing `v`. -/
def k4Count (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  #((G.cliqueFinset 4).filter (v ∈ ·))

/-- `dd(K₄(v))`: the number of distinct values of `K₄(v)` over the vertices of `G`. -/
def k4DistinctCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #(univ.image (k4Count G))

/-- **WOWII Conjecture 446**, as stated: for a connected graph on `n > 3` vertices,
`α₂(G) ≤ pN(A) + |V ∖ S|`. -/
theorem conjecture446 (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 3 < Fintype.card V) :
    twoIndepNum G ≤ privNbrCount G (minDegreeVerts G) + #(univ \ supportVerts G) := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hS : supportVerts G = G.supportVerts := by
    ext s
    simp [supportVerts, SimpleGraph.supportVerts, SimpleGraph.leafNbrs, Finset.Nonempty]
  rw [hS]
  exact SimpleGraph.conjecture446 G hconn

/-- Conjecture 446 for every connected graph on at least two vertices. -/
theorem conjecture446_of_two_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    twoIndepNum G ≤ privNbrCount G (minDegreeVerts G) + #(univ \ supportVerts G) := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hS : supportVerts G = G.supportVerts := by
    ext s
    simp [supportVerts, SimpleGraph.supportVerts, SimpleGraph.leafNbrs, Finset.Nonempty]
  rw [hS]
  exact SimpleGraph.conjecture446 G hconn

/-- Conjecture 448a for every finite simple graph, with no connectivity or size
hypothesis. -/
theorem conjecture448a_general (G : SimpleGraph V) [DecidableRel G.Adj] :
    twoIndepNum G ≤ #(highDegreeVerts G) + inducedEdgeCard G (univ \ highDegreeVerts G) +
      pathCoverNumber G := by
  exact SimpleGraph.conjecture448a G

/-- **WOWII Conjecture 448a**, as stated: for a connected graph on `n > 3` vertices,
`α₂(G) ≤ |H_{n/2}| + |E(G[V − H_{n/2}])| + p(G)`. -/
theorem conjecture448a (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 3 < Fintype.card V) :
    twoIndepNum G ≤ #(highDegreeVerts G) + inducedEdgeCard G (univ \ highDegreeVerts G) +
      pathCoverNumber G := by
  exact conjecture448a_general G

/-- **WOWII Conjecture 449**, as stated: for a connected graph on `n > 3` vertices,
`α₂(G) ≤ |V ∖ H₃| + ⌈(|E(G[H₃])| − 1)/2⌉`. -/
theorem conjecture449 (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 3 < Fintype.card V) :
    (twoIndepNum G : ℤ) ≤ #(univ \ degreeAtLeastThree G) +
      ⌈((inducedEdgeCard G (degreeAtLeastThree G) : ℚ) - 1) / 2⌉ := by
  have hH : univ \ degreeAtLeastThree G = univ.filter fun v => G.degree v < 3 := by
    ext v
    simp [degreeAtLeastThree]
  rw [hH]
  exact SimpleGraph.conjecture449 G

/-- Conjecture 449 for every finite simple graph, with no connectivity or size
hypothesis. -/
theorem conjecture449_general (G : SimpleGraph V) [DecidableRel G.Adj] :
    (twoIndepNum G : ℤ) ≤ #(univ \ degreeAtLeastThree G) +
      ⌈((inducedEdgeCard G (degreeAtLeastThree G) : ℚ) - 1) / 2⌉ := by
  have hH : univ \ degreeAtLeastThree G = univ.filter fun v => G.degree v < 3 := by
    ext v
    simp [degreeAtLeastThree]
  rw [hH]
  exact SimpleGraph.conjecture449 G

/-- **WOWII Conjecture 444 is false.** The claimed bound
`α₂(G) ≤ n − ⌊dd(K₄(v))/2⌋` for connected graphs on `n > 3` vertices fails (on an 11-vertex
graph). -/
theorem conjecture444_false :
    ¬ ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → 3 < Fintype.card W →
        (twoIndepNum H : ℤ) ≤ (Fintype.card W : ℤ) - (k4DistinctCount H / 2 : ℕ) := by
  exact SimpleGraph.conjecture444_false

end WOWII
