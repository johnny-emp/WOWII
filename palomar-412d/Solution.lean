module

public import WOWII412d

@[expose] public section

/-!
# Proof of WOWII Conjecture 412d

The definitions are copied word for word from `Challenge.lean`. Each unfolds to the matching
definition in the `WOWII412d` development, where the conjecture is
`WOWII412d.conjecture412d`.
-/

open Finset

namespace WOWII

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

theorem conjecture412d (hconn : G.Connected) (hbip : G.Colorable 2)
    (hn : 2 < Fintype.card V) :
    totalDominationNumber G ≤ (criticalUnion G).ncard := by
  exact WOWII412d.conjecture412d G hconn hbip hn

end WOWII
