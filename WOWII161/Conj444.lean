module

public import WOWII161.Conj449

@[expose] public section

/-!
# Written on the Wall II, Conjecture 444 is false

> Let `G` be a connected graph on `n > 3` vertices. Then `α₂(G) ≤ n - ⌊dd(K₄(v))/2⌋`, where
> `dd(K₄(v))` is the number of distinct values in the sequence of the numbers of `K₄`
> subgraphs incident to each vertex.

The conjecture is listed as open (Jan 2012) on the WOWII list (updated December 2, 2026).

**Counterexample (11 vertices).** Vertices `0, 1, 2, 3` form a `K₄`. The other seven vertices
are three adjacent pairs `{4, 5}`, `{6, 7}`, `{8, 9}` and a single vertex `10`, each joined to
some of `0, 1, 2, 3`. The numbers of `K₄`s at vertices `0, …, 10` are
`10, 9, 12, 13, 2, 1, 5, 1, 7, 4, 0`, which take 10 distinct values. So the bound is
`11 - 5 = 6`. But `{4, …, 10}` induces three disjoint edges and an isolated vertex, so
`α₂(G) ≥ 7`.

Graffiti.pc checked every connected graph on at most 10 vertices, so this counterexample has
the smallest possible order.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `K₄(v)`: the number of `K₄` subgraphs (4-cliques) containing `v`. -/
def k4Count (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  #((G.cliqueFinset 4).filter (v ∈ ·))

/-- `dd(K₄(v))`: the number of distinct values of `K₄(v)` over the vertices. -/
def k4DistinctCount (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  #(univ.image G.k4Count)

theorem k4Count_eq (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    G.k4Count v = #((univ.powersetCard 4).filter fun s : Finset α =>
      v ∈ s ∧ G.IsClique (s : Set α)) := by
  unfold k4Count
  congr 1
  ext s
  simp only [mem_filter, mem_cliqueFinset_iff, mem_powersetCard, subset_univ,
    true_and, isNClique_iff]
  tauto

namespace Counterexample444

/-- The edge list. -/
def edges : List (Fin 11 × Fin 11) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
   (4, 5), (1, 4), (2, 4), (3, 4), (2, 5), (3, 5),
   (6, 7), (0, 6), (1, 6), (2, 6), (3, 6), (1, 7), (3, 7),
   (8, 9), (0, 8), (1, 8), (2, 8), (3, 8), (0, 9), (2, 9), (3, 9),
   (0, 10), (3, 10)]

/-- Adjacency, as a Boolean function. -/
def adjB (a b : Fin 11) : Bool := edges.contains (a, b) || edges.contains (b, a)

/-- The counterexample graph. -/
def G : SimpleGraph (Fin 11) where
  Adj a b := adjB a b = true
  symm := ⟨fun a b h => by
    simp only [adjB, Bool.or_eq_true] at h ⊢; exact h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))

theorem connected : G.Connected := by
  have a : ∀ x y : Fin 11, adjB x y = true → G.Reachable x y := fun x y hxy => Adj.reachable hxy
  have h : ∀ v, G.Reachable 3 v := by
    intro v
    fin_cases v
    · exact a 3 0 rfl
    · exact a 3 1 rfl
    · exact a 3 2 rfl
    · exact Reachable.refl _
    · exact a 3 4 rfl
    · exact a 3 5 rfl
    · exact a 3 6 rfl
    · exact a 3 7 rfl
    · exact a 3 8 rfl
    · exact a 3 9 rfl
    · exact a 3 10 rfl
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

/-- The numbers of `K₄`s at the vertices. -/
def k4Table : Fin 11 → ℕ := ![10, 9, 12, 13, 2, 1, 5, 1, 7, 4, 0]

set_option maxRecDepth 100000 in
theorem k4Count_eq_table : G.k4Count = k4Table := by
  funext v
  rw [k4Count_eq]
  fin_cases v <;> decide +kernel

theorem k4DistinctCount_eq : G.k4DistinctCount = 10 := by
  unfold k4DistinctCount
  rw [k4Count_eq_table]
  decide

theorem twoIndepNum_ge : 7 ≤ G.twoIndepNum := by
  apply le_csSup
  · refine ⟨Fintype.card (Fin 11), ?_⟩
    rintro n ⟨D, -, rfl⟩
    exact card_le_univ D
  · refine ⟨{4, 5, 6, 7, 8, 9, 10}, ?_, rfl⟩
    unfold IsTwoIndep
    decide

end Counterexample444

/-- **WOWII Conjecture 444 is false.** -/
theorem conjecture444_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → 3 < Fintype.card V →
        (H.twoIndepNum : ℤ) ≤ (Fintype.card V : ℤ) - (H.k4DistinctCount / 2 : ℕ) := by
  intro h
  have := h (Fin 11) Counterexample444.G Counterexample444.connected (by decide)
  rw [Counterexample444.k4DistinctCount_eq, Fintype.card_fin] at this
  have := Counterexample444.twoIndepNum_ge
  omega

end SimpleGraph
