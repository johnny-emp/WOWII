module

public import WOWII161.Conj423
public import WOWII161.Conj178

@[expose] public section

/-!
# Written on the Wall II, Conjecture 256 is false

> If `G` is a simple connected graph, then
> `γ_t(G) ≥ 2|N(A)| / max{|N(e)| : e an edge of G}`, where `A` is the set of vertices of
> minimum degree.

The conjecture is listed as open ("O") on the WOWII page (last update 7/23/2026). It is not in
google-deepmind/formal-conjectures.

**Counterexample (15 vertices).** Take a path `h₁ – c – h₂`. Give each hub `hᵢ` six more
neighbours `pᵢ₁, …, pᵢ₆`, and join those in pairs `pᵢ₁pᵢ₂`, `pᵢ₃pᵢ₄`, `pᵢ₅pᵢ₆`.
* The minimum degree is 2, attained by `c` and every `pᵢⱼ`, so `N(A)` is everything except
  `c`, and `|N(A)| = 14`.
* The largest edge neighbourhood is `N(h₁c) = {h₁, h₂, c, p₁₁, …, p₁₆}`, of size 9.
* `{h₁, c, h₂}` is a total dominating set, so `γ_t ≤ 3 < 28/9`.

Vertex numbering: `0 = c`, `1 = h₁`, `2 = h₂`, `3–8 = p₁ⱼ`, `9–14 = p₂ⱼ`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The total domination number. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, (∀ v, ∃ w ∈ D, G.Adj v w) ∧ #D = n}

/-- `max{|N(e)| : e ∈ E(G)}`. -/
def maxEdgeNbhdCard (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.sup (G.edgeNbhdCard)

namespace Counterexample256

/-- The edge list. -/
def edges : List (Fin 15 × Fin 15) :=
  [(0, 1), (0, 2),
   (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (3, 4), (5, 6), (7, 8),
   (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (9, 10), (11, 12), (13, 14)]

/-- Adjacency, as a Boolean function. -/
def adjB (a b : Fin 15) : Bool := edges.contains (a, b) || edges.contains (b, a)

/-- The counterexample graph. -/
def G : SimpleGraph (Fin 15) where
  Adj a b := adjB a b = true
  symm := ⟨fun a b h => by
    simp only [adjB, Bool.or_eq_true] at h ⊢; exact h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))

theorem connected : G.Connected := by
  have h : ∀ v, G.Reachable 0 v := by
    have a : ∀ x y : Fin 15, adjB x y = true → G.Reachable x y :=
      fun x y hxy => Adj.reachable hxy
    have r1 : G.Reachable 0 1 := a 0 1 rfl
    have r2 : G.Reachable 0 2 := a 0 2 rfl
    intro v
    fin_cases v
    · exact Reachable.refl _
    · exact r1
    · exact r2
    all_goals first
      | exact r1.trans (a 1 _ rfl)
      | exact r2.trans (a 2 _ rfl)
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

theorem degree_ge_two : ∀ v, 2 ≤ G.degree v := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  revert v
  decide

theorem minDegree_eq : G.minDegree = 2 :=
  le_antisymm
    ((G.minDegree_le_degree 0).trans (by rw [← card_neighborFinset_eq_degree]; decide))
    (G.le_minDegree_of_forall_le_degree 2 degree_ge_two)

theorem nbhdSet_card : #(G.nbhdSet G.minDegreeVerts) = 14 := by
  have : G.minDegreeVerts = univ.filter fun v => #(G.neighborFinset v) = 2 := by
    unfold minDegreeVerts
    rw [minDegree_eq]
    apply filter_congr
    intro v _
    rw [card_neighborFinset_eq_degree]
  rw [this]
  decide

theorem edgeNbhdCard_le : ∀ u v : Fin 15, G.Adj u v → G.edgeNbhdCard s(u, v) ≤ 9 := by
  unfold edgeNbhdCard
  simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  decide

theorem maxEdgeNbhdCard_le : G.maxEdgeNbhdCard ≤ 9 := by
  apply Finset.sup_le
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact edgeNbhdCard_le u v ((mem_edgeFinset).mp he)

theorem maxEdgeNbhdCard_pos : 0 < G.maxEdgeNbhdCard := by
  have he : s((0 : Fin 15), 1) ∈ G.edgeFinset := (mem_edgeFinset).mpr (show adjB 0 1 = true from rfl)
  refine lt_of_lt_of_le ?_ (Finset.le_sup he)
  unfold edgeNbhdCard
  apply card_pos.mpr
  exact ⟨1, by simp only [mem_filter, mem_univ, true_and]; exact ⟨0, Sym2.mem_mk_left _ _, rfl⟩⟩

theorem totalDominationNumber_le : G.totalDominationNumber ≤ 3 := by
  apply Nat.sInf_le
  refine ⟨{0, 1, 2}, ?_, rfl⟩
  decide

end Counterexample256

/-- **WOWII Conjecture 256 is false.** -/
theorem conjecture256_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected →
        2 * (#(H.nbhdSet H.minDegreeVerts) : ℝ) / H.maxEdgeNbhdCard ≤ H.totalDominationNumber := by
  intro h
  have h1 := h (Fin 15) Counterexample256.G Counterexample256.connected
  rw [Counterexample256.nbhdSet_card] at h1
  have hm := Counterexample256.maxEdgeNbhdCard_le
  have hp := Counterexample256.maxEdgeNbhdCard_pos
  have ht := Counterexample256.totalDominationNumber_le
  have hm' : (Counterexample256.G.maxEdgeNbhdCard : ℝ) ≤ 9 := by exact_mod_cast hm
  have hp' : (0 : ℝ) < Counterexample256.G.maxEdgeNbhdCard := by exact_mod_cast hp
  have ht' : (Counterexample256.G.totalDominationNumber : ℝ) ≤ 3 := by exact_mod_cast ht
  rw [div_le_iff₀ hp'] at h1
  push_cast at h1
  nlinarith

end SimpleGraph
