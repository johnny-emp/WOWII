module

public import Mathlib

@[expose] public section

/-!
# Spanning trees with many leaves: shared tools

* `Ls G`: the maximum number of leaves of a spanning tree of `G`, copied word for word
  from google-deepmind/formal-conjectures
  (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/SpanningTree.lean`).
* `leafCount_le_Ls`: every spanning tree `T ≤ G` gives a lower bound on `Ls G`.
* `IsTree.degree_le_leafCount`: a finite tree has at least as many leaves as the degree
  of any of its vertices.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected.
(Copied verbatim from formal-conjectures.) -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- The number of leaves (degree-one vertices) of a graph. -/
def leafCount (T : SimpleGraph α) [DecidableRel T.Adj] : ℕ :=
  #(univ.filter fun v => T.degree v = 1)

/-- Every spanning tree of `G` has at most `Ls G` leaves. -/
theorem leafCount_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj] (T : SimpleGraph α)
    [DecidableRel T.Adj] (hle : T ≤ G) (hT : T.IsTree) : (leafCount T : ℝ) ≤ Ls G := by
  classical
  set S : G.Subgraph := toSubgraph T hle with hS
  have hspan : S.IsSpanning := toSubgraph.isSpanning T hle
  have hcoe : S.spanningCoe = T := by
    ext a b; rfl
  have htree : IsTree S.coe := by
    have : IsTree S.spanningCoe := hcoe ▸ hT
    exact (S.spanningCoeEquivCoeOfSpanning hspan).isTree_iff.mp this
  unfold Ls
  apply le_csSup
  · refine ⟨Fintype.card α, ?_⟩
    rintro x ⟨U, -, rfl⟩
    simp only
    exact_mod_cast card_le_univ _
  · refine ⟨S, ⟨hspan, htree⟩, ?_⟩
    simp only
    unfold leafCount
    congr 2
    ext v
    simp only [mem_filter, Set.mem_toFinset, mem_univ, true_and, hS]
    rw [degree_toSubgraph]
    simp [toSubgraph]

/-- In a finite tree, the number of leaves is at least the degree of any vertex. -/
theorem IsTree.degree_le_leafCount [Nontrivial α] {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) (u : α) : T.degree u ≤ leafCount T := by
  classical
  -- every vertex has positive degree
  have hpos : ∀ v, 1 ≤ T.degree v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    exact (hT.connected.preconnected v w).degree_pos_left hw.symm
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  -- pointwise: 2 ≤ deg v + [deg v = 1]
  have hpt : ∀ v, 2 ≤ T.degree v + (if T.degree v = 1 then 1 else 0) := by
    intro v
    have := hpos v
    split_ifs with h <;> omega
  have h1 : ∑ v ∈ univ.erase u, 2 ≤
      ∑ v ∈ univ.erase u, (T.degree v + (if T.degree v = 1 then 1 else 0)) :=
    sum_le_sum fun v _ => hpt v
  rw [sum_add_distrib] at h1
  have h2 : ∑ v ∈ univ.erase u, (if T.degree v = 1 then 1 else 0) ≤ leafCount T := by
    unfold leafCount
    rw [card_filter]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
  have h3 : ∑ v, T.degree v = T.degree u + ∑ v ∈ univ.erase u, T.degree v :=
    (add_sum_erase _ _ (mem_univ u)).symm
  have h4 : #(univ.erase u) + 1 = Fintype.card α := by
    rw [card_erase_of_mem (mem_univ u), card_univ]
    have := Fintype.card_pos (α := α)
    omega
  simp only [sum_const, smul_eq_mul] at h1
  omega

end SimpleGraph
