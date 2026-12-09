module

public import WOWII161.Conj423

@[expose] public section

/-!
# Written on the Wall II, Conjecture 446

> Let `G` be a connected graph on `n > 3` vertices. Then `α₂(G) ≤ pN(A) + |V ∖ S|`, where
> `A` is the set of minimum degree vertices and `S` is the set of support vertices.

Definitions (from the WOWII glossary):
* `α₂(G)`, the 2-independence number, is the largest size of a vertex set whose induced
  subgraph has maximum degree at most 1.
* `pN(X)` is the number of vertices with exactly one neighbour in `X`.
* A support vertex is a vertex adjacent to a leaf (a vertex of degree 1).

The conjecture is listed as open ("O", Jan 2012) on the WOWII page (last update 7/23/2026).
It is not in google-deepmind/formal-conjectures. We prove it for every connected graph on
`n ≥ 2` vertices.

**Proof.** If there are no leaves, then `S = ∅` and `α₂ ≤ n`. Otherwise `δ = 1` and `A` is
the set of leaves. A support with exactly one leaf neighbour is counted by `pN(A)`. Let
`S₂` be the supports with at least two leaves, and let `D` be 2-independent. For `s ∈ S₂`,
some vertex of `{s} ∪ leaves(s)` is outside `D`: if `s ∈ D` and every leaf of `s` were in
`D`, then `s` would have two neighbours in `D`. These sets are disjoint for different
supports, so `|S₂| ≤ n - |D|`. Hence `|D| ≤ n - |S₂| ≤ n - |S| + pN(A)`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `D` is 2-independent: every vertex of `D` has at most one neighbour in `D`. -/
def IsTwoIndep (G : SimpleGraph α) [DecidableRel G.Adj] (D : Finset α) : Prop :=
  ∀ v ∈ D, #(D.filter (G.Adj v)) ≤ 1

/-- The 2-independence number `α₂(G)`. -/
noncomputable def twoIndepNum (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  sSup {n | ∃ D : Finset α, G.IsTwoIndep D ∧ #D = n}

/-- `pN(X)`: the number of vertices with exactly one neighbour in `X`. -/
def privNbrCount (G : SimpleGraph α) [DecidableRel G.Adj] (X : Finset α) : ℕ :=
  #(univ.filter fun v => #((G.neighborFinset v).filter (· ∈ X)) = 1)

/-- The leaves adjacent to `s`. -/
def leafNbrs (G : SimpleGraph α) [DecidableRel G.Adj] (s : α) : Finset α :=
  (G.neighborFinset s).filter fun l => G.degree l = 1

/-- The support vertices: those adjacent to a leaf. -/
def supportVerts (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  univ.filter fun s => (G.leafNbrs s).Nonempty

/-- The key bound for a single 2-independent set. -/
theorem card_le_of_isTwoIndep [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (D : Finset α) (hD : G.IsTwoIndep D) :
    #D ≤ G.privNbrCount G.minDegreeVerts + #(univ \ G.supportVerts) := by
  classical
  set S := G.supportVerts with hS
  by_cases hSe : S = ∅
  · rw [hSe, sdiff_empty]
    exact (card_le_univ D).trans le_add_self
  -- there is a leaf, so `δ = 1` and `A` is the set of leaves
  obtain ⟨s0, hs0⟩ := nonempty_iff_ne_empty.mpr hSe
  have hdpos : ∀ v, 1 ≤ G.degree v := by
    intro v
    obtain ⟨x, hx⟩ := exists_ne v
    exact (h.preconnected v x).degree_pos_left hx.symm
  have hmin1 : G.minDegree = 1 := by
    simp only [hS, supportVerts, mem_filter, mem_univ, true_and] at hs0
    obtain ⟨l, hl⟩ := hs0
    simp only [leafNbrs, mem_filter] at hl
    have h1 := G.minDegree_le_degree l
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have h2 := hdpos v
    omega
  have hA : ∀ x, x ∈ G.minDegreeVerts ↔ G.degree x = 1 := by
    intro x; simp [minDegreeVerts, hmin1]
  -- split the supports
  set S1 := S.filter fun s => #(G.leafNbrs s) = 1 with hS1
  set S2 := S.filter fun s => ¬ #(G.leafNbrs s) = 1 with hS2
  have hsplit : #S = #S1 + #S2 := (card_filter_add_card_filter_not _).symm
  have hS1P : #S1 ≤ G.privNbrCount G.minDegreeVerts := by
    apply card_le_card
    intro s hs
    simp only [hS1, mem_filter] at hs
    simp only [mem_filter, mem_univ, true_and]
    have : (G.neighborFinset s).filter (· ∈ G.minDegreeVerts) = G.leafNbrs s := by
      ext x; simp [leafNbrs, hA]
    rw [this]; exact hs.2
  -- the injection `S₂ → V ∖ D`
  let f : α → α := fun s =>
    if hx : ∃ l, G.Adj s l ∧ G.degree l = 1 ∧ l ∉ D then hx.choose else s
  have hf : ∀ s ∈ S2, f s ∉ D ∧ (f s = s ∨ (G.Adj s (f s) ∧ G.degree (f s) = 1)) := by
    intro s hs
    simp only [hS2, hS, supportVerts, mem_filter, mem_univ, true_and] at hs
    obtain ⟨hne, hn1⟩ := hs
    by_cases hx : ∃ l, G.Adj s l ∧ G.degree l = 1 ∧ l ∉ D
    · have hc := hx.choose_spec
      have hfs : f s = hx.choose := dif_pos hx
      rw [hfs]
      exact ⟨hc.2.2, Or.inr ⟨hc.1, hc.2.1⟩⟩
    · have hfs : f s = s := dif_neg hx
      rw [hfs]
      refine ⟨fun hsD => ?_, Or.inl rfl⟩
      push Not at hx
      have h2 : 2 ≤ #(G.leafNbrs s) := by
        have := hne.card_pos; omega
      have hsub : G.leafNbrs s ⊆ D.filter (G.Adj s) := by
        intro l hl
        simp only [leafNbrs, mem_filter, mem_neighborFinset] at hl
        simp only [mem_filter]
        exact ⟨hx l hl.1 hl.2, hl.1⟩
      have := hD s hsD
      have := card_le_card hsub
      omega
  have hdeg2 : ∀ s ∈ S2, G.degree s ≠ 1 := by
    intro s hs hs1
    simp only [hS2, hS, supportVerts, mem_filter, mem_univ, true_and] at hs
    obtain ⟨hne, hn1⟩ := hs
    have : #(G.leafNbrs s) ≤ 1 := by
      rw [← hs1, ← card_neighborFinset_eq_degree]
      exact card_le_card (filter_subset _ _)
    have := hne.card_pos
    omega
  have hinj : Set.InjOn f S2 := by
    intro s hs t ht hst
    obtain ⟨-, hfs⟩ := hf s hs
    obtain ⟨-, hft⟩ := hf t ht
    rcases hfs with hfs | ⟨hsa, hsd⟩ <;> rcases hft with hft | ⟨hta, htd⟩
    · rw [← hfs, ← hft]; exact hst
    · exfalso; exact hdeg2 s hs (by rw [← hfs, hst]; exact htd)
    · exfalso; exact hdeg2 t ht (by rw [← hft, ← hst]; exact hsd)
    · -- `f s` is a leaf adjacent to both `s` and `t`
      by_contra hne
      have hl := f s
      have h1 : G.Adj (f s) s := hsa.symm
      have h2 : G.Adj (f s) t := hst ▸ hta.symm
      have hsub : ({s, t} : Finset α) ⊆ G.neighborFinset (f s) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa
      have := card_le_card hsub
      rw [card_pair hne, card_neighborFinset_eq_degree, hsd] at this
      omega
  have hS2D : #S2 ≤ #(univ \ D) := by
    apply card_le_card_of_injOn f _ hinj
    intro s hs
    simp only [coe_sdiff, coe_univ, Set.mem_sdiff, Set.mem_univ, mem_coe, true_and]
    exact (hf s hs).1
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hS2D
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have hSle : #S ≤ Fintype.card α := card_le_univ S
  have hDle : #D ≤ Fintype.card α := card_le_univ D
  omega

/-- **WOWII Conjecture 446.** -/
theorem conjecture446 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) :
    G.twoIndepNum ≤ G.privNbrCount G.minDegreeVerts + #(univ \ G.supportVerts) := by
  apply csSup_le
  · exact ⟨0, ∅, by simp [IsTwoIndep], rfl⟩
  · rintro n ⟨D, hD, rfl⟩
    exact card_le_of_isTwoIndep G h D hD

end SimpleGraph
