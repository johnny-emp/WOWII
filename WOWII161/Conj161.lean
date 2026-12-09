module

public import WOWII161.Basic

@[expose] public section

/-!
# Written on the Wall II, Conjecture 161

> If `G` is a simple connected graph, then `L_s(G) ≥ maximum of λ(v) of the complement of G`.

Here `L_s(G)` is the maximum number of leaves of a spanning tree and `λ(v)` is the local
independence of `v`: the independence number of the subgraph induced by the neighbours
of `v`. The conjecture is listed as open ("O", Aug 8 2005) on the WOWII page
(last update 7/23/2026). It is not in google-deepmind/formal-conjectures.

In the complement, `λ(v)` is the size of the largest clique `K` of `G` that avoids the
closed neighbourhood of `v`.

**Proof.** If `K` is empty there is nothing to show. Otherwise `v ∉ K`, so since `G` is
connected some `u ∈ K` has a neighbour `w ∉ K`. Then `u` is adjacent to the other
`|K| - 1` vertices of `K` and to `w`, so `deg u ≥ |K|`. Extend the star at `u` to a
spanning tree `T`. Then `deg_T u = deg_G u`, and a tree has at least as many leaves as
any of its degrees.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The local independence `λ(v)`: the independence number of the neighbourhood of `v`.
(Same definition as `indepNeighborsCard` in formal-conjectures.) -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The key bound: some vertex has degree at least `λ_{Gᶜ}(v)`. -/
theorem exists_degree_ge_indepNeighborsCard_compl (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (v : α) : ∃ u, indepNeighborsCard Gᶜ v ≤ G.degree u := by
  classical
  obtain ⟨s, hs⟩ := (Gᶜ.induce (Gᶜ.neighborSet v)).exists_isNIndepSet_indepNum
  set K : Finset α := s.map (Function.Embedding.subtype _) with hK
  have hcardK : #K = indepNeighborsCard Gᶜ v := by
    rw [hK, card_map, hs.card_eq]; rfl
  -- members of `K` are pairwise adjacent in `G`, and are not in `N[v]`
  have hKadj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    simp only [hK, mem_map, Function.Embedding.coe_subtype] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hne : x' ≠ y' := fun e => hxy (by rw [e])
    have := hs.isIndepSet hx' hy' hne
    simp only [comap_adj, Function.Embedding.coe_subtype, compl_adj] at this
    by_contra hG
    exact this ⟨hxy, hG⟩
  have hKv : v ∉ K := by
    intro hv
    simp only [hK, mem_map, Function.Embedding.coe_subtype] at hv
    obtain ⟨x', -, hx'⟩ := hv
    have := x'.2
    rw [mem_neighborSet, compl_adj, hx'] at this
    exact this.1 rfl
  rcases K.eq_empty_or_nonempty with hE | ⟨x, hx⟩
  · refine ⟨v, ?_⟩
    rw [← hcardK, hE, card_empty]
    exact Nat.zero_le _
  obtain ⟨d, -, hd1, hd2⟩ :=
    (h.preconnected x v).some.exists_boundary_dart (K : Set α) hx hKv
  refine ⟨d.fst, ?_⟩
  rw [← hcardK, ← card_neighborFinset_eq_degree]
  have hsub : insert d.snd (K.erase d.fst) ⊆ G.neighborFinset d.fst := by
    intro y hy
    rw [mem_insert] at hy
    rw [mem_neighborFinset]
    rcases hy with rfl | hy
    · exact d.adj
    · rw [mem_erase] at hy
      exact hKadj _ hd1 _ hy.2 (Ne.symm hy.1)
  have hnot : d.snd ∉ K.erase d.fst := fun hm => hd2 (mem_of_mem_erase hm)
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_erase_of_mem hd1] at this
  have hpos : 0 < #K := card_pos.mpr ⟨_, hd1⟩
  omega

/-- A spanning tree containing every edge at `u`. -/
theorem exists_isTree_degree_eq (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (u : α) : ∃ T : SimpleGraph α, T ≤ G ∧ T.IsTree ∧
      ∀ [DecidableRel T.Adj], G.degree u ≤ T.degree u := by
  classical
  set H : SimpleGraph α := starGraph u ⊓ G with hH
  have hHle : H ≤ G := inf_le_right
  have hHac : H.IsAcyclic := (isAcyclic_starGraph u).anti inf_le_left
  obtain ⟨T, hHT, hTG, hT⟩ := h.exists_isTree_le_of_le_of_isAcyclic hHle hHac
  refine ⟨T, hTG, hT, fun {_} => ?_⟩
  calc G.degree u ≤ H.degree u := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        apply card_le_card
        intro y hy
        rw [mem_neighborFinset] at hy ⊢
        rw [hH, inf_adj, starGraph_adj]
        exact ⟨⟨hy.ne, Or.inl rfl⟩, hy⟩
    _ ≤ T.degree u := degree_le_of_le hHT

/-- **WOWII Conjecture 161.** For a connected graph `G`, `L_s(G) ≥ max_v λ_{Gᶜ}(v)`. -/
theorem conjecture161_of_nontrivial [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) :
    (((univ.image (indepNeighborsCard Gᶜ)).max' (by simp) : ℕ) : ℝ) ≤ Ls G := by
  classical
  obtain ⟨v, -, hv⟩ := mem_image.mp ((univ.image (indepNeighborsCard Gᶜ)).max'_mem (by simp))
  rw [← hv]
  obtain ⟨u, hu⟩ := exists_degree_ge_indepNeighborsCard_compl G h v
  obtain ⟨T, hTG, hT, hdeg⟩ := exists_isTree_degree_eq G h u
  have hdeg := @hdeg (Classical.decRel _)
  letI := Classical.decRel T.Adj
  have := hT.degree_le_leafCount u
  calc ((indepNeighborsCard Gᶜ v : ℕ) : ℝ) ≤ (leafCount T : ℝ) :=
        Nat.cast_le.mpr (hu.trans (hdeg.trans this))
    _ ≤ Ls G := leafCount_le_Ls G T hTG hT

omit [DecidableEq α] in
theorem Ls_nonneg' (G : SimpleGraph α) [DecidableRel G.Adj] : 0 ≤ Ls G := by
  unfold Ls
  apply Real.sSup_nonneg
  rintro x ⟨T, -, rfl⟩
  positivity

/-- **WOWII Conjecture 161**, for every connected graph, including the one-vertex graph. -/
theorem conjecture161 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    (((univ.image (indepNeighborsCard Gᶜ)).max'
        (by haveI := h.nonempty; simp) : ℕ) : ℝ) ≤ Ls G := by
  rcases subsingleton_or_nontrivial α with hs | hs
  · -- one vertex: every `λ` is `0`
    have hzero : ∀ v, indepNeighborsCard Gᶜ v = 0 := by
      intro v
      unfold indepNeighborsCard
      haveI : IsEmpty ↥(Gᶜ.neighborSet v) :=
        ⟨fun w => (Gᶜ.ne_of_adj w.2) (Subsingleton.elim _ _)⟩
      obtain ⟨s, hs⟩ := (Gᶜ.induce (Gᶜ.neighborSet v)).exists_isNIndepSet_indepNum
      rw [← hs.card_eq, Finset.eq_empty_of_isEmpty s, Finset.card_empty]
    have : (univ.image (indepNeighborsCard Gᶜ)).max' (by haveI := h.nonempty; simp) = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply Finset.max'_le
      intro y hy
      obtain ⟨v, -, rfl⟩ := mem_image.mp hy
      rw [hzero v]
    rw [this, Nat.cast_zero]
    exact Ls_nonneg' G
  · exact conjecture161_of_nontrivial G h

end SimpleGraph
