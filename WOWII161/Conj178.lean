module

public import WOWII161.Conj179

@[expose] public section

/-!
# Written on the Wall II, Conjecture 178

> If `G` is a simple connected graph on at least 2 vertices, then
> `L_s(G) + b(G) ≥ maximum of λ(v) + maximum of {|N(e)| : e an edge of G}`.

Here `N(e)` for `e = uw` is the set of vertices adjacent to `u` or to `w` (it contains `u`
and `w`). The conjecture is listed as open ("O", Aug 8 2005) on the WOWII page (last update
7/23/2026). It is not in google-deepmind/formal-conjectures. The page notes that
`L_s ≥ max |N(e)| - 2` and `b ≥ max λ + 1`, so the conjecture asks for one more.

**Proof.** Fix `v` with `λ(v)` maximum and an independent `I ⊆ N(v)` with `|I| = λ(v)`.
* If `v` is adjacent to every other vertex, then `L_s ≥ deg v = n - 1 ≥ |N(e)| - 1` and
  `b ≥ |I ∪ {v}| = λ(v) + 1`.
* Otherwise pick `z ∉ N[v]`. Then `I ∪ {v, z}` is bipartite with parts `I` and `{v, z}`,
  so `b ≥ λ(v) + 2`. Separately, extend the double star on the edge `uw` to a spanning
  tree `T`. Then `deg_T u + deg_T w ≥ |N(e)|`, and any two vertices of a tree satisfy
  `deg u + deg w ≤ #leaves + 2`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `|N(e)|` for an edge `e`: the vertices adjacent to an endpoint of `e`. -/
def edgeNbhdCard (G : SimpleGraph α) [DecidableRel G.Adj] (e : Sym2 α) : ℕ :=
  #(univ.filter fun x => ∃ y ∈ e, G.Adj y x)

/-- In a finite tree, `deg u + deg w ≤ #leaves + 2` for distinct `u, w`. -/
theorem IsTree.degree_add_degree_le [Nontrivial α] {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) {u w : α} (huw : u ≠ w) :
    T.degree u + T.degree w ≤ leafCount T + 2 := by
  classical
  have hpos : ∀ v, 1 ≤ T.degree v := by
    intro v
    obtain ⟨x, hx⟩ := exists_ne v
    exact (hT.connected.preconnected v x).degree_pos_left hx.symm
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  set R : Finset α := (univ.erase u).erase w with hR
  have hpt : ∀ v, 2 ≤ T.degree v + (if T.degree v = 1 then 1 else 0) := by
    intro v; have := hpos v; split_ifs <;> omega
  have h1 : ∑ v ∈ R, 2 ≤ ∑ v ∈ R, (T.degree v + (if T.degree v = 1 then 1 else 0)) :=
    sum_le_sum fun v _ => hpt v
  rw [sum_add_distrib] at h1
  have h2 : ∑ v ∈ R, (if T.degree v = 1 then 1 else 0) ≤ leafCount T := by
    unfold leafCount
    rw [card_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun x _ => mem_univ x) (fun _ _ _ => by positivity)
  have hwmem : w ∈ univ.erase u := mem_erase.mpr ⟨huw.symm, mem_univ w⟩
  have h3 : ∑ v, T.degree v = T.degree u + (T.degree w + ∑ v ∈ R, T.degree v) := by
    rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ hwmem]
  have h4 : #R + 2 = Fintype.card α := by
    rw [hR, card_erase_of_mem (mem_erase.mpr ⟨huw.symm, mem_univ w⟩),
      card_erase_of_mem (mem_univ u), card_univ]
    have : 2 ≤ Fintype.card α := Fintype.one_lt_card
    omega
  simp only [sum_const, smul_eq_mul] at h1
  omega

/-- If no edge leaves `C`, a vertex of `C` cannot reach a vertex outside `C`. -/
theorem not_reachable_of_closed (H : SimpleGraph α) (C : Set α) {a c : α} (ha : a ∈ C)
    (hc : c ∉ C) (hC : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C) : ¬ H.Reachable a c := by
  rintro ⟨p⟩
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart C ha hc
  exact hd2 (hC _ hd1 _ d.adj)

/-- A spanning tree containing the double star of the edge `uw`. -/
theorem exists_isTree_double_star (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {u w : α} (huw : G.Adj u w) :
    ∃ T : SimpleGraph α, T ≤ G ∧ T.IsTree ∧ (∀ x, G.Adj u x → T.Adj u x) ∧
      (∀ y, G.Adj w y → y ≠ u → ¬ G.Adj u y → T.Adj w y) := by
  classical
  let P : α → α → Prop := fun a b => a = u ∨ (a = w ∧ b ≠ u ∧ ¬ G.Adj u b)
  let H : SimpleGraph α :=
    { Adj := fun a b => G.Adj a b ∧ (P a b ∨ P b a)
      symm := ⟨fun a b ⟨hab, hp⟩ => ⟨hab.symm, hp.symm⟩⟩
      loopless := ⟨fun a ha => G.loopless.irrefl a ha.1⟩ }
  have hHle : H ≤ G := fun a b hab => hab.1
  have hHadj : ∀ a b, H.Adj a b ↔ G.Adj a b ∧ (P a b ∨ P b a) := fun _ _ => Iff.rfl
  -- neighbours in `H` of a vertex `x ∉ {u, w}`: only `u` if `x ∈ N(u)`, only `w` otherwise
  have hnbr : ∀ x, x ≠ u → x ≠ w → ∀ y, H.Adj x y →
      (G.Adj u x ∧ y = u) ∨ (¬ G.Adj u x ∧ y = w) := by
    intro x hxu hxw y hxy
    rw [hHadj] at hxy
    obtain ⟨hG, hp⟩ := hxy
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · exact absurd hp hxu
      · exact absurd hp.1 hxw
    · rcases hp with rfl | ⟨rfl, -, hn⟩
      · exact Or.inl ⟨hG.symm, rfl⟩
      · exact Or.inr ⟨hn, rfl⟩
  have hac : H.IsAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]
    -- an edge to a vertex whose only neighbour is the other endpoint is a bridge
    have key : ∀ a x, H.Adj a x → x ≠ u → x ≠ w → H.IsBridge s(a, x) := by
      intro a x hax hxu hxw
      rw [isBridge_iff]
      apply not_reachable_of_neighborSet_right_eq_empty (H.ne_of_adj hax)
      ext y
      simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hxy
      have h1 := hnbr x hxu hxw y hxy
      have h2 := hnbr x hxu hxw a hax.symm
      have hya : y = a := by
        rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact h1b.trans h2b.symm
        · exact absurd h1a h2a
        · exact absurd h2a h1a
        · exact h1b.trans h2b.symm
      subst hya
      exact Sym2.eq_swap
    intro a c hac
    by_cases hc : c ≠ u ∧ c ≠ w
    · exact key a c hac hc.1 hc.2
    by_cases ha : a ≠ u ∧ a ≠ w
    · rw [Sym2.eq_swap]; exact key c a hac.symm ha.1 ha.2
    -- both endpoints in `{u, w}`: the edge is `uw`
    have hcw : (a = u ∧ c = w) ∨ (a = w ∧ c = u) := by
      have hac' := H.ne_of_adj hac
      have hc' : c = u ∨ c = w := by
        by_contra hh; push Not at hh; exact hc hh
      have ha' : a = u ∨ a = w := by
        by_contra hh; push Not at hh; exact ha hh
      rcases ha' with h1 | h1 <;> rcases hc' with h2 | h2
      · exact absurd (h1.trans h2.symm) hac'
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hac'
    -- the component of `w` after deleting `uw` is `{w} ∪ (N_H(w) \ {u})`
    have hbr : ¬ (H.deleteEdges {s(u, w)}).Reachable w u := by
      apply not_reachable_of_closed _ {x | x = w ∨ (H.Adj w x ∧ x ≠ u)} (Or.inl rfl)
      · show ¬ (u = w ∨ (H.Adj w u ∧ u ≠ u))
        rintro (h' | ⟨-, h'⟩)
        · exact G.ne_of_adj huw h'
        · exact h' rfl
      · intro x hx y hxy
        simp only [deleteEdges_adj, Set.mem_singleton_iff] at hxy
        obtain ⟨hxy, hne⟩ := hxy
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rcases hx with rfl | ⟨hwx, hxu⟩
        · right
          refine ⟨hxy, fun hyu => hne ?_⟩
          rw [hyu, Sym2.eq_swap]
        · left
          have hxw : x ≠ w := (H.ne_of_adj hwx).symm
          rcases hnbr x hxu hxw y hxy with ⟨hux, -⟩ | ⟨-, hyw⟩
          · exfalso
            rcases hnbr x hxu hxw w hwx.symm with ⟨-, h'⟩ | ⟨h', -⟩
            · exact G.ne_of_adj huw h'.symm
            · exact h' hux
          · exact hyw
    rcases hcw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [isBridge_iff]; intro hr; exact hbr hr.symm
    · rw [isBridge_iff, Sym2.eq_swap]; exact hbr
  obtain ⟨T, hHT, hTG, hT⟩ := h.exists_isTree_le_of_le_of_isAcyclic hHle hac
  refine ⟨T, hTG, hT, fun x hx => hHT ⟨hx, Or.inl (Or.inl rfl)⟩, ?_⟩
  intro y hy hyu hny
  exact hHT ⟨hy, Or.inl (Or.inr ⟨rfl, hyu, hny⟩)⟩

/-- `|N(e)| - 2 ≤ L_s`, in the form `|N(uw)| ≤ leaves + 2` for a suitable spanning tree. -/
theorem edgeNbhdCard_le_Ls_add_two [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {u w : α} (huw : G.Adj u w) :
    (edgeNbhdCard G s(u, w) : ℝ) ≤ Ls G + 2 := by
  classical
  obtain ⟨T, hTG, hT, hu, hw⟩ := exists_isTree_double_star G h huw
  have hne : u ≠ w := G.ne_of_adj huw
  have hdeg := hT.degree_add_degree_le hne
  have hcount : edgeNbhdCard G s(u, w) ≤ T.degree u + T.degree w := by
    unfold edgeNbhdCard
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hsub : (univ.filter fun x => ∃ y ∈ s(u, w), G.Adj y x) ⊆
        T.neighborFinset u ∪ (insert u ((T.neighborFinset w).filter fun y => y ≠ u)) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rcases hy with rfl | rfl
      · exact mem_union_left _ ((mem_neighborFinset _ _ _).mpr (hu x hyx))
      · by_cases hxu : x = u
        · subst hxu; exact mem_union_right _ (mem_insert_self _ _)
        by_cases hux : G.Adj u x
        · exact mem_union_left _ ((mem_neighborFinset _ _ _).mpr (hu x hux))
        · refine mem_union_right _ (mem_insert_of_mem ?_)
          simp only [mem_filter, mem_neighborFinset]
          exact ⟨hw x hyx hxu hux, hxu⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have h1 : #(insert u ((T.neighborFinset w).filter fun y => y ≠ u)) ≤ #(T.neighborFinset w) := by
      have hTuw : T.Adj w u := (hu w huw).symm
      rw [card_insert_of_notMem (by simp)]
      have : (T.neighborFinset w).filter (fun y => y ≠ u) = (T.neighborFinset w).erase u := by
        ext y; simp [and_comm]
      rw [this, card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hTuw)]
      have : 0 < #(T.neighborFinset w) := card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr hTuw⟩
      omega
    omega
  have := leafCount_le_Ls G T hTG hT
  have h' : (edgeNbhdCard G s(u, w) : ℝ) ≤ (leafCount T : ℝ) + 2 := by
    exact_mod_cast hcount.trans hdeg
  linarith

/-- A two-coloured vertex set bounds `largestInducedBipartiteSubgraphSize` from below. -/
theorem card_le_largestInducedBipartiteSubgraphSize (G : SimpleGraph α) (s : Finset α)
    (c : α → Fin 2) (hc : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y) :
    #s ≤ G.largestInducedBipartiteSubgraphSize := by
  apply le_csSup
  · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨s, induce_isBipartite_of_coloring G s c hc, rfl⟩

/-- **WOWII Conjecture 178.** For a connected graph `G` on at least two vertices,
`L_s(G) + b(G) ≥ max_v λ(v) + max_e |N(e)|`. -/
theorem conjecture178 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) :
    ((univ.sup (indepNeighborsCard G) : ℕ) : ℝ) + ((G.edgeFinset.sup (edgeNbhdCard G) : ℕ) : ℝ)
      ≤ Ls G + b G := by
  classical
  -- maximisers
  obtain ⟨v, -, hv⟩ := exists_mem_eq_sup univ univ_nonempty (indepNeighborsCard G)
  have hEne : G.edgeFinset.Nonempty := by
    obtain ⟨a, c, hac⟩ := exists_pair_ne α
    obtain ⟨p⟩ := h.preconnected a c
    obtain ⟨d, -, -, -⟩ := p.exists_boundary_dart {a} rfl (by simpa using hac.symm)
    exact ⟨_, (mem_edgeFinset).mpr d.edge_mem⟩
  obtain ⟨e, he, heq⟩ := exists_mem_eq_sup _ hEne (edgeNbhdCard G)
  rw [hv, heq]
  induction e using Sym2.ind with
  | _ u w =>
  have huw : G.Adj u w := (mem_edgeFinset).mp he
  -- the independent set `I` in `N(v)`
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  set I : Finset α := s.map (Function.Embedding.subtype _) with hI
  have hIcard : #I = indepNeighborsCard G v := by
    rw [hI, card_map, hs.card_eq]; rfl
  have hIN : ∀ x ∈ I, G.Adj v x := by
    intro x hx
    simp only [hI, mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨x', -, rfl⟩ := hx
    exact x'.2
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [hI, mem_map, Function.Embedding.coe_subtype] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hne : x' ≠ y' := fun e => hxy.ne (by rw [e])
    exact hs.isIndepSet hx' hy' hne (by simpa using hxy)
  have hvI : v ∉ I := fun hm => G.loopless.irrefl v (hIN v hm)
  let c : α → Fin 2 := fun x => if x ∈ I then 0 else 1
  by_cases huniv : ∃ z, z ≠ v ∧ ¬ G.Adj v z
  · obtain ⟨z, hzv, hvz⟩ := huniv
    have hzI : z ∉ I := fun hm => hvz (hIN z hm)
    have hb : #(insert z (insert v I)) ≤ G.largestInducedBipartiteSubgraphSize := by
      apply card_le_largestInducedBipartiteSubgraphSize G _ c
      intro x hx y hy hxy
      simp only [mem_insert] at hx hy
      by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
      · exact absurd hxy (hIind x hxI y hyI)
      · simp [c, hxI, hyI]
      · simp [c, hxI, hyI]
      · exfalso
        have hx' : x = z ∨ x = v := by tauto
        have hy' : y = z ∨ y = v := by tauto
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact G.loopless.irrefl _ hxy
        · exact hvz hxy.symm
        · exact hvz hxy
        · exact G.loopless.irrefl _ hxy
    rw [card_insert_of_notMem (by simp [hzv, hzI]), card_insert_of_notMem hvI, hIcard] at hb
    have hb' : (indepNeighborsCard G v : ℝ) + 2 ≤ b G := by
      unfold b; exact_mod_cast hb
    have := edgeNbhdCard_le_Ls_add_two G h huw
    linarith
  · push Not at huniv
    have hb : #(insert v I) ≤ G.largestInducedBipartiteSubgraphSize := by
      apply card_le_largestInducedBipartiteSubgraphSize G _ c
      intro x hx y hy hxy
      simp only [mem_insert] at hx hy
      by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
      · exact absurd hxy (hIind x hxI y hyI)
      · simp [c, hxI, hyI]
      · simp [c, hxI, hyI]
      · exfalso
        have hx' : x = v := by tauto
        have hy' : y = v := by tauto
        subst hx' hy'
        exact G.loopless.irrefl _ hxy
    rw [card_insert_of_notMem hvI, hIcard] at hb
    have hb' : (indepNeighborsCard G v : ℝ) + 1 ≤ b G := by
      unfold b; exact_mod_cast hb
    -- `deg v = n - 1`, so `L_s ≥ n - 1 ≥ |N(e)| - 1`
    have hdegv : Fintype.card α ≤ G.degree v + 1 := by
      rw [← card_neighborFinset_eq_degree]
      have : (univ : Finset α) ⊆ insert v (G.neighborFinset v) := by
        intro z _
        by_cases hz : z = v
        · simp [hz]
        · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr (huniv z hz))
      have := card_le_card this
      rw [card_univ] at this
      exact this.trans (card_insert_le _ _)
    have hmax := maxDegree_le_Ls G h
    have hdm : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    have hm : edgeNbhdCard G s(u, w) ≤ Fintype.card α := card_le_univ _
    have h1 : (edgeNbhdCard G s(u, w) : ℝ) ≤ (G.maxDegree : ℝ) + 1 := by
      exact_mod_cast hm.trans (hdegv.trans (by omega))
    linarith

end SimpleGraph
