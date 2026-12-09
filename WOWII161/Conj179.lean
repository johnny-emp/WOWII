module

public import WOWII161.Conj161

@[expose] public section

/-!
# Written on the Wall II, Conjecture 179

> If `G` is a simple connected graph on at least 2 vertices, then
> `L_s(G) + b(G) ≥ Δ(G) + domination(G) + maximum of λ(v)`.

Here `b(G)` is the order of a largest induced bipartite subgraph, `domination(G) = γ(G)`
is the domination number, and `λ(v)` is the local independence of `v`. The conjecture is
listed as open ("O", Aug 8 2005) on the WOWII page (last update 7/23/2026). It is not in
google-deepmind/formal-conjectures.

**Proof.**
* `L_s ≥ Δ`: take a spanning tree that contains the star at a vertex of maximum degree.
* Fix `v` with `λ(v)` maximum, let `I ⊆ N(v)` be independent with `|I| = λ(v)`, and let `J`
  be a largest independent subset of `R = V ∖ N[v]`.
* `I ∪ {v} ∪ J` induces a bipartite graph with parts `I` and `{v} ∪ J`, so
  `b ≥ λ(v) + 1 + |J|`.
* `{v} ∪ J` dominates `G`, because `J` is maximal independent in `R`. So `γ ≤ 1 + |J|`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Size of a largest induced bipartite subgraph (as in formal-conjectures). -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` as a real number (as in formal-conjectures). -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- Dominating sets and the domination number (as in formal-conjectures). -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
structure IsNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number (as in formal-conjectures). -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

omit [Fintype α] in
theorem induce_isBipartite_of_coloring (G : SimpleGraph α) (s : Finset α) (c : α → Fin 2)
    (hc : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) : (G.induce (s : Set α)).IsBipartite :=
  ⟨Coloring.mk (fun v => c v) fun {u v} huv => hc u u.prop v v.prop huv⟩

/-- `Δ(G) ≤ L_s(G)`. -/
theorem maxDegree_le_Ls [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) : (G.maxDegree : ℝ) ≤ Ls G := by
  classical
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  obtain ⟨T, hTG, hT, hdeg⟩ := exists_isTree_degree_eq G h u
  have hdeg := @hdeg (Classical.decRel _)
  have := hT.degree_le_leafCount u
  calc (G.maxDegree : ℝ) ≤ (leafCount T : ℝ) := by
        rw [hu]; exact_mod_cast hdeg.trans this
    _ ≤ Ls G := leafCount_le_Ls G T hTG hT

/-- The key bound: `γ(G) + λ(v) ≤ b(G)` for every vertex `v`. -/
theorem dominationNumber_add_indepNeighborsCard_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) :
    G.dominationNumber + indepNeighborsCard G v ≤ G.largestInducedBipartiteSubgraphSize := by
  classical
  -- `I`: an independent set of size `λ(v)` inside `N(v)`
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
  -- `R = V \ N[v]` and a largest independent subset `J` of it
  set R : Finset α := univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w with hR
  set F : Finset (Finset α) := R.powerset.filter fun J => ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y
    with hF
  have hFne : F.Nonempty := ⟨∅, by simp [hF]⟩
  obtain ⟨J, hJF, hJmax⟩ := F.exists_max_image card hFne
  simp only [hF, mem_filter, mem_powerset] at hJF
  obtain ⟨hJR, hJind⟩ := hJF
  have hJmem : ∀ x ∈ J, x ≠ v ∧ ¬ G.Adj v x := by
    intro x hx
    have := hJR hx
    simpa [hR] using this
  -- `{v} ∪ J` dominates
  have hdom : G.IsDominating ((insert v J : Finset α) : Set α) := by
    intro x
    by_cases hxv : x = v
    · left; simp [hxv]
    by_cases hvx : G.Adj v x
    · right; exact ⟨v, by simp, hvx.symm⟩
    by_cases hxJ : x ∈ J
    · left; simp [hxJ]
    right
    by_contra hno
    push Not at hno
    -- `insert x J` is a larger independent subset of `R`
    have hmem : insert x J ∈ F := by
      simp only [hF, mem_filter, mem_powerset]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [mem_insert] at hy
        rcases hy with rfl | hy
        · simp [hR, hxv, hvx]
        · exact hJR hy
      · intro a ha c hc
        rw [mem_insert] at ha hc
        rcases ha with rfl | ha <;> rcases hc with rfl | hc
        · exact G.loopless.irrefl _
        · exact hno c (by simp [hc])
        · intro hac; exact hno a (by simp [ha]) hac.symm
        · exact hJind a ha c hc
    have := hJmax _ hmem
    rw [card_insert_of_notMem hxJ] at this
    omega
  have hγ : G.dominationNumber ≤ #J + 1 := by
    have : G.dominationNumber ≤ #(insert v J) :=
      Nat.sInf_le ⟨insert v J, hdom, rfl⟩
    exact this.trans (card_insert_le _ _)
  -- the bipartite set `I ∪ {v} ∪ J`
  have hvJ : v ∉ J := fun h => (hJmem v h).1 rfl
  have hvI : v ∉ I := fun h => G.loopless.irrefl v (hIN v h)
  have hIJ : Disjoint I J := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxI hxJ
    exact (hJmem x hxJ).2 (hIN x hxI)
  have hdisj : Disjoint I (insert v J) := by
    exact Finset.disjoint_insert_right.mpr ⟨hvI, hIJ⟩
  have hbip : (G.induce ((I ∪ insert v J : Finset α) : Set α)).IsBipartite := by
    apply induce_isBipartite_of_coloring G _ (fun x => if x ∈ I then 0 else 1)
    intro x hx y hy hxy
    simp only [mem_union, mem_insert] at hx hy
    by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
    · exact absurd hxy (hIind x hxI y hyI)
    · simp [hxI, hyI]
    · simp [hxI, hyI]
    · exfalso
      have hx' : x = v ∨ x ∈ J := by tauto
      have hy' : y = v ∨ y ∈ J := by tauto
      rcases hx' with rfl | hx' <;> rcases hy' with rfl | hy'
      · exact G.loopless.irrefl _ hxy
      · exact (hJmem y hy').2 hxy
      · exact (hJmem x hx').2 hxy.symm
      · exact hJind x hx' y hy' hxy
  have hb : #(I ∪ insert v J) ≤ G.largestInducedBipartiteSubgraphSize := by
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · exact ⟨_, hbip, rfl⟩
  rw [card_union_of_disjoint hdisj, card_insert_of_notMem hvJ] at hb
  omega

/-- **WOWII Conjecture 179.** For a connected graph `G` on at least two vertices,
`L_s(G) + b(G) ≥ Δ(G) + γ(G) + max_v λ(v)`. -/
theorem conjecture179 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) :
    (G.maxDegree : ℝ) + (G.dominationNumber : ℝ) +
        (((univ.image (indepNeighborsCard G)).max' (by simp) : ℕ) : ℝ) ≤ Ls G + b G := by
  classical
  obtain ⟨v, -, hv⟩ := mem_image.mp ((univ.image (indepNeighborsCard G)).max'_mem (by simp))
  rw [← hv]
  have h1 := maxDegree_le_Ls G h
  have h2 := dominationNumber_add_indepNeighborsCard_le G v
  have h2' : (G.dominationNumber : ℝ) + (indepNeighborsCard G v : ℝ) ≤ b G := by
    unfold b; exact_mod_cast h2
  linarith

end SimpleGraph
