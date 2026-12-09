module

public import WOWII161.Conj426

@[expose] public section

/-!
# Written on the Wall II, Conjecture 423

> Let `G` be a connected graph on `n > 3` vertices, `M` its set of maximum degree vertices
> and `A` its set of minimum degree vertices. Then
> `i(G) ≤ |E(G[M])| + α(G[N[A]]) * α(G[V - A])`.

Listed as open ("O", Dec 8 2010) on the WOWII page (last update 7/23/2026); not in
google-deepmind/formal-conjectures. We prove it for every connected graph on `n ≥ 2`
vertices.

**Proof.** Write `a = α(G[N[A]])` and `b = α(G[V - A])`, and let `I` be a maximal independent
set, chosen below; `i ≤ |I|`.
* `G` regular: `M = V`, and `i ≤ n - 1 ≤ |E(G)|`.
* `a, b ≥ 2`: `|I| = |I ∩ A| + |I ∖ A| ≤ a + b ≤ ab`.
* Otherwise some `w ∈ N(A) ∖ A` exists (connectivity). Take `I ∋ w`.
  - If `a = 1`, then `N[A]` is a clique, so `I ∩ N[A] = {w}` and `I ⊆ V - A`: `|I| ≤ b`.
  - If `b = 1`, then `V - A` is a clique, so `I ∖ A = {w}` and `I ⊆ N[A]`: `|I| ≤ a`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `|E(G[S])|`: the number of edges with both ends in `S`. -/
def inducedEdgeCard (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : ℕ :=
  #(G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S)

/-- `α(G[S])`: the independence number of the subgraph induced by `S`. -/
noncomputable def indepNumOn (G : SimpleGraph α) (S : Finset α) : ℕ :=
  (G.induce (S : Set α)).indepNum

/-- The vertices of minimum degree. -/
def minDegreeVerts (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  univ.filter fun v => G.degree v = G.minDegree

/-- `N[S]`: `S` together with its neighbours. -/
def closedNbhdSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Finset α :=
  univ.filter fun u => u ∈ S ∨ ∃ m ∈ S, G.Adj m u

/-- An independent set of `G` inside `S` is no larger than `α(G[S])`. -/
theorem card_le_indepNumOn (G : SimpleGraph α) (S s : Finset α) (hs : s ⊆ S)
    (hind : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) : #s ≤ G.indepNumOn S := by
  classical
  let t : Finset ↥(S : Set α) := s.subtype (· ∈ (S : Set α))
  have ht : #t = #s := by
    rw [card_subtype, filter_true_of_mem]
    intro x hx
    exact hs hx
  rw [← ht]
  apply IsIndepSet.card_le_indepNum
  intro x hx y hy hxy hadj
  simp only [t, mem_coe, mem_subtype] at hx hy
  exact hind x.1 hx y.1 hy hadj

/-- If `α(G[S]) ≤ 1`, distinct vertices of `S` are adjacent. -/
theorem adj_of_indepNumOn_le_one (G : SimpleGraph α) (S : Finset α)
    (h : G.indepNumOn S ≤ 1) {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    G.Adj x y := by
  by_contra hadj
  have := card_le_indepNumOn G S {x, y} (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by
      intro a ha c hc
      simp only [mem_insert, mem_singleton] at ha hc
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exact G.loopless.irrefl _
      · exact hadj
      · exact fun h => hadj h.symm
      · exact G.loopless.irrefl _)
  rw [card_pair hxy] at this
  omega

/-- A maximal independent set is an independent dominating set, so `i(G) ≤ |I|`. -/
theorem indepDominationNumber_le_of_maximal (G : SimpleGraph α) [DecidableRel G.Adj]
    (I : Finset α) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hmax : ∀ z ∈ (univ : Finset α), z ∉ I → ∃ y ∈ I, G.Adj z y) :
    G.indepDominationNumber ≤ #I := by
  apply Nat.sInf_le
  refine ⟨I, fun x hx y hy _ => hI x hx y hy, ?_, rfl⟩
  intro x
  by_cases hx : x ∈ I
  · exact Or.inl hx
  · obtain ⟨y, hy, hxy⟩ := hmax x (mem_univ x) hx
    exact Or.inr ⟨y, hy, hxy⟩

/-- **WOWII Conjecture 423.** -/
theorem conjecture423 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) :
    G.indepDominationNumber ≤ G.inducedEdgeCard G.maxDegreeVerts +
      G.indepNumOn (G.closedNbhdSet G.minDegreeVerts) *
        G.indepNumOn (univ \ G.minDegreeVerts) := by
  classical
  set A := G.minDegreeVerts with hA
  set NA := G.closedNbhdSet A with hNA
  set a := G.indepNumOn NA
  set b := G.indepNumOn (univ \ A)
  have hANA : A ⊆ NA := by
    intro x hx; simp [hNA, closedNbhdSet, hx]
  by_cases hreg : A = univ
  · -- regular: `M = V` and `i ≤ n - 1 ≤ |E|`
    obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    have hM : G.maxDegreeVerts = univ := by
      apply eq_univ_of_forall
      intro v
      have hv : v ∈ A := hreg ▸ mem_univ v
      have hu' : u ∈ A := hreg ▸ mem_univ u
      simp only [hA, minDegreeVerts, mem_filter, mem_univ, true_and] at hv hu'
      simp only [maxDegreeVerts, mem_filter, mem_univ, true_and]
      rw [hv, ← hu', hu]
    have hE : G.inducedEdgeCard G.maxDegreeVerts = #G.edgeFinset := by
      rw [hM, inducedEdgeCard, filter_true_of_mem]
      intro e _ v _; exact mem_univ v
    obtain ⟨I, -, -, hI, hImax⟩ :=
      exists_maximal_indep_superset G univ ∅ (empty_subset _) (by simp)
    have hi := indepDominationNumber_le_of_maximal G I hI hImax
    -- `I ≠ univ`, since `G` has an edge
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    obtain ⟨d, -, -, -⟩ := (h.preconnected x y).some.exists_boundary_dart {x} rfl
      (by simpa using hxy.symm)
    have hIne : #I < Fintype.card α := by
      rw [← card_univ]
      apply card_lt_card
      refine ⟨subset_univ _, fun hsub => ?_⟩
      exact hI d.fst (hsub (mem_univ _)) d.snd (hsub (mem_univ _)) d.adj
    have hcard := h.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hcard
    rw [hE]
    omega
  -- non-regular: a vertex `w ∈ N(A) ∖ A`
  have hAne : A.Nonempty := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    exact ⟨v, by simp [hA, minDegreeVerts, hv]⟩
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨z, hz⟩ : ∃ z, z ∉ A := by
    by_contra hno; push Not at hno; exact hreg (eq_univ_of_forall hno)
  obtain ⟨d, -, hd1, hd2⟩ := (h.preconnected a0 z).some.exists_boundary_dart
    (A : Set α) ha0 hz
  set w := d.snd
  have hwA : w ∉ A := hd2
  have hwNA : w ∈ NA := by
    simp only [hNA, closedNbhdSet, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨d.fst, hd1, d.adj⟩
  have hwb : 1 ≤ b := by
    have := card_le_indepNumOn G (univ \ A) {w} (by simp [hwA]) (by simp)
    simpa using this
  have hwa : 1 ≤ a := by
    have := card_le_indepNumOn G NA {w} (by simp [hwNA]) (by simp)
    simpa using this
  obtain ⟨I, hwI, -, hI, hImax⟩ :=
    exists_maximal_indep_superset G univ {w} (subset_univ _) (by simp)
  have hwI' : w ∈ I := hwI (mem_singleton_self w)
  have hi := indepDominationNumber_le_of_maximal G I hI hImax
  have hIA : #(I.filter (· ∈ A)) ≤ a :=
    card_le_indepNumOn G NA _ (fun x hx => hANA (mem_filter.mp hx).2)
      (fun x hx y hy => hI x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  have hInA : #(I.filter (· ∉ A)) ≤ b :=
    card_le_indepNumOn G (univ \ A) _ (fun x hx => by simp [(mem_filter.mp hx).2])
      (fun x hx y hy => hI x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  have hsplit : #I = #(I.filter (· ∈ A)) + #(I.filter (· ∉ A)) :=
    (card_filter_add_card_filter_not (· ∈ A)).symm
  have key : #I ≤ a * b := by
    rcases Nat.lt_or_ge a 2 with ha | ha
    · -- `N[A]` is a clique: `I ∩ A = ∅`
      have hempty : I.filter (· ∈ A) = ∅ := by
        apply filter_false_of_mem
        intro x hx hxA
        have hxw : x ≠ w := fun e => hwA (e ▸ hxA)
        exact hI x hx w hwI' (adj_of_indepNumOn_le_one G NA (by omega) (hANA hxA) hwNA hxw)
      rw [hempty, card_empty] at hsplit
      calc #I ≤ b := by omega
        _ ≤ a * b := Nat.le_mul_of_pos_left b (by omega)
    rcases Nat.lt_or_ge b 2 with hb | hb
    · -- `V - A` is a clique: `I ∖ A = {w}`
      have hsub : I ⊆ NA := by
        intro x hx
        by_cases hxA : x ∈ A
        · exact hANA hxA
        by_cases hxw : x = w
        · rw [hxw]; exact hwNA
        exfalso
        exact hI x hx w hwI' (adj_of_indepNumOn_le_one G (univ \ A) (by omega)
          (by simp [hxA]) (by simp [hwA]) hxw)
      have := card_le_indepNumOn G NA I hsub hI
      calc #I ≤ a := this
        _ ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
    · -- `a + b ≤ a * b`
      have : a + b ≤ a * b := by nlinarith
      omega
  omega

end SimpleGraph
