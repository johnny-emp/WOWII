module

public import WOWII161.Conj179

@[expose] public section

/-!
# Written on the Wall II, Conjecture 426

> Let `G` be a connected graph on `n > 3` vertices and `M` the vertices of maximum degree.
> Then `i(G) ≤ n - γ(G[N(M)])`.

Here `i(G)` is the independent domination number, `N(M)` is the set of vertices adjacent to
some vertex of `M`, and `γ(G[N(M)])` is the domination number of the subgraph it induces.
The conjecture is listed as open ("O", Dec 8 2010) on the WOWII page (last update
7/23/2026). It is not in google-deepmind/formal-conjectures.

We prove `i(G) + γ(G[N(M)]) ≤ n` for **every** finite graph and **every** vertex set `M`.

**Proof.** Let `J` be a maximal independent subset of `M`, and extend it to a maximal
independent set `I` of `G`. Then `I` is an independent dominating set, so `i ≤ |I|`. Claim:
`N(M) ∖ I` dominates `G[N(M)]`. Take `u ∈ N(M) ∩ I` and a neighbour `m ∈ M` of `u`. Then
`m ∉ I`, so `m ∉ J`, so `m` has a neighbour in `J ⊆ M`. Hence `m ∈ N(M) ∖ I`, and it
dominates `u`. So `γ(G[N(M)]) ≤ |N(M) ∖ I| ≤ n - |I|`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The independent domination number: the least size of an independent dominating set. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsIndepSet (D : Set α) ∧ G.IsDominating (D : Set α) ∧ #D = n}

/-- `N(S)`: the vertices adjacent to at least one vertex of `S`. -/
def nbhdSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Finset α :=
  univ.filter fun u => ∃ m ∈ S, G.Adj m u

/-- The vertices of maximum degree. -/
def maxDegreeVerts (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  univ.filter fun v => G.degree v = G.maxDegree

/-- Among the independent sets containing `J`, one of largest size: it is maximal. -/
theorem exists_maximal_indep_superset (G : SimpleGraph α) [DecidableRel G.Adj] (P : Finset α)
    (J : Finset α) (hJP : J ⊆ P) (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
    ∃ I : Finset α, J ⊆ I ∧ I ⊆ P ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      ∀ z ∈ P, z ∉ I → ∃ y ∈ I, G.Adj z y := by
  classical
  set F : Finset (Finset α) :=
    P.powerset.filter fun I => J ⊆ I ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y with hF
  have hJF : J ∈ F := by simp only [hF, mem_filter, mem_powerset]; exact ⟨hJP, subset_refl _, hJ⟩
  obtain ⟨I, hIF, hImax⟩ := F.exists_max_image card ⟨J, hJF⟩
  simp only [hF, mem_filter, mem_powerset] at hIF
  obtain ⟨hIP, hJI, hI⟩ := hIF
  refine ⟨I, hJI, hIP, hI, ?_⟩
  intro z hzP hzI
  by_contra hno
  push Not at hno
  have hmem : insert z I ∈ F := by
    simp only [hF, mem_filter, mem_powerset]
    refine ⟨insert_subset hzP hIP, hJI.trans (subset_insert _ _), ?_⟩
    intro a ha c hc
    rw [mem_insert] at ha hc
    rcases ha with rfl | ha <;> rcases hc with rfl | hc
    · exact G.loopless.irrefl _
    · exact hno c hc
    · intro hac; exact hno a ha hac.symm
    · exact hI a ha c hc
  have := hImax _ hmem
  rw [card_insert_of_notMem hzI] at this
  omega

/-- `i(G) + γ(G[N(M)]) ≤ n` for every vertex set `M`. -/
theorem indepDominationNumber_add_dominationNumber_induce_le (G : SimpleGraph α)
    [DecidableRel G.Adj] (M : Finset α) :
    G.indepDominationNumber + (G.induce ((G.nbhdSet M : Finset α) : Set α)).dominationNumber
      ≤ Fintype.card α := by
  classical
  -- `J`: maximal independent in `M`; `I`: maximal independent in `G` containing `J`
  obtain ⟨J, -, hJM, hJ, hJmax⟩ :=
    exists_maximal_indep_superset G M ∅ (empty_subset _) (by simp)
  obtain ⟨I, hJI, -, hI, hImax⟩ := exists_maximal_indep_superset G univ J (subset_univ _) hJ
  have hi : G.indepDominationNumber ≤ #I := by
    apply Nat.sInf_le
    refine ⟨I, ?_, ?_, rfl⟩
    · intro x hx y hy hxy
      exact hI x hx y hy
    · intro x
      by_cases hx : x ∈ I
      · exact Or.inl hx
      · obtain ⟨y, hy, hxy⟩ := hImax x (mem_univ x) hx
        exact Or.inr ⟨y, hy, hxy⟩
  set N := G.nbhdSet M with hN
  set D : Finset ↥(N : Set α) := univ.filter fun u => u.1 ∉ I with hD
  have hDcard : #D ≤ Fintype.card α - #I := by
    have h1 : #D = #(D.map (Function.Embedding.subtype _)) := (card_map _).symm
    have h2 : D.map (Function.Embedding.subtype _) ⊆ univ \ I := by
      intro x hx
      simp only [hD, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coe_subtype] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      simp [hu]
    rw [h1]
    refine (card_le_card h2).trans ?_
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have hγ : (G.induce (N : Set α)).dominationNumber ≤ #D := by
    apply Nat.sInf_le
    refine ⟨D, ?_, rfl⟩
    intro u
    by_cases huI : u.1 ∈ I
    · right
      have hu : u.1 ∈ N := u.2
      simp only [hN, nbhdSet, mem_filter, mem_univ, true_and] at hu
      obtain ⟨m, hmM, hmu⟩ := hu
      have hmI : m ∉ I := fun hm => hI m hm u.1 huI hmu
      have hmJ : m ∉ J := fun hm => hmI (hJI hm)
      obtain ⟨j, hjJ, hmj⟩ := hJmax m hmM hmJ
      have hmN : m ∈ N := by
        simp only [hN, nbhdSet, mem_filter, mem_univ, true_and]
        exact ⟨j, hJM hjJ, hmj.symm⟩
      refine ⟨⟨m, hmN⟩, ?_, ?_⟩
      · simp [hD, hmI]
      · show G.Adj u.1 m
        exact hmu.symm
    · left
      simp [hD, huI]
  have hIle : #I ≤ Fintype.card α := card_le_univ I
  omega

/-- **WOWII Conjecture 426.** `i(G) ≤ n - γ(G[N(M)])`, where `M` is the set of maximum-degree
vertices. (No connectivity or size hypothesis is needed.) -/
theorem conjecture426 (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.indepDominationNumber ≤
      Fintype.card α - (G.induce ((G.nbhdSet G.maxDegreeVerts : Finset α) : Set α)).dominationNumber := by
  have := indepDominationNumber_add_dominationNumber_induce_le G G.maxDegreeVerts
  omega

end SimpleGraph
