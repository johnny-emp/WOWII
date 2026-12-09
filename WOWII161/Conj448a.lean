module

public import WOWII161.Conj449

@[expose] public section

/-!
# Written on the Wall II, Conjecture 448a

> Let `G` be a connected graph on `n > 3` vertices. Then
> `α₂(G) ≤ |H_{n/2}| + |E(G[V - H_{n/2}])| + p(G)`, where `H_{n/2}` is the set of vertices of
> degree greater than `n/2` in `G`.

Here `p(G)` is the path covering number. The definitions `IsPathCover` and
`pathCoverNumber` are copied word for word from google-deepmind/formal-conjectures
(`FormalConjecturesForMathlib`, Apache-2.0).

The conjecture is listed as open (Jan 2012) on the WOWII list (updated December 2, 2026).
We prove it for **every** finite graph.

**Proof.** Write `H = H_{n/2}`, `L = V ∖ H`, `e = |E(G[L])|` and `p = p(G)`.

* *Counting lemma.* For any vertex set `X` with complement `Y`, `|X| ≤ |E(G[X])| + p + |Y|`.
  The paths of a minimum path cover have `n - p` edges in total. Those with both ends in
  `X` are distinct edges of `G[X]`. Every other one has an end in `Y`, and each vertex lies on
  at most two edges of its path. So `n - p ≤ |E(G[X])| + 2|Y|`.
* Let `D` be 2-independent. If `D` misses `H`, then `|D| ≤ |L| ≤ e + p + |H|`.
* Otherwise take `x ∈ D ∩ H`. It has at most one neighbour in `D`, so `|D| ≤ n + 1 - deg x`,
  and `2 deg x > n` gives `2|D| ≤ n + 1`. The counting lemma gives `n ≤ 2|H| + e + p`, and
  `e + p ≥ 1`, so `2|D| ≤ 2(|H| + e + p)`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-! ### Counting along one path -/

theorem list_length_le_countP {β : Type*} (l : List β) (p q : β → Bool) :
    l.length ≤ l.countP (fun d => p d && q d) + l.countP (fun d => !p d) +
      l.countP (fun d => !q d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_eq_card_filter {l : List α} (hl : l.Nodup) (p : α → Prop) [DecidablePred p] :
    l.countP (fun x => decide (p x)) = #(l.toFinset.filter p) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext x
  simp

theorem mem_support_of_mem_of_mem_edges {G : SimpleGraph α} {a b : α} (q : G.Walk a b)
    {e : Sym2 α} (he : e ∈ q.edges) {v : α} (hv : v ∈ e) : v ∈ q.support := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact q.fst_mem_support_of_mem_edges he
    · exact q.snd_mem_support_of_mem_edges he

/-- Along a path, `length ≤ #(edges inside X) + 2 · #(vertices outside X)`. -/
theorem IsPath.length_le (G : SimpleGraph α) (X : Finset α) {a b : α} (q : G.Walk a b)
    (hq : q.IsPath) :
    q.length ≤ #(q.edges.toFinset.filter fun e => ∀ v ∈ e, v ∈ X) +
      2 * #(q.support.toFinset.filter (· ∉ X)) := by
  have hsup := hq.support_nodup
  have h0 := list_length_le_countP q.darts (fun d => decide (d.fst ∈ X))
    (fun d => decide (d.snd ∈ X))
  rw [Walk.length_darts] at h0
  -- darts with both ends in `X`
  have h1 : q.darts.countP (fun d => decide (d.fst ∈ X) && decide (d.snd ∈ X)) ≤
      #(q.edges.toFinset.filter fun e => ∀ v ∈ e, v ∈ X) := by
    set F := q.darts.filter (fun d => decide (d.fst ∈ X) && decide (d.snd ∈ X))
    have hF : (F.map Dart.edge).Nodup :=
      ((List.filter_sublist).map Dart.edge).nodup hq.isTrail.edges_nodup
    rw [List.countP_eq_length_filter, ← List.length_map (f := Dart.edge),
      ← List.toFinset_card_of_nodup hF]
    apply card_le_card
    intro e he
    simp only [List.mem_toFinset, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    simp only [F, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hd
    simp only [mem_filter, List.mem_toFinset]
    refine ⟨List.mem_map_of_mem hd.1, ?_⟩
    intro v hv
    rw [Dart.edge, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hd.2.1
    · exact hd.2.2
  -- darts leaving from outside `X`
  have h2 : q.darts.countP (fun d => !decide (d.fst ∈ X)) ≤
      #(q.support.toFinset.filter (· ∉ X)) := by
    have : q.darts.countP (fun d => !decide (d.fst ∈ X)) =
        (q.darts.map (·.fst)).countP (fun x => decide (x ∉ X)) := by
      rw [List.countP_map]; rfl
    rw [this, Walk.map_fst_darts, ← countP_eq_card_filter hsup]
    exact (List.dropLast_sublist _).countP_le
  have h3 : q.darts.countP (fun d => !decide (d.snd ∈ X)) ≤
      #(q.support.toFinset.filter (· ∉ X)) := by
    have : q.darts.countP (fun d => !decide (d.snd ∈ X)) =
        (q.darts.map (·.snd)).countP (fun x => decide (x ∉ X)) := by
      rw [List.countP_map]; rfl
    rw [this, Walk.map_snd_darts, ← countP_eq_card_filter hsup]
    exact (List.tail_sublist _).countP_le
  omega

/-! ### The counting lemma -/

/-- For a path cover `P` and any vertex set `X`, `|X| ≤ |E(G[X])| + |P| + |V ∖ X|`. -/
theorem card_le_of_isPathCover (G : SimpleGraph α) [DecidableRel G.Adj]
    (P : Finset (Finset α)) (hP : G.IsPathCover P) (X : Finset α) :
    #X ≤ G.inducedEdgeCard X + #P + #(univ \ X) := by
  obtain ⟨hdisj, hcov, hpath⟩ := hP
  let E : Finset α → Finset (Sym2 α) := fun s =>
    G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X ∧ v ∈ s
  -- one path at a time
  have hper : ∀ s ∈ P, #s ≤ 1 + #(E s) + 2 * #(s.filter (· ∉ X)) := by
    intro s hs
    obtain ⟨u, v, q, hq, rfl⟩ := hpath s hs
    have hl := IsPath.length_le G X q hq
    have hcard : #q.support.toFinset = q.length + 1 := by
      rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support]
    have hsub : (q.edges.toFinset.filter fun e => ∀ v ∈ e, v ∈ X) ⊆ E q.support.toFinset := by
      intro e he
      simp only [mem_filter, List.mem_toFinset] at he
      simp only [E, mem_filter, mem_edgeFinset, List.mem_toFinset]
      exact ⟨q.edges_subset_edgeSet he.1, fun w hw =>
        ⟨he.2 w hw, mem_support_of_mem_of_mem_edges q he.1 hw⟩⟩
    have := card_le_card hsub
    omega
  -- summing over the paths
  have hPd : (P : Set (Finset α)).PairwiseDisjoint id := fun s1 h1 s2 h2 hne =>
    hdisj s1 h1 s2 h2 hne
  have hunion : P.biUnion id = univ := eq_univ_of_forall fun x => hcov (mem_univ x)
  have hn : ∑ s ∈ P, #s = Fintype.card α := by
    have := card_biUnion hPd
    rw [hunion, card_univ] at this
    simpa using this.symm
  have hY : ∑ s ∈ P, #(s.filter (· ∉ X)) = #(univ \ X) := by
    have hd : (P : Set (Finset α)).PairwiseDisjoint fun s => s.filter (· ∉ X) :=
      fun s1 h1 s2 h2 hne => disjoint_filter_filter (hdisj s1 h1 s2 h2 hne)
    rw [← card_biUnion hd]
    congr 1
    ext x
    simp only [mem_biUnion, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨s, -, -, hx⟩; exact hx
    · intro hx
      have : x ∈ P.biUnion id := hcov (mem_univ x)
      obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp this
      exact ⟨s, hs, hxs, hx⟩
  have hE : ∑ s ∈ P, #(E s) ≤ G.inducedEdgeCard X := by
    have hd : (P : Set (Finset α)).PairwiseDisjoint E := by
      intro s1 h1 s2 h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      simp only [E, mem_filter] at he1 he2
      induction e using Sym2.ind with
      | _ x y =>
        exact Finset.disjoint_left.mp (hdisj s1 h1 s2 h2 hne) (he1.2 x (Sym2.mem_mk_left x y)).2
          (he2.2 x (Sym2.mem_mk_left x y)).2
    rw [← card_biUnion hd]
    apply card_le_card
    intro e he
    simp only [mem_biUnion, E, mem_filter] at he
    obtain ⟨s, -, he1, he2⟩ := he
    exact mem_filter.mpr ⟨he1, fun v hv => (he2 v hv).1⟩
  have hsum : ∑ s ∈ P, #s ≤ ∑ s ∈ P, (1 + #(E s) + 2 * #(s.filter (· ∉ X))) :=
    sum_le_sum hper
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hY, hn] at hsum
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  have hX : #X + #(univ \ X) = Fintype.card α := by
    rw [card_sdiff_of_subset (subset_univ X), card_univ]
    have := card_le_univ X
    omega
  unfold inducedEdgeCard at hE ⊢
  omega

/-- Single vertices form a path cover, so `p(G)` is attained. -/
theorem exists_isPathCover_card (G : SimpleGraph α) :
    ∃ P : Finset (Finset α), #P = G.pathCoverNumber ∧ G.IsPathCover P := by
  have h := Nat.sInf_mem (s := { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }) ?_
  · exact h
  refine ⟨_, univ.image fun v => ({v} : Finset α), rfl, ?_, ?_, ?_⟩
  · intro s1 h1 s2 h2 hne
    simp only [mem_image, mem_univ, true_and] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    rw [disjoint_singleton]
    rintro rfl
    exact hne rfl
  · intro v _
    simp only [mem_biUnion, mem_image, mem_univ, true_and, id]
    exact ⟨{v}, ⟨v, rfl⟩, mem_singleton_self v⟩
  · intro s hs
    simp only [mem_image, mem_univ, true_and] at hs
    obtain ⟨a, rfl⟩ := hs
    exact ⟨a, a, Walk.nil, Walk.IsPath.nil, by simp⟩

/-- **WOWII Conjecture 448a**, for every finite graph:
`α₂(G) ≤ |H| + |E(G[V ∖ H])| + p(G)` with `H` the vertices of degree greater than `n/2`. -/
theorem conjecture448a (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.twoIndepNum ≤ #(univ.filter fun v => (Fintype.card α : ℚ) / 2 < G.degree v) +
      G.inducedEdgeCard (univ \ univ.filter fun v => (Fintype.card α : ℚ) / 2 < G.degree v) +
      G.pathCoverNumber := by
  set H := univ.filter fun v => (Fintype.card α : ℚ) / 2 < G.degree v with hH
  set e := G.inducedEdgeCard (univ \ H)
  obtain ⟨P, hPc, hP⟩ := G.exists_isPathCover_card
  have key := card_le_of_isPathCover G P hP (univ \ H)
  rw [hPc, sdiff_sdiff_right_self, univ_inter] at key
  have hnH : #(univ \ H) + #H = Fintype.card α := by
    rw [card_sdiff_of_subset (subset_univ H), card_univ]
    have := card_le_univ H
    omega
  apply csSup_le
  · exact ⟨0, ∅, by simp [IsTwoIndep], rfl⟩
  rintro m ⟨D, hD, rfl⟩
  by_cases hDH : ∃ x ∈ D, x ∈ H
  · obtain ⟨x, hxD, hxH⟩ := hDH
    have hdeg : (Fintype.card α : ℚ) / 2 < G.degree x := by
      rw [hH, mem_filter] at hxH; exact hxH.2
    have hdeg' : Fintype.card α < 2 * G.degree x := by
      have : (Fintype.card α : ℚ) < 2 * G.degree x := by linarith
      exact_mod_cast this
    -- `|D| ≤ n + 1 - deg x`
    have hsplit : G.degree x ≤ #(D.filter (G.Adj x)) + #(univ \ D) := by
      rw [← card_neighborFinset_eq_degree]
      calc #(G.neighborFinset x)
          ≤ #((G.neighborFinset x).filter (· ∈ D)) + #((G.neighborFinset x).filter (· ∉ D)) :=
            (card_filter_add_card_filter_not _).ge
        _ ≤ #(D.filter (G.Adj x)) + #(univ \ D) := by
            gcongr
            · intro y hy; simp only [mem_filter, mem_neighborFinset] at hy ⊢; exact ⟨hy.2, hy.1⟩
            · intro y hy; simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hy ⊢; exact hy.2
    have h1 := hD x hxD
    have hDc : #(univ \ D) + #D = Fintype.card α := by
      rw [card_sdiff_of_subset (subset_univ D), card_univ]
      have := card_le_univ D
      omega
    have hp1 : 1 ≤ G.pathCoverNumber := by
      rw [← hPc]
      apply card_pos.mpr
      obtain ⟨s, hs, -⟩ := mem_biUnion.mp (hP.2.1 (mem_univ x))
      exact ⟨s, hs⟩
    omega
  · push Not at hDH
    have hsub : D ⊆ univ \ H := fun x hx => mem_sdiff.mpr ⟨mem_univ x, hDH x hx⟩
    have := card_le_card hsub
    omega

end SimpleGraph
