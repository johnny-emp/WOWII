module

public import WOWII161.Conj161

@[expose] public section

/-!
# Written on the Wall II, Conjecture 162

> If `G` is a simple connected graph, then `L_s(G) ≥ freq of minimum of λ(v) * FLOOR[1/δ(G)]`.

Here `λ(v)` is the local independence of `v`, "freq of minimum of λ(v)" is the number of
vertices where `λ` takes its minimum value, and `δ(G)` is the minimum degree. The
conjecture is listed as open ("O", Aug 8 2005) on the WOWII page (last update 7/23/2026).
It is not in google-deepmind/formal-conjectures.

**Proof.** If `δ ≥ 2` the right side is `0`. If `δ = 1`, then `λ ≥ 1` everywhere and the
leaf has `λ = 1`, so the right side counts the vertices `S` with `λ = 1`: the simplicial
vertices, whose neighbourhoods are cliques. For `n = 2` the claim is direct. For `n ≥ 3`,
every simplicial vertex `s` has a non-simplicial neighbour `f(s)`. Keep the edges of `G`
between non-simplicial vertices, plus the edges `s – f(s)`. This graph `G'` is still
connected, because a walk in `G` can be rerouted around simplicial vertices. In a
spanning tree of `G'`, every `s ∈ S` has degree `1`, so `|S| ≤ L_s(G)`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem Ls_nonneg [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    0 ≤ Ls G := by
  classical
  obtain ⟨T, hTG, hT⟩ := h.exists_isTree_le
  exact (Nat.cast_nonneg _).trans (leafCount_le_Ls G T hTG hT)

/-- `indepNum` of a graph on a finite type is at most the number of vertices. -/
theorem indepNum_le_card {β : Type*} [Fintype β] (H : SimpleGraph β) :
    H.indepNum ≤ Fintype.card β := by
  classical
  obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact card_le_univ s

theorem one_le_indepNeighborsCard (G : SimpleGraph α) {v w : α} (hvw : G.Adj v w) :
    1 ≤ indepNeighborsCard G v := by
  classical
  have : (G.induce (G.neighborSet v)).IsIndepSet
      (({⟨w, hvw⟩} : Finset (G.neighborSet v)) : Set (G.neighborSet v)) := by
    simp [IsIndepSet]
  have := this.card_le_indepNum
  simpa [indepNeighborsCard] using this

theorem indepNeighborsCard_le_degree (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    indepNeighborsCard G v ≤ G.degree v := by
  classical
  unfold indepNeighborsCard
  refine (indepNum_le_card _).trans (le_of_eq ?_)
  rw [← card_neighborSet_eq_degree]

/-- If `λ(v) ≤ 1` then the neighbours of `v` are pairwise adjacent. -/
theorem adj_of_indepNeighborsCard_le_one (G : SimpleGraph α) {v a b : α}
    (hv : indepNeighborsCard G v ≤ 1) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    G.Adj a b := by
  classical
  by_contra hn
  have hI : (G.induce (G.neighborSet v)).IsIndepSet
      (({⟨a, ha⟩, ⟨b, hb⟩} : Finset (G.neighborSet v)) : Set (G.neighborSet v)) := by
    intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · simpa using hn
    · simpa [adj_comm] using hn
    · exact absurd rfl hxy
  have := hI.card_le_indepNum
  rw [card_pair (fun e => hab (congrArg Subtype.val e))] at this
  unfold indepNeighborsCard at hv
  omega

/-- The core: with `S` the vertices of local independence `1`, a connected graph on at least
three vertices with a leaf has a spanning tree in which every vertex of `S` is a leaf. -/
theorem card_simplicial_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h3 : 3 ≤ Fintype.card α) {x : α} (hx : G.degree x = 1) :
    (#(univ.filter fun v => indepNeighborsCard G v = 1) : ℝ) ≤ Ls G := by
  classical
  set S : Finset α := univ.filter fun v => indepNeighborsCard G v = 1 with hSdef
  have hSmem : ∀ v, v ∈ S ↔ indepNeighborsCard G v = 1 := by simp [hSdef]
  -- simplicial: neighbours pairwise adjacent
  have hsimp : ∀ s ∈ S, ∀ a b, G.Adj s a → G.Adj s b → a ≠ b → G.Adj a b := by
    intro s hs a b ha hb hab
    exact adj_of_indepNeighborsCard_le_one G ((hSmem s).mp hs).le ha hb hab
  -- every simplicial vertex has a non-simplicial neighbour
  have hout : ∀ s ∈ S, ∃ y, G.Adj s y ∧ y ∉ S := by
    intro s hs
    by_contra hno
    push Not at hno
    -- the closed neighbourhood of `s` is everything
    have hall : ∀ z, z = s ∨ G.Adj s z := by
      intro z
      by_contra hz
      push Not at hz
      obtain ⟨d, -, hd1, hd2⟩ := (h.preconnected s z).some.exists_boundary_dart
        {w | w = s ∨ G.Adj s w} (Or.inl rfl) (by simpa using hz)
      simp only [Set.mem_ofPred_eq, not_or] at hd1 hd2
      rcases hd1 with hd1 | hd1
      · exact hd2.2 (hd1 ▸ d.adj)
      · have ht : d.fst ∈ S := hno _ hd1
        have hne : s ≠ d.snd := fun e => hd2.1 e.symm
        exact hd2.2 (hsimp _ ht s d.snd hd1.symm d.adj hne)
    obtain ⟨y, hy⟩ : ∃ y, G.neighborFinset x = {y} := by
      rw [← card_neighborFinset_eq_degree] at hx
      exact card_eq_one.mp hx
    have hxy : G.Adj x y := by
      rw [← mem_neighborFinset, hy]; exact mem_singleton_self y
    have honly : ∀ z, G.Adj x z → z = y := by
      intro z hz
      rw [← mem_neighborFinset, hy] at hz
      exact mem_singleton.mp hz
    rcases hall x with rfl | hsx
    · -- `x = s`: then every vertex is `x` or `y`
      have : (univ : Finset α) ⊆ {x, y} := by
        intro z _
        rcases hall z with rfl | hz
        · simp
        · simp [honly z hz]
      have := card_le_card this
      rw [card_univ] at this
      have := card_le_two (a := x) (b := y)
      omega
    · -- `x ≠ s`, `x ~ s`; a third vertex `z` is a neighbour of `s`, hence of `x`
      have hys : y = s := (honly s hsx.symm).symm
      obtain ⟨z, hzx, hzs⟩ : ∃ z, z ≠ x ∧ z ≠ s := by
        by_contra hc
        push Not at hc
        have : (univ : Finset α) ⊆ {x, s} := by
          intro z _
          by_cases hzx : z = x
          · simp [hzx]
          · simp [hc z hzx]
        have := card_le_card this
        rw [card_univ] at this
        have := card_le_two (a := x) (b := s)
        omega
      have hsz : G.Adj s z := (hall z).resolve_left hzs
      have : G.Adj x z := hsimp s hs x z hsx hsz (Ne.symm hzx)
      exact hzs (hys ▸ honly z this)
  -- the choice function
  let f : α → α := fun s => if hs : s ∈ S then (hout s hs).choose else s
  have hf : ∀ s ∈ S, G.Adj s (f s) ∧ f s ∉ S := by
    intro s hs
    simp only [f, hs, dite_true]
    exact (hout s hs).choose_spec
  -- the graph `G'`
  let G' : SimpleGraph α :=
    { Adj := fun a b => G.Adj a b ∧
        ((a ∉ S ∧ b ∉ S) ∨ (a ∈ S ∧ b = f a) ∨ (b ∈ S ∧ a = f b))
      symm := ⟨by
        intro a b ⟨hab, hc⟩
        refine ⟨hab.symm, ?_⟩
        rcases hc with h1 | h1 | h1
        · exact Or.inl ⟨h1.2, h1.1⟩
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h1)⟩
      loopless := ⟨fun a ha => G.loopless.irrefl a ha.1⟩ }
  have hG'le : G' ≤ G := fun a b hab => hab.1
  -- reroute map
  let r : α → α := fun z => if z ∈ S then f z else z
  have hrS : ∀ z, z ∈ S → r z = f z := fun z hz => by simp [r, hz]
  have hrN : ∀ z, z ∉ S → r z = z := fun z hz => by simp [r, hz]
  have hr_notin : ∀ z, r z ∉ S := by
    intro z
    by_cases hz : z ∈ S
    · rw [hrS z hz]; exact (hf z hz).2
    · rw [hrN z hz]; exact hz
  have hr_adj : ∀ z, z = r z ∨ G.Adj z (r z) := by
    intro z
    by_cases hz : z ∈ S
    · rw [hrS z hz]; exact Or.inr (hf z hz).1
    · rw [hrN z hz]; exact Or.inl rfl
  -- two non-`S` vertices that are equal or `G`-adjacent are `G'`-reachable
  have hreach_out : ∀ a b, a ∉ S → b ∉ S → (a = b ∨ G.Adj a b) → G'.Reachable a b := by
    intro a b ha hb hab
    rcases hab with rfl | hab
    · exact Reachable.refl a
    · exact Adj.reachable (G := G') ⟨hab, Or.inl ⟨ha, hb⟩⟩
  -- two neighbours of a simplicial vertex are equal or adjacent
  have hnb : ∀ s ∈ S, ∀ a b, G.Adj s a → G.Adj s b → a = b ∨ G.Adj a b := by
    intro s hs a b ha hb
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr (hsimp s hs a b ha hb hab)
  have hstep : ∀ a b, G.Adj a b → G'.Reachable (r a) (r b) := by
    intro a b hab
    apply hreach_out _ _ (hr_notin a) (hr_notin b)
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · -- both simplicial: f a ~ a ~ b, so f a ~ b, then f a, f b are neighbours of b
      have hfa := hf a ha
      have hfb := hf b hb
      have hne : f a ≠ b := fun e => hfa.2 (e ▸ hb)
      have h1 : G.Adj b (f a) := (hsimp a ha b (f a) hab hfa.1 (Ne.symm hne))
      rw [hrS a ha, hrS b hb]
      exact hnb b hb (f a) (f b) h1 hfb.1
    · rw [hrS a ha, hrN b hb]
      exact hnb a ha (f a) b (hf a ha).1 hab
    · rw [hrN a ha, hrS b hb]
      rcases hnb b hb a (f b) hab.symm (hf b hb).1 with e | e
      · exact Or.inl e
      · exact Or.inr e
    · rw [hrN a ha, hrN b hb]
      exact Or.inr hab
  have hwalk : ∀ a b (p : G.Walk a b), G'.Reachable (r a) (r b) := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | cons hab _ ih => exact (hstep _ _ hab).trans ih
  have hto_r : ∀ z, G'.Reachable z (r z) := by
    intro z
    by_cases hz : z ∈ S
    · have : G'.Adj z (r z) := by
        rw [hrS z hz]
        exact ⟨(hf z hz).1, Or.inr (Or.inl ⟨hz, rfl⟩)⟩
      exact this.reachable
    · rw [hrN z hz]
  have hG'conn : G'.Connected := by
    haveI : Nonempty α := ⟨x⟩
    refine Connected.mk fun a b => ?_
    exact ((hto_r a).trans (hwalk a b (h.preconnected a b).some)).trans (hto_r b).symm
  obtain ⟨T, hTG', hT⟩ := hG'conn.exists_isTree_le
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- every `s ∈ S` is a leaf of `T`
  have hleaf : S ⊆ univ.filter fun v => T.degree v = 1 := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and]
    have hpos : 1 ≤ T.degree s := by
      obtain ⟨w, hw⟩ := exists_ne s
      exact (hT.connected.preconnected s w).degree_pos_left hw.symm
    have hle : T.degree s ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      calc #(T.neighborFinset s) ≤ #({f s} : Finset α) := by
            apply card_le_card
            intro w hw
            rw [mem_neighborFinset] at hw
            have hw' := hTG' hw
            rw [mem_singleton]
            rcases hw'.2 with h1 | h1 | h1
            · exact absurd hs h1.1
            · exact h1.2
            · exact absurd (h1.2 ▸ (hf w h1.1).2) (by simpa using hs)
        _ = 1 := card_singleton _
    omega
  calc (#S : ℝ) ≤ (leafCount T : ℝ) := by
        exact_mod_cast card_le_card hleaf
    _ ≤ Ls G := leafCount_le_Ls G T (hTG'.trans hG'le) hT

/-- **WOWII Conjecture 162.** For a connected graph `G`,
`L_s(G) ≥ #{v : λ(v) = min λ} * ⌊1/δ(G)⌋`. -/
theorem conjecture162 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) :
    ((#(univ.filter fun v =>
        indepNeighborsCard G v = (univ.image (indepNeighborsCard G)).min' (by simp)) : ℕ) : ℝ) *
      (⌊(1 : ℝ) / (G.minDegree : ℝ)⌋ : ℝ) ≤ Ls G := by
  classical
  have hLs := Ls_nonneg G h
  -- every vertex has degree ≥ 1
  have hdeg : ∀ v, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    exact (h.preconnected v w).degree_pos_left hw.symm
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  by_cases hδ : G.minDegree = 1
  swap
  · -- floor is 0
    have h2 : 2 ≤ G.minDegree := by have := hdeg x; omega
    have : ⌊(1 : ℝ) / (G.minDegree : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff]
      have : (2 : ℝ) ≤ G.minDegree := by exact_mod_cast h2
      constructor
      · simp only [Int.cast_zero]; positivity
      · simp only [Int.cast_zero, zero_add]
        rw [div_lt_one (by linarith)]; linarith
    rw [this]; simpa using hLs
  rw [hδ]
  simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, Int.floor_one,
    Int.cast_one, mul_one]
  have hx1 : G.degree x = 1 := hx ▸ hδ
  -- `λ ≥ 1` everywhere and `λ(x) = 1`, so the minimum is `1`
  have hlam1 : ∀ v, 1 ≤ indepNeighborsCard G v := by
    intro v
    obtain ⟨w, hw⟩ : ∃ w, G.Adj v w := by
      have := hdeg v
      rw [← card_neighborFinset_eq_degree] at this
      obtain ⟨w, hw⟩ := card_pos.mp this
      exact ⟨w, (mem_neighborFinset _ _ _).mp hw⟩
    exact one_le_indepNeighborsCard G hw
  have hlamx : indepNeighborsCard G x = 1 :=
    le_antisymm ((indepNeighborsCard_le_degree G x).trans hx1.le) (hlam1 x)
  have hmin : (univ.image (indepNeighborsCard G)).min' (by simp) = 1 := by
    apply le_antisymm
    · rw [← hlamx]; exact min'_le _ _ (mem_image_of_mem _ (mem_univ x))
    · apply le_min'
      intro y hy
      obtain ⟨v, -, rfl⟩ := mem_image.mp hy
      exact hlam1 v
  rw [hmin]
  by_cases hn : 3 ≤ Fintype.card α
  · exact card_simplicial_le_Ls G h hn hx1
  · -- two vertices: `G` itself is a tree whose two vertices are leaves
    have hn2 : Fintype.card α = 2 := by
      have := Fintype.one_lt_card (α := α); omega
    have hGtree : G.IsTree := by
      rw [isTree_iff_connected_and_card]
      refine ⟨h, ?_⟩
      have := hT2 G h hn2
      exact this
    calc (#(univ.filter fun v => indepNeighborsCard G v = 1) : ℝ) ≤ (Fintype.card α : ℝ) := by
          exact_mod_cast card_le_univ _
      _ = (leafCount G : ℝ) := by
          congr 1
          rw [leafCount, filter_true_of_mem, card_univ]
          intro v _
          have := hdeg v
          have := G.degree_lt_card_verts v
          omega
      _ ≤ Ls G := leafCount_le_Ls G G le_rfl hGtree
where
  hT2 (G : SimpleGraph α) (h : G.Connected) (hn2 : Fintype.card α = 2) :
      Nat.card G.edgeSet + 1 = Nat.card α := by
    classical
    obtain ⟨a, b, hab, huniv⟩ : ∃ a b : α, a ≠ b ∧ (univ : Finset α) = {a, b} := by
      rw [← card_univ, card_eq_two] at hn2
      exact hn2
    have hadj : G.Adj a b := by
      obtain ⟨d, -, hd1, hd2⟩ := (h.preconnected a b).some.exists_boundary_dart {a} rfl
        (by simpa using hab.symm)
      have h1 : d.fst = a := hd1
      have h2 : d.snd = b := by
        have : d.snd ∈ (univ : Finset α) := mem_univ _
        rw [huniv] at this
        simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left hd2
      exact h1 ▸ h2 ▸ d.adj
    have : G.edgeSet = {s(a, b)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff]
        have hu : u ∈ (univ : Finset α) := mem_univ u
        have hv : v ∈ (univ : Finset α) := mem_univ v
        rw [huniv] at hu hv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hadj, hadj.symm, hab, Ne.symm hab]
    rw [this, Nat.card_unique, Nat.card_eq_fintype_card, hn2]
