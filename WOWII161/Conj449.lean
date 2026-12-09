module

public import WOWII161.Conj446

@[expose] public section

/-!
# Written on the Wall II, Conjecture 449

> Let `G` be a connected graph on `n > 3` vertices. Then
> `α₂(G) ≤ |V ∖ H₃| + ⌈(|E(G[H₃])| - 1)/2⌉`, where `H₃` is the set of vertices of degree at
> least 3.

The conjecture is listed as open ("O", Jan 2012) on the WOWII page (last update 7/23/2026).
It is not in google-deepmind/formal-conjectures. We prove it for **every** finite graph.

**Proof.** Let `D` be 2-independent, `X = D ∩ H₃`, `Y = H₃ ∖ D` and `W = (V ∖ H₃) ∖ D`.
* Each `x ∈ X` has degree at least 3 and at most one neighbour in `D`, so it has at least
  two neighbours in `Y ∪ W`.
* `X`–`Y` edges are edges of `G[H₃]`, and there are at most `2|W|` `X`–`W` edges, since
  vertices of `W` have degree at most 2.
* So `2|X| ≤ e(H₃) + 2|W|`, which gives `|X| ≤ |W| + ⌊e(H₃)/2⌋`.
* Then `|D| = |D ∖ H₃| + |X| ≤ |V ∖ H₃| + ⌊e/2⌋`, and `⌊e/2⌋ = ⌈(e-1)/2⌉`.
-/

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `#((X ×ˢ Z).filter p) = ∑ x ∈ X, #(Z.filter (p (x, ·)))`. -/
theorem card_filter_product_eq_sum (X Z : Finset α) (p : α → α → Prop) [DecidableRel p] :
    #((X ×ˢ Z).filter fun q => p q.1 q.2) = ∑ x ∈ X, #(Z.filter fun z => p x z) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- The key counting bound, for a single 2-independent set. -/
theorem card_le_of_isTwoIndep' (G : SimpleGraph α) [DecidableRel G.Adj] (D : Finset α)
    (hD : G.IsTwoIndep D) :
    #D ≤ #(univ.filter fun v => G.degree v < 3) +
      G.inducedEdgeCard (univ.filter fun v => 3 ≤ G.degree v) / 2 := by
  classical
  set H3 := univ.filter fun v => 3 ≤ G.degree v with hH3
  set e := G.inducedEdgeCard H3 with he
  set X := D.filter (· ∈ H3) with hX
  set Y := (univ \ D).filter (· ∈ H3) with hY
  set W := (univ \ D).filter (· ∉ H3) with hW
  set Z := univ \ D with hZ
  -- each `x ∈ X` has at least two neighbours outside `D`
  have hx2 : ∀ x ∈ X, 2 ≤ #(Z.filter fun z => G.Adj x z) := by
    intro x hx
    simp only [hX, mem_filter, hH3, mem_univ, true_and] at hx
    have hsub : G.neighborFinset x ⊆ (Z.filter fun z => G.Adj x z) ∪ D.filter (G.Adj x) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      by_cases hzD : z ∈ D
      · exact mem_union_right _ (mem_filter.mpr ⟨hzD, hz⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨by simp [hZ, hzD], hz⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at h1
    have h2 := hD x hx.1
    omega
  have hP : 2 * #X ≤ #((X ×ˢ Z).filter fun q => G.Adj q.1 q.2) := by
    rw [card_filter_product_eq_sum]
    calc 2 * #X = ∑ x ∈ X, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hx2
  -- split by membership in `H₃`
  have hsplit : ((X ×ˢ Z).filter fun q => G.Adj q.1 q.2) ⊆
      ((X ×ˢ Y).filter fun q => G.Adj q.1 q.2) ∪ ((X ×ˢ W).filter fun q => G.Adj q.1 q.2) := by
    intro q hq
    simp only [mem_filter, mem_product] at hq
    obtain ⟨⟨hq1, hq2⟩, hadj⟩ := hq
    by_cases hq3 : q.2 ∈ H3
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hq1, mem_filter.mpr ⟨hq2, hq3⟩⟩, hadj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hq1, mem_filter.mpr ⟨hq2, hq3⟩⟩, hadj⟩)
  -- `X`–`Y` edges lie in `G[H₃]`
  have hXY : #((X ×ˢ Y).filter fun q => G.Adj q.1 q.2) ≤ e := by
    rw [he, inducedEdgeCard]
    apply card_le_card_of_injOn (fun q => s(q.1, q.2))
    · intro q hq
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq
      obtain ⟨⟨hq1, hq2⟩, hadj⟩ := hq
      simp only [coe_filter, mem_edgeFinset, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff]
      refine ⟨hadj, ?_⟩
      rintro v (rfl | rfl)
      · exact (mem_filter.mp hq1).2
      · exact (mem_filter.mp hq2).2
    · intro q hq r hr hqr
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq hr
      simp only [Sym2.eq_iff] at hqr
      rcases hqr with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hqD : q.1 ∈ D := (mem_filter.mp hq.1.1).1
        have hrD : r.2 ∉ D := by
          have := (mem_filter.mp hr.1.2).1; simpa [hZ] using this
        exact hrD (h1 ▸ hqD)
  -- at most `2|W|` `X`–`W` edges
  have hXW : #((X ×ˢ W).filter fun q => G.Adj q.1 q.2) ≤ 2 * #W := by
    have hswap : #((X ×ˢ W).filter fun q => G.Adj q.1 q.2) =
        #((W ×ˢ X).filter fun q => G.Adj q.1 q.2) := by
      apply card_bij (fun q _ => (q.2, q.1))
      · intro q hq
        simp only [mem_filter, mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
      · intro q _ r _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro r hr
        simp only [mem_filter, mem_product] at hr
        exact ⟨(r.2, r.1), by simp [hr.1.1, hr.1.2, hr.2.symm], rfl⟩
    rw [hswap, card_filter_product_eq_sum]
    calc ∑ w ∈ W, #(X.filter fun x => G.Adj w x) ≤ ∑ w ∈ W, 2 := by
          apply sum_le_sum
          intro w hw
          simp only [hW, mem_filter, hH3, mem_univ, true_and, not_le] at hw
          have : #(X.filter fun x => G.Adj w x) ≤ G.degree w := by
            rw [← card_neighborFinset_eq_degree]
            apply card_le_card
            intro x hx
            simp only [mem_filter] at hx
            exact (mem_neighborFinset _ _ _).mpr hx.2
          omega
      _ = 2 * #W := by rw [sum_const, smul_eq_mul, mul_comm]
  have hXbound : 2 * #X ≤ e + 2 * #W := by
    have := (card_le_card hsplit).trans (card_union_le _ _)
    omega
  -- assemble
  have hDsplit : #D = #X + #(D.filter (· ∉ H3)) := (card_filter_add_card_filter_not _).symm
  have hVsplit : #(D.filter (· ∉ H3)) + #W ≤ #(univ.filter fun v => G.degree v < 3) := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro v hv
      simp only [mem_union, mem_filter, hW, hH3, mem_univ, true_and, not_le] at hv ⊢
      rcases hv with h | h
      · exact h.2
      · exact h.2
    · refine Finset.disjoint_left.mpr ?_
      intro v hv hv'
      simp only [hW, mem_filter] at hv hv'
      have := hv'.1
      simp only [hZ, mem_sdiff] at this
      exact this.2 hv.1
  omega

/-- **WOWII Conjecture 449.** -/
theorem conjecture449 (G : SimpleGraph α) [DecidableRel G.Adj] :
    (G.twoIndepNum : ℤ) ≤ #(univ.filter fun v => G.degree v < 3) +
      ⌈((G.inducedEdgeCard (univ.filter fun v => 3 ≤ G.degree v) : ℚ) - 1) / 2⌉ := by
  set e := G.inducedEdgeCard (univ.filter fun v => 3 ≤ G.degree v)
  have h1 : G.twoIndepNum ≤ #(univ.filter fun v => G.degree v < 3) + e / 2 := by
    apply csSup_le
    · exact ⟨0, ∅, by simp [IsTwoIndep], rfl⟩
    · rintro n ⟨D, hD, rfl⟩
      exact card_le_of_isTwoIndep' G D hD
  have h2 : ((e / 2 : ℕ) : ℤ) ≤ ⌈((e : ℚ) - 1) / 2⌉ := by
    rw [Int.le_ceil_iff, Int.cast_natCast]
    have h3 : 2 * (e / 2) ≤ e := Nat.mul_div_le e 2
    have h4 : (2 : ℚ) * ((e / 2 : ℕ) : ℚ) ≤ (e : ℚ) := by exact_mod_cast h3
    linarith
  have h5 : (G.twoIndepNum : ℤ) ≤ #(univ.filter fun v => G.degree v < 3) + ((e / 2 : ℕ) : ℤ) := by
    exact_mod_cast h1
  linarith

end SimpleGraph
