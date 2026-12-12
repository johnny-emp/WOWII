module

public import WOWII412d.Peel

@[expose] public section


/-!
# The alternating forest and the covering lemma

`X`, `Y` are vertex sets of a graph with Hall surplus one from `Y` into `X`:
every nonempty `S ⊆ Y` has at least `|S| + 1` neighbours in `X`.
-/

open Finset

namespace WOWII412d

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours in `X` of a set `S`. -/
def nbIn (X S : Finset V) : Finset V := X.filter (fun x => ∃ y ∈ S, G.Adj y x)

/-- Hall surplus one from `Y` into `X`. -/
def Surplus (X Y : Finset V) : Prop :=
  ∀ S ⊆ Y, S.Nonempty → S.card + 1 ≤ (nbIn G X S).card

attribute [local instance 10] Classical.propDecidable

/-- Hall's theorem in the form used here. -/
theorem exists_hall {X Y : Finset V} (hs : ∀ S ⊆ Y, S.card ≤ (nbIn G X S).card) :
    ∃ g : V → V, Set.InjOn g Y ∧ ∀ y ∈ Y, g y ∈ X ∧ G.Adj y (g y) := by
  let t : Y → Finset V := fun y => X.filter (fun x => G.Adj (y : V) x)
  have hall : ∀ s : Finset Y, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset V := s.map (Function.Embedding.subtype _)
    have hS : S ⊆ Y := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
      exact w.2
    have h1 := hs S hS
    have h2 : nbIn G X S ⊆ s.biUnion t := by
      intro x hx
      obtain ⟨hxX, y, hyS, hyx⟩ := Finset.mem_filter.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hyS
      exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hxX, hyx⟩⟩
    have h3 : S.card = s.card := Finset.card_map _
    have := Finset.card_le_card h2
    omega
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun v => if hv : v ∈ Y then f ⟨v, hv⟩ else v, ?_, ?_⟩
  · intro a ha b hb e
    simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, dite_true] at e
    exact congrArg Subtype.val (hfinj e)
  · intro y hy
    simp only [hy, dite_true]
    exact Finset.mem_filter.mp (hf ⟨y, hy⟩)

theorem exists_matching {X Y : Finset V} (hs : Surplus G X Y) :
    ∃ g : V → V, Set.InjOn g Y ∧ ∀ y ∈ Y, g y ∈ X ∧ G.Adj y (g y) := by
  refine exists_hall G (fun S hS => ?_)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have := hs S hS hne; omega

/-- Layers of the alternating search from the unmatched vertices of `X`. -/
def layer (X Y : Finset V) (g : V → V) : ℕ → Finset V
  | 0 => X.filter (fun x => ∀ y ∈ Y, g y ≠ x)
  | k+1 => layer X Y g k ∪ (Y.filter (fun y => ∃ x ∈ layer X Y g k, G.Adj y x)).image g

/-- First layer containing `x`. -/
noncomputable def rank (X Y : Finset V) (g : V → V) (x : V) : ℕ :=
  if hx : ∃ k, x ∈ layer G X Y g k then Nat.find hx else 0

theorem layer_subset {X Y : Finset V} {g : V → V} (hg : ∀ y ∈ Y, g y ∈ X ∧ G.Adj y (g y)) :
    ∀ k, layer G X Y g k ⊆ X := by
  intro k; induction k with
  | zero => exact Finset.filter_subset _ _
  | succ k ih =>
    refine Finset.union_subset ih ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (hg y (Finset.mem_filter.mp hy).1).1

theorem rank_le {X Y : Finset V} {g : V → V} {x : V} {k : ℕ} (hxk : x ∈ layer G X Y g k) :
    rank G X Y g x ≤ k := by
  have hx : ∃ k, x ∈ layer G X Y g k := ⟨k, hxk⟩
  unfold rank; rw [dif_pos hx]; exact Nat.find_min' hx hxk

theorem exists_forest {X Y : Finset V} (hs : Surplus G X Y) :
    ∃ g p : V → V, ∃ h : V → ℕ, Set.InjOn g Y ∧ (∀ y ∈ Y, g y ∈ X ∧ G.Adj y (g y)) ∧
      (∀ y ∈ Y, p y ∈ X ∧ G.Adj y (p y)) ∧ ∀ y ∈ Y, h (p y) < h (g y) := by
  obtain ⟨g, hginj, hg⟩ := exists_matching G hs
  -- every matched vertex is reached
  have reach : ∀ y ∈ Y, ∃ k, g y ∈ layer G X Y g k := by
    by_contra hcon
    push Not at hcon
    let S : Finset V := Y.filter (fun y => ∀ k, g y ∉ layer G X Y g k)
    have hSne : S.Nonempty := by
      obtain ⟨y, hy, hk⟩ := hcon
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hk⟩⟩
    have h1 := hs S (Finset.filter_subset _ _) hSne
    have h2 : nbIn G X S ⊆ S.image g := by
      intro x hx
      obtain ⟨hxX, y, hyS, hyx⟩ := Finset.mem_filter.mp hx
      have hyY := (Finset.mem_filter.mp hyS).1
      have hnot : ∀ k, x ∉ layer G X Y g k := by
        intro k hxk
        apply (Finset.mem_filter.mp hyS).2 (k+1)
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, x, hxk, hyx⟩, rfl⟩)
      have h0 := hnot 0
      simp only [layer, Finset.mem_filter, not_and, not_forall, not_not] at h0
      obtain ⟨y', hy', e⟩ := h0 hxX
      refine Finset.mem_image.mpr ⟨y', Finset.mem_filter.mpr ⟨hy', ?_⟩, e⟩
      intro k; rw [e]; exact hnot k
    have := Finset.card_le_card h2
    have := Finset.card_image_le (s := S) (f := g)
    omega
  have hpar : ∀ y ∈ Y, ∃ x ∈ X, G.Adj y x ∧ rank G X Y g x < rank G X Y g (g y) := by
    intro y hy
    have hx : ∃ k, g y ∈ layer G X Y g k := reach y hy
    have hspec := Nat.find_spec hx
    have hmin : ∀ m < Nat.find hx, g y ∉ layer G X Y g m := fun m hm => Nat.find_min hx hm
    have hhg : rank G X Y g (g y) = Nat.find hx := by unfold rank; rw [dif_pos hx]
    rw [hhg]
    revert hspec hmin
    generalize Nat.find hx = k
    intro hspec hmin
    cases k with
    | zero =>
      simp only [layer, Finset.mem_filter] at hspec
      exact absurd rfl (hspec.2 y hy)
    | succ j =>
      have hnj : g y ∉ layer G X Y g j := hmin j (by omega)
      rcases Finset.mem_union.mp hspec with h1 | h1
      · exact absurd h1 hnj
      · obtain ⟨y', hy', e⟩ := Finset.mem_image.mp h1
        obtain ⟨hy'Y, x, hxL, hadj⟩ := Finset.mem_filter.mp hy'
        have : y' = y := hginj hy'Y hy e
        subst this
        refine ⟨x, layer_subset G hg j hxL, hadj, ?_⟩
        have := rank_le G hxL
        omega
  let p : V → V := fun y =>
    if hy : ∃ x ∈ X, G.Adj y x ∧ rank G X Y g x < rank G X Y g (g y) then hy.choose else y
  refine ⟨g, p, rank G X Y g, hginj, hg, ?_, ?_⟩
  · intro y hy
    have hy' := hpar y hy
    simp only [p, dif_pos hy']
    exact ⟨hy'.choose_spec.1, hy'.choose_spec.2.1⟩
  · intro y hy
    have hy' := hpar y hy
    simp only [p, dif_pos hy']
    exact hy'.choose_spec.2.2

/-- **Covering lemma.** With Hall surplus one from `Y` into `X`, and every vertex of `X`
adjacent to `Y`, there are `A ⊆ Y` dominating `X` and `C ⊆ X` dominating `Y` with
`|A| + |C| ≤ |X|`. -/
theorem cover_lemma {X Y : Finset V} (hs : Surplus G X Y) (hX : ∀ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    ∃ A ⊆ Y, ∃ C ⊆ X, (∀ x ∈ X, ∃ y ∈ A, G.Adj x y) ∧ (∀ y ∈ Y, ∃ x ∈ C, G.Adj y x) ∧
      A.card + C.card ≤ X.card := by
  classical
  obtain ⟨g, p, h, hginj, hg, hp, hh⟩ := exists_forest G hs
  obtain ⟨A1, hA1, C1, hC1, hcard⟩ := peel g p h Y hginj hh
  have hcovX : cov g p A1 ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1; exact (hg y (hA1 hy)).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1; exact (hp y (hA1 hy)).1
  let nb : V → V := fun x => if hx : ∃ y ∈ Y, G.Adj x y then hx.choose else x
  have hnb : ∀ x ∈ X, nb x ∈ Y ∧ G.Adj x (nb x) := by
    intro x hx
    have hx' := hX x hx
    simp only [nb, hx', dite_true]
    exact hx'.choose_spec
  let U := X \ cov g p A1
  refine ⟨A1 ∪ U.image nb, ?_, C1 ∩ X, Finset.inter_subset_right, ?_, ?_, ?_⟩
  · refine Finset.union_subset hA1 ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hnb x (Finset.mem_sdiff.mp hx).1).1
  · intro x hx
    by_cases hc : x ∈ cov g p A1
    · rcases Finset.mem_union.mp hc with h1 | h1
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨y, Finset.mem_union_left _ hy, (hg y (hA1 hy)).2.symm⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨y, Finset.mem_union_left _ hy, (hp y (hA1 hy)).2.symm⟩
    · exact ⟨nb x, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hc⟩, rfl⟩), (hnb x hx).2⟩
  · intro y hy
    rcases hC1 y hy with h1 | h1
    · exact ⟨g y, Finset.mem_inter.mpr ⟨h1, (hg y hy).1⟩, (hg y hy).2⟩
    · exact ⟨p y, Finset.mem_inter.mpr ⟨h1, (hp y hy).1⟩, (hp y hy).2⟩
  · have e1 := Finset.card_union_le A1 (U.image nb)
    have e2 : (U.image nb).card ≤ U.card := Finset.card_image_le
    have e3 : U.card = X.card - (cov g p A1).card := Finset.card_sdiff_of_subset hcovX
    have e4 := Finset.card_le_card hcovX
    have e5 : (C1 ∩ X).card ≤ C1.card := Finset.card_le_card Finset.inter_subset_left
    omega

end WOWII412d
