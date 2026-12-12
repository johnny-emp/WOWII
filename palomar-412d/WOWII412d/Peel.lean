module

public import Mathlib

@[expose] public section


/-!
# Leaf peeling in a rooted forest

`Y` indexes the edges of a forest on a vertex type `α`; edge `y` joins its *child* `g y`
and its *parent* `p y`. Children are distinct (`g` is injective on `Y`) and a rank function
`h` strictly increases from parent to child. Then there are a set `A ⊆ Y` of edges and a
vertex cover `C` of all edges with `|A| + |C| ≤ |V(A)|`, where `V(A)` is the set of
vertices covered by `A`.
-/

open Finset

namespace WOWII412d

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Vertices covered by a set of edges. -/
def cov (g p : β → α) (A : Finset β) : Finset α := A.image g ∪ A.image p

theorem peel (g p : β → α) (h : α → ℕ) :
    ∀ Y : Finset β, Set.InjOn g Y → (∀ y ∈ Y, h (p y) < h (g y)) →
      ∃ A ⊆ Y, ∃ C : Finset α, (∀ y ∈ Y, g y ∈ C ∨ p y ∈ C) ∧
        A.card + C.card ≤ (cov g p A).card := by
  intro Y
  induction Y using Finset.strongInduction with
  | H Y ih =>
  intro hinj hh
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, ∅, by simp, by simp [cov]⟩
  obtain ⟨ys, hys, hmax⟩ := Y.exists_max_image (fun y => h (g y)) hne
  set z := p ys with hz
  set xs := g ys with hxs
  set Y' := Y.filter (fun y => g y ≠ z ∧ p y ≠ z) with hY'
  have hsub : Y' ⊂ Y := by
    refine Finset.filter_ssubset.mpr ⟨ys, hys, ?_⟩
    simp [hz]
  obtain ⟨A1, hA1, C1, hC1, hcard⟩ :=
    ih Y' hsub (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) (fun y hy => hh y (Finset.filter_subset _ _ hy))
  refine ⟨insert ys A1, ?_, insert z C1, ?_, ?_⟩
  · exact Finset.insert_subset hys (hA1.trans (Finset.filter_subset _ _))
  · intro y hy
    by_cases hy' : y ∈ Y'
    · rcases hC1 y hy' with h1 | h1
      · exact Or.inl (Finset.mem_insert_of_mem h1)
      · exact Or.inr (Finset.mem_insert_of_mem h1)
    · simp only [hY', Finset.mem_filter, not_and, not_not] at hy'
      by_cases hgz : g y = z
      · exact Or.inl (by simp [hgz])
      · exact Or.inr (by simp [hy' hy hgz])
  · have hzx : z ≠ xs := by
      intro e; have := hh ys hys; rw [← hz, ← hxs, e] at this; exact lt_irrefl _ this
    have hzn : z ∉ cov g p A1 := by
      simp only [cov, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      constructor
      · intro y hy e; have := (Finset.mem_filter.mp (hA1 hy)).2.1; exact this e
      · intro y hy e; have := (Finset.mem_filter.mp (hA1 hy)).2.2; exact this e
    have hxn : xs ∉ cov g p A1 := by
      simp only [cov, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      constructor
      · intro y hy e
        have hyY : y ∈ Y := (Finset.mem_filter.mp (hA1 hy)).1
        have : y = ys := hinj hyY hys e
        subst this
        have := (Finset.mem_filter.mp (hA1 hy)).2.2
        exact this rfl
      · intro y hy e
        have hyY : y ∈ Y := (Finset.mem_filter.mp (hA1 hy)).1
        have h1 := hh y hyY
        have h2 := hmax y hyY
        rw [e] at h1
        omega
    have hys1 : ys ∉ A1 := by
      intro hm
      have := (Finset.mem_filter.mp (hA1 hm)).2.2
      exact this rfl
    have hcov : cov g p (insert ys A1) = insert xs (insert z (cov g p A1)) := by
      ext v; simp only [cov, Finset.image_insert, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h1 | h1) <;> rcases h1 with h1 | h1 <;> simp_all
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h1)
        · rcases h1 with h2 | h2
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inr h2)
    have hxn' : xs ∉ insert z (cov g p A1) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨fun e => hzx e.symm, hxn⟩
    rw [hcov, Finset.card_insert_of_notMem hxn', Finset.card_insert_of_notMem hzn,
      Finset.card_insert_of_notMem hys1]
    have := Finset.card_insert_le z C1
    omega

end WOWII412d
