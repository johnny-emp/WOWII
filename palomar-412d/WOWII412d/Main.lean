module

public import WOWII412d.Defs
public import WOWII412d.Forest

@[expose] public section


/-!
# Proof of WOWII Conjecture 412d

Let `X` be a critical independent set of minimum size, `Y = N(X)` and `R = V ∖ (X ∪ Y)`.
* Minimality gives Hall surplus one from `Y` into `X` (`surplus_of_min`).
* Criticality gives Hall's condition inside `R` for independent sets; in a bipartite graph
  this matches each colour class of `R` into the other.
* So `X ∪ P` and `X ∪ Q` (`P`, `Q` the colour classes of `R`) are maximum critical
  independent sets, and `X ∪ R ⊆ H`.
* The covering lemma gives `A ⊆ Y`, `C ⊆ X` with `|A| + |C| ≤ |X|`; then `A ∪ C ∪ R` is a
  total dominating set of size at most `|X| + |R| ≤ |H|`.
-/

open Finset

namespace WOWII412d

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

attribute [local instance 10] Classical.propDecidable

theorem mem_openNbhd {S : Finset V} {v : V} : v ∈ openNbhd G S ↔ ∃ u ∈ S, G.Adj u v := by
  simp [openNbhd]

theorem indep_subset {S T : Finset V} (h : S ⊆ T) (hT : G.IsIndepSet (T : Set V)) :
    G.IsIndepSet (S : Set V) :=
  hT.mono (Finset.coe_subset.mpr h)

/-- In an independent set `U`, along an injective matching `m : Y' → X'` the matched
partners of `U ∩ Y'` avoid `U`. -/
theorem indep_match_bound {U X' Y' : Finset V} {m : V → V} (hU : G.IsIndepSet (U : Set V))
    (hinj : Set.InjOn m Y') (hm : ∀ y ∈ Y', m y ∈ X' ∧ G.Adj y (m y)) :
    (U ∩ Y').card + (U ∩ X').card ≤ X'.card := by
  have h1 : (U ∩ Y').image m ⊆ X' \ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hyU, hyY⟩ := Finset.mem_inter.mp hy
    refine Finset.mem_sdiff.mpr ⟨(hm y hyY).1, fun hmU => ?_⟩
    exact hU (Finset.mem_coe.mpr hyU) (Finset.mem_coe.mpr hmU)
      (G.ne_of_adj (hm y hyY).2) (hm y hyY).2
  have h2 : ((U ∩ Y').image m).card = (U ∩ Y').card :=
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr Finset.inter_subset_right))
  have h3 := Finset.card_le_card h1
  have h4 : (X' \ U).card + (U ∩ X').card = X'.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter X' U
  omega

theorem conjecture412d (hconn : G.Connected) (hbip : G.Colorable 2)
    (hn : 2 < Fintype.card V) :
    totalDominationNumber G ≤ (criticalUnion G).ncard := by
  -- no isolated vertices
  have hnb : ∀ v, ∃ w, G.Adj v w := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u, u ≠ v := by
      by_contra h; push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨w⟩ := hconn.preconnected v u
    cases w with
    | nil => exact absurd rfl hu
    | cons h _ => exact ⟨_, h⟩
  -- a critical independent set of minimum size
  have hexC : ∃ S : Finset V, IsCriticalIndepSet G S := by
    obtain ⟨S, hS, hmax⟩ := (univ.powerset.filter (fun S : Finset V => G.IsIndepSet (S : Set V))).exists_max_image
      (critDiff G) ⟨∅, by simp⟩
    refine ⟨S, (Finset.mem_filter.mp hS).2, fun U hU => hmax U ?_⟩
    simp [hU]
  obtain ⟨X, hXmem, hXmin⟩ := (univ.powerset.filter (IsCriticalIndepSet G)).exists_min_image
    Finset.card (by obtain ⟨S, hS⟩ := hexC; exact ⟨S, by simp [hS]⟩)
  have hXc : IsCriticalIndepSet G X := (Finset.mem_filter.mp hXmem).2
  have hXmin' : ∀ S, IsCriticalIndepSet G S → X.card ≤ S.card :=
    fun S hS => hXmin S (by simp [hS])
  have hXi := hXc.1
  set Y := openNbhd G X with hY
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hx hxY
    obtain ⟨u, hu, hux⟩ := (mem_openNbhd G).mp hxY
    exact hXi (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hx) (G.ne_of_adj hux) hux
  -- surplus from minimality
  have hsur : Surplus G X Y := by
    intro S hSY hSne
    set Z := nbIn G X S with hZ
    have hZX : Z ⊆ X := Finset.filter_subset _ _
    have hZne : Z.Nonempty := by
      obtain ⟨y, hy⟩ := hSne
      obtain ⟨u, hu, huy⟩ := (mem_openNbhd G).mp (hSY hy)
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, y, hy, huy.symm⟩⟩
    have hind : G.IsIndepSet ((X \ Z : Finset V) : Set V) :=
      indep_subset G Finset.sdiff_subset hXi
    have hlt : critDiff G (X \ Z) < critDiff G X := by
      by_contra hge; push Not at hge
      have hcrit : IsCriticalIndepSet G (X \ Z) :=
        ⟨hind, fun U hU => (hXc.2 U hU).trans hge⟩
      have := hXmin' _ hcrit
      have h1 : (X \ Z).card = X.card - Z.card := Finset.card_sdiff_of_subset hZX
      have h2 := hZne.card_pos
      have h3 := Finset.card_le_card hZX
      omega
    have hN : openNbhd G (X \ Z) ⊆ Y \ S := by
      intro v hv
      obtain ⟨u, hu, huv⟩ := (mem_openNbhd G).mp hv
      obtain ⟨huX, huZ⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨(mem_openNbhd G).mpr ⟨u, huX, huv⟩, fun hvS => huZ ?_⟩
      exact Finset.mem_filter.mpr ⟨huX, v, hvS, huv.symm⟩
    have h1 := Finset.card_le_card hN
    have h2 : (Y \ S).card = Y.card - S.card := Finset.card_sdiff_of_subset hSY
    have h3 := Finset.card_le_card hSY
    have h4 : (X \ Z).card = X.card - Z.card := Finset.card_sdiff_of_subset hZX
    have h5 := Finset.card_le_card hZX
    simp only [critDiff] at hlt
    rw [← hY] at hlt
    have : ((X \ Z).card : ℤ) - (openNbhd G (X \ Z)).card < X.card - Y.card := hlt
    omega
  have hXadj : ∀ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
    intro x hx
    obtain ⟨w, hw⟩ := hnb x
    exact ⟨w, (mem_openNbhd G).mpr ⟨x, hx, hw⟩, hw⟩
  -- the rest `R`, split by colour
  obtain ⟨c⟩ := hbip
  set R := univ \ (X ∪ Y) with hR
  set P := R.filter (fun v => c v = 0) with hP
  set Q := R.filter (fun v => c v ≠ 0) with hQ
  have hPR : P ⊆ R := Finset.filter_subset _ _
  have hQR : Q ⊆ R := Finset.filter_subset _ _
  have hmemR : ∀ v, v ∈ R ↔ v ∉ X ∧ v ∉ Y := by
    intro v; simp [hR]
  -- no edges between X and R
  have hXRadj : ∀ x ∈ X, ∀ r ∈ R, ¬ G.Adj x r := by
    intro x hx r hr hxr
    exact ((hmemR r).mp hr).2 ((mem_openNbhd G).mpr ⟨x, hx, hxr⟩)
  -- Hall inside R for independent sets
  have hallR : ∀ S ⊆ R, G.IsIndepSet (S : Set V) →
      S.card ≤ (R.filter (fun v => ∃ u ∈ S, G.Adj u v)).card := by
    intro S hSR hSi
    have hind : G.IsIndepSet ((X ∪ S : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hXi (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab hadj
      · exact hXRadj a ha b (hSR hb) hadj
      · exact hXRadj b hb a (hSR ha) hadj.symm
      · exact hSi (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab hadj
    have hle := hXc.2 _ hind
    have hN : openNbhd G (X ∪ S) ⊆ Y ∪ R.filter (fun v => ∃ u ∈ S, G.Adj u v) := by
      intro v hv
      obtain ⟨u, hu, huv⟩ := (mem_openNbhd G).mp hv
      rcases Finset.mem_union.mp hu with hu | hu
      · exact Finset.mem_union_left _ ((mem_openNbhd G).mpr ⟨u, hu, huv⟩)
      · by_cases hvY : v ∈ Y
        · exact Finset.mem_union_left _ hvY
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(hmemR v).mpr ⟨?_, hvY⟩, u, hu, huv⟩)
          intro hvX
          exact hXRadj v hvX u (hSR hu) huv.symm
    have h1 := Finset.card_le_card hN
    have h2 := Finset.card_union_le Y (R.filter (fun v => ∃ u ∈ S, G.Adj u v))
    have hdisj : Disjoint X S := by
      rw [Finset.disjoint_left]; intro a ha haS
      exact ((hmemR a).mp (hSR haS)).1 ha
    have h3 := Finset.card_union_of_disjoint hdisj
    simp only [critDiff] at hle
    rw [← hY] at hle
    omega
  -- colour classes are independent
  have hcol : ∀ u v, G.Adj u v → c u ≠ c v := fun u v h => c.valid h
  have hPi : G.IsIndepSet (P : Set V) := by
    intro a ha b hb _ hab
    exact hcol a b hab (by
      rw [(Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2, (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2])
  have hQi : G.IsIndepSet (Q : Set V) := by
    intro a ha b hb _ hab
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    apply hcol a b hab
    have : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
    rw [this _ h1, this _ h2]
  -- neighbours in R of P lie in Q and vice versa
  have hPQ : ∀ S ⊆ P, R.filter (fun v => ∃ u ∈ S, G.Adj u v) ⊆ nbIn G Q S := by
    intro S hS v hv
    obtain ⟨hvR, u, hu, huv⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvR, ?_⟩, u, hu, huv⟩
    have := hcol u v huv
    rw [(Finset.mem_filter.mp (hS hu)).2] at this
    exact this.symm
  have hQP : ∀ S ⊆ Q, R.filter (fun v => ∃ u ∈ S, G.Adj u v) ⊆ nbIn G P S := by
    intro S hS v hv
    obtain ⟨hvR, u, hu, huv⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvR, ?_⟩, u, hu, huv⟩
    have h1 := hcol u v huv
    have h2 := (Finset.mem_filter.mp (hS hu)).2
    have : ∀ i j : Fin 2, i ≠ 0 → i ≠ j → j = 0 := by decide
    exact this _ _ h2 h1
  obtain ⟨σP, hσPinj, hσP⟩ := exists_hall G (X := Q) (Y := P) (fun S hS =>
    (hallR S (hS.trans hPR) (indep_subset G hS hPi)).trans (Finset.card_le_card (hPQ S hS)))
  obtain ⟨σQ, hσQinj, hσQ⟩ := exists_hall G (X := P) (Y := Q) (fun S hS =>
    (hallR S (hS.trans hQR) (indep_subset G hS hQi)).trans (Finset.card_le_card (hQP S hS)))
  obtain ⟨m, hminj, hm⟩ := exists_matching G hsur
  -- every vertex of R has a neighbour in R
  have hRadj : ∀ r ∈ R, ∃ w ∈ R, G.Adj r w := by
    intro r hr
    by_cases hc : c r = 0
    · have hrP : r ∈ P := Finset.mem_filter.mpr ⟨hr, hc⟩
      exact ⟨σP r, hQR (hσP r hrP).1, (hσP r hrP).2⟩
    · have hrQ : r ∈ Q := Finset.mem_filter.mpr ⟨hr, hc⟩
      exact ⟨σQ r, hPR (hσQ r hrQ).1, (hσQ r hrQ).2⟩
  -- the size bound for independent sets
  have hRPQ : R = P ∪ Q := by
    ext v; simp only [hP, hQ, Finset.mem_union, Finset.mem_filter]; tauto
  have hbound : ∀ U : Finset V, G.IsIndepSet (U : Set V) →
      U.card ≤ X.card + P.card ∧ U.card ≤ X.card + Q.card := by
    intro U hU
    have e1 := indep_match_bound G hU hminj hm
    have e2 := indep_match_bound G hU hσPinj hσP
    have e3 := indep_match_bound G hU hσQinj hσQ
    have hcov : U ⊆ (U ∩ X) ∪ (U ∩ Y) ∪ ((U ∩ P) ∪ (U ∩ Q)) := by
      intro v hv
      by_cases hvX : v ∈ X
      · simp [hv, hvX]
      by_cases hvY : v ∈ Y
      · simp [hv, hvY]
      have hvR : v ∈ R := (hmemR v).mpr ⟨hvX, hvY⟩
      rw [hRPQ] at hvR
      rcases Finset.mem_union.mp hvR with h | h <;> simp [hv, h]
    have := Finset.card_le_card hcov
    have := Finset.card_union_le ((U ∩ X) ∪ (U ∩ Y)) ((U ∩ P) ∪ (U ∩ Q))
    have := Finset.card_union_le (U ∩ X) (U ∩ Y)
    have := Finset.card_union_le (U ∩ P) (U ∩ Q)
    omega
  -- `X ∪ P` and `X ∪ Q` are maximum critical independent sets
  have hmaxcrit : ∀ W ⊆ R, (W = P ∨ W = Q) → IsMaxCriticalIndepSet G (X ∪ W) := by
    intro W hWR hW
    have hWi : G.IsIndepSet (W : Set V) := by rcases hW with rfl | rfl <;> assumption
    have hdisj : Disjoint X W := by
      rw [Finset.disjoint_left]; intro a ha haW
      exact ((hmemR a).mp (hWR haW)).1 ha
    have hind : G.IsIndepSet ((X ∪ W : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hXi (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab hadj
      · exact hXRadj a ha b (hWR hb) hadj
      · exact hXRadj b hb a (hWR ha) hadj.symm
      · exact hWi (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab hadj
    -- neighbourhood of `X ∪ W` lies in `Y ∪ W'`, `W'` the other class
    have hN : ∃ W' : Finset V, W'.card ≤ W.card ∧ openNbhd G (X ∪ W) ⊆ Y ∪ W' := by
      rcases hW with rfl | rfl
      · refine ⟨Q, ?_, ?_⟩
        · have := hbound P hPi; have := hbound Q hQi
          have hPQd : Disjoint P Q := by
            rw [Finset.disjoint_left]; intro a ha haQ
            exact (Finset.mem_filter.mp haQ).2 (Finset.mem_filter.mp ha).2
          -- |Q| ≤ |P| from the matching σQ : Q → P
          have := Finset.card_le_card_of_injOn σQ (fun q hq => (hσQ q hq).1) hσQinj
          omega
        · intro v hv
          obtain ⟨u, hu, huv⟩ := (mem_openNbhd G).mp hv
          rcases Finset.mem_union.mp hu with hu | hu
          · exact Finset.mem_union_left _ ((mem_openNbhd G).mpr ⟨u, hu, huv⟩)
          · by_cases hvY : v ∈ Y
            · exact Finset.mem_union_left _ hvY
            · have hvR : v ∈ R := (hmemR v).mpr ⟨fun hvX => hXRadj v hvX u (hPR hu) huv.symm, hvY⟩
              exact Finset.mem_union_right _
                (Finset.mem_filter.mp (hPQ {u} (by simpa using hu)
                  (Finset.mem_filter.mpr ⟨hvR, u, by simp, huv⟩))).1
      · refine ⟨P, ?_, ?_⟩
        · exact Finset.card_le_card_of_injOn σP (fun q hq => (hσP q hq).1) hσPinj
        · intro v hv
          obtain ⟨u, hu, huv⟩ := (mem_openNbhd G).mp hv
          rcases Finset.mem_union.mp hu with hu | hu
          · exact Finset.mem_union_left _ ((mem_openNbhd G).mpr ⟨u, hu, huv⟩)
          · by_cases hvY : v ∈ Y
            · exact Finset.mem_union_left _ hvY
            · have hvR : v ∈ R := (hmemR v).mpr ⟨fun hvX => hXRadj v hvX u (hQR hu) huv.symm, hvY⟩
              exact Finset.mem_union_right _
                (Finset.mem_filter.mp (hQP {u} (by simpa using hu)
                  (Finset.mem_filter.mpr ⟨hvR, u, by simp, huv⟩))).1
    obtain ⟨W', hW'card, hNsub⟩ := hN
    have hcardXW := Finset.card_union_of_disjoint hdisj
    have hcrit : IsCriticalIndepSet G (X ∪ W) := by
      refine ⟨hind, fun U hU => ?_⟩
      refine (hXc.2 U hU).trans ?_
      have h1 := Finset.card_le_card hNsub
      have h2 := Finset.card_union_le Y W'
      simp only [critDiff]
      rw [← hY]
      push_cast
      omega
    refine ⟨hcrit, fun U hU => ?_⟩
    have := hbound U hU.1
    rcases hW with rfl | rfl <;> omega
  have hXRH : ((X ∪ R : Finset V) : Set V) ⊆ criticalUnion G := by
    intro v hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hv
    rcases hv with hv | hv
    · exact ⟨X ∪ P, hmaxcrit P hPR (Or.inl rfl), Finset.mem_union_left _ hv⟩
    · rw [hRPQ] at hv
      rcases Finset.mem_union.mp hv with h | h
      · exact ⟨X ∪ P, hmaxcrit P hPR (Or.inl rfl), Finset.mem_union_right _ h⟩
      · exact ⟨X ∪ Q, hmaxcrit Q hQR (Or.inr rfl), Finset.mem_union_right _ h⟩
  -- the total dominating set
  obtain ⟨A, hAY, C, hCX, hAcov, hCcov, hAC⟩ := cover_lemma G hsur hXadj
  let T : Finset V := A ∪ C ∪ R
  have hT : IsTotalDominating G (T : Set V) := by
    intro v
    by_cases hvX : v ∈ X
    · obtain ⟨y, hy, hadj⟩ := hAcov v hvX
      exact ⟨y, by simp [T, hy], hadj⟩
    by_cases hvY : v ∈ Y
    · obtain ⟨x, hx, hadj⟩ := hCcov v hvY
      exact ⟨x, by simp [T, hx], hadj⟩
    obtain ⟨w, hw, hadj⟩ := hRadj v ((hmemR v).mpr ⟨hvX, hvY⟩)
    exact ⟨w, by simp [T, hw], hadj⟩
  have hTcard : T.card ≤ (X ∪ R).card := by
    show (A ∪ C ∪ R).card ≤ _
    have h1 := Finset.card_union_le (A ∪ C) R
    have h2 := Finset.card_union_le A C
    have hdisj : Disjoint X R := by
      rw [Finset.disjoint_left]; intro a ha haR
      exact ((hmemR a).mp haR).1 ha
    have h3 := Finset.card_union_of_disjoint hdisj
    omega
  have hγ : totalDominationNumber G ≤ T.card := Nat.sInf_le ⟨T, hT, rfl⟩
  have hH : (X ∪ R).card ≤ (criticalUnion G).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hXRH (Set.toFinite _)
  omega

end WOWII412d
