import FactorSwaps.TenWeights

/-!
# Chords at girth six

The two ends of a chord have disjoint balls of radius two in the factor.
Each ball has at least five vertices.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

omit [Fintype V] in
private theorem joined_union (ha : Joins g X A) (hb : Joins g X B)
    (hv : v ∈ A) (hw : v ∈ B) : Joins g X (A ∪ B) := by
  intro a h₁ b h₂ f hf
  have h (z : V) (hz : z ∈ A ∪ B) : f v = f z := by
    rcases mem_union.mp hz with h|h
    · exact ha v hv z h f fun e he => hf e (mem_inter.mpr ⟨(mem_inter.mp he).1,
        mem_inside.mpr ⟨mem_union_left _ (mem_inside.mp (mem_inter.mp he).2).1,
          mem_union_left _ (mem_inside.mp (mem_inter.mp he).2).2⟩⟩)
    exact hb v hw z h f fun e he => hf e (mem_inter.mpr ⟨(mem_inter.mp he).1,
      mem_inside.mpr ⟨mem_union_right _ (mem_inside.mp (mem_inter.mp he).2).1,
        mem_union_right _ (mem_inside.mp (mem_inter.mp he).2).2⟩⟩)
  exact (h a h₁).symm.trans (h b h₂)

open scoped Classical

private def near (g : E → V × V) (X : Finset E) (A : Finset V) (u : V) (n : ℕ) :=
  univ.filter fun y => ∃ W ⊆ A, u ∈ W ∧ y ∈ W ∧ Joins g X W ∧ W.card ≤ n

private theorem near_sub (n : ℕ) : near g X A u n ⊆ A := by
  intro v hv
  obtain ⟨W,hs,_,hw,_⟩ := (mem_filter.mp hv).2
  exact hs hw

private theorem near_self (hu : u ∈ A) {n : ℕ} (hn : 1 ≤ n) : u ∈ near g X A u n := by
  refine mem_filter.mpr ⟨mem_univ _,{u},singleton_subset_iff.mpr hu,by simp,by simp,?_,by simpa⟩
  intro a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]

private theorem near_step (hc : Closed g X A) {e : E} (he : e ∈ X) {n : ℕ}
    (h : (g e).1 ∈ near g X A u n ∨ (g e).2 ∈ near g X A u n) :
    e ∈ inside g (near g X A u (n+1)) := by
  let T : Finset V := {(g e).1,(g e).2}
  have heT : e ∈ inside g T := mem_inside.mpr ⟨by simp [T],by simp [T]⟩
  have hj : Joins g X T := by
    intro a ha b hb f hf
    have hh := hf e (mem_inter.mpr ⟨he,heT⟩)
    simp only [T,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [hh]
  have hn : (T ∩ near g X A u n).Nonempty := h.elim
    (fun h' => ⟨_,mem_inter.mpr ⟨(mem_inside.mp heT).1,h'⟩⟩)
    (fun h' => ⟨_,mem_inter.mpr ⟨(mem_inside.mp heT).2,h'⟩⟩)
  obtain ⟨v,hv⟩ := hn
  obtain ⟨ht,hw⟩ := mem_inter.mp hv
  obtain ⟨W,hs,hu,hvW,hjW,hnW⟩ := (mem_filter.mp hw).2
  have hT : T ⊆ A := by
    have ha := hs hvW
    simp only [T,mem_insert,mem_singleton] at ht
    have h₁ : (g e).1 ∈ A := ht.elim (fun h => h ▸ ha) (fun h => (hc e he).mpr (h ▸ ha))
    exact insert_subset h₁ (singleton_subset_iff.mpr ((hc e he).mp h₁))
  have hsize : (T ∪ W).card ≤ n+1 := by
    have h₁ := card_pos.mpr (show (T ∩ W).Nonempty from ⟨v,mem_inter.mpr ⟨ht,hvW⟩⟩)
    have h₂ : T.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have := card_union_add_card_inter T W
    omega
  have hsub : T ⊆ near g X A u (n+1) := fun z hz =>
    mem_filter.mpr ⟨mem_univ _,T ∪ W,union_subset hT hs,mem_union_right _ hu,
      mem_union_left _ hz,joined_union hj hjW ht hvW,hsize⟩
  exact mem_inside.mpr ⟨hsub (mem_inside.mp heT).1,hsub (mem_inside.mp heT).2⟩

private theorem near_grow (hg : Girth g 6) (hx : Two g X) (hc : Closed g X A)
    (hu : u ∈ A) {n : ℕ} (hn : 1 ≤ n) {l : ℕ} (hl : l ≤ 3)
    (h : l ≤ (near g X A u n).card) : l+2 ≤ (near g X A u (n+1)).card := by
  let S := near g X A u n
  let T := near g X A u (n+1)
  have hs : S ⊆ T := by
    intro z hz
    obtain ⟨W,hW,hw,hzW,hj,ht⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,W,hW,hw,hzW,hj,by omega⟩
  have h₁ : S.Nonempty := ⟨u,near_self hu hn⟩
  change l+2 ≤ T.card
  by_contra! hsmall
  have ht := hg T (h₁.mono hs) (by omega)
  have h₂ := hg.cut_two hx h₁ ((card_le_card hs).trans_lt (by omega))
  have h₃ : X ∩ inside g S ∪ X ∩ border g S ⊆ inside g T := by
    intro e he
    rcases mem_union.mp he with h'|h'
    · exact near_step hc (mem_inter.mp h').1 (.inl (mem_inside.mp (mem_inter.mp h').2).1)
    refine near_step hc (mem_inter.mp h').1 ?_
    have h₄ := mem_border.mp (mem_inter.mp h').2
    change (g e).1 ∈ S ∨ (g e).2 ∈ S
    tauto
  have hd : Disjoint (X ∩ inside g S) (X ∩ border g S) := by
    refine disjoint_left.mpr fun e he h' => (mem_border.mp (mem_inter.mp h').2) ?_
    exact iff_of_true (mem_inside.mp (mem_inter.mp he).2).1 (mem_inside.mp (mem_inter.mp he).2).2
  have hi := card_le_card h₃
  rw [card_union_of_disjoint hd] at hi
  have := hx.volume S
  change l ≤ S.card at h
  omega

private theorem near_five (hg : Girth g 6) (hx : Two g X) (hc : Closed g X A)
    (hu : u ∈ A) : 5 ≤ (near g X A u 3).card :=
  near_grow hg hx hc hu (n := 2) (by decide) (l := 3) (by decide)
    (near_grow hg hx hc hu (n := 1) (by decide) (l := 1) (by decide)
      (card_pos.mpr ⟨u,near_self hu le_rfl⟩))

/-- Every edge on a closed set of at most eight vertices belongs to the factor. -/
theorem Girth.no_chord (hg : Girth g 6) (hx : Two g X) (hc : Closed g X A)
    (ha : A.card ≤ 8) : inside g A ⊆ X := by
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_inside.mp he
  let B := near g X A (g e).1 3
  let C := near g X A (g e).2 3
  have hB : 5 ≤ B.card := near_five hg hx hc h₁
  have hC : 5 ≤ C.card := near_five hg hx hc h₂
  have hn : (B ∩ C).Nonempty := by
    have h := card_le_card (union_subset (near_sub 3) (near_sub 3) : B ∪ C ⊆ A)
    have := card_union_add_card_inter B C
    exact card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := hn
  obtain ⟨R,_,hr,hzR,hj,hs⟩ := (mem_filter.mp (mem_inter.mp hz).1).2
  obtain ⟨T,_,ht,hzT,hk,hu⟩ := (mem_filter.mp (mem_inter.mp hz).2).2
  have hpos : (R ∪ T).Nonempty := ⟨_,mem_union_left _ hr⟩
  have hlt : (R ∪ T).card < 6 := by
    have := card_pos.mpr (show (R ∩ T).Nonempty from ⟨_,mem_inter.mpr ⟨hzR,hzT⟩⟩)
    have := card_union_add_card_inter R T
    omega
  have ht' := hg _ hpos hlt
  have hq := selected_connected_edges hpos (joined_union hj hk hzR hzT)
  have h₃ : X ∩ inside g (R ∪ T) = inside g (R ∪ T) :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact (mem_inter.mp (h₃.symm ▸ show e ∈ inside g (R ∪ T) from
    mem_inside.mpr ⟨mem_union_left _ hr,mem_union_right _ ht⟩ :
    e ∈ X ∩ inside g (R ∪ T))).1

#print axioms Girth.no_chord

end
end RailBridge.FactorSwap
