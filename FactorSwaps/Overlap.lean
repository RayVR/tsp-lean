import FactorSwaps.Sides
import OrientHall

/-!
# The intersection of two shortest cycles

Suppose that the edges common to two factors form a matching.
Two cycles of length equal to the girth share at most one edge.
The proof counts edges after removal of two alleged common edges.
-/

namespace RailBridge.FactorSwap
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {n : ℕ} {X Y : Finset E} {A B : Finset V} {v : V}

open EvenComplements

omit [Fintype V] in
private theorem trees (hg : Girth g n) (hs : A.card + B.card ≤ n)
    (ha : v ∈ A) (hb : v ∈ B)
    (hx : X ⊆ inside g A) (hy : Y ⊆ inside g B)
    (hx' : A.card ≤ X.card + 1) (hy' : B.card ≤ Y.card + 1)
    (h0 : ∀ e ∈ X ∩ Y, ¬ Incident g e v) :
    A ∩ B = {v} ∧ inside g (A ∪ B) ⊆ X ∪ Y := by
  have hv : v ∈ A ∩ B := mem_inter.mpr ⟨ha,hb⟩
  have hi := card_pos.mpr (show (A ∩ B).Nonempty from ⟨v,hv⟩)
  have hi' := card_union_add_card_inter A B
  have hu := hg (A ∪ B) ⟨v,mem_union_left _ ha⟩ (by omega)
  have hxy : X ∪ Y ⊆ inside g (A ∪ B) := by
    intro e he
    rcases mem_union.mp he with h|h
    · obtain ⟨h1,h2⟩ := mem_inside.mp (hx h)
      exact mem_inside.mpr ⟨mem_union_left _ h1,mem_union_left _ h2⟩
    obtain ⟨h1,h2⟩ := mem_inside.mp (hy h)
    exact mem_inside.mpr ⟨mem_union_right _ h1,mem_union_right _ h2⟩
  have hlt := (card_le_card hxy).trans_lt hu
  have hc := card_union_add_card_inter X Y
  have hz : X ∩ Y ⊆ inside g ((A ∩ B).erase v) := by
    intro e he
    obtain ⟨h1,h2⟩ := mem_inside.mp (hx (mem_inter.mp he).1)
    obtain ⟨h3,h4⟩ := mem_inside.mp (hy (mem_inter.mp he).2)
    have h := h0 e he
    simp [h1,h2,h3,h4,Ne.symm (not_or.mp h).1,Ne.symm (not_or.mp h).2]
  have hI : A ∩ B = {v} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) ?_).symm
    rw [card_singleton]
    by_contra! hn
    have hsize := card_erase_of_mem hv
    have ht := hg ((A ∩ B).erase v) (card_pos.mp (by omega)) (by omega)
    have := (card_le_card hz).trans_lt ht
    omega
  rw [hI,erase_singleton] at hz
  have hzero : (X ∩ Y).card = 0 := by
    have := card_le_card hz
    simpa [inside] using this
  rw [hI,card_singleton] at hi'
  exact ⟨hI,(eq_of_subset_of_card_le hxy (by omega)).symm.le⟩

variable {e f : E}

omit [Fintype V] in
private theorem incompatible (hg : Girth g n) (h : A.card + B.card ≤ n)
    (ha : v ∈ A) (hb : v ∈ B)
    (hx : X ⊆ inside g A) (hy : Y ⊆ inside g B)
    (hx' : A.card ≤ X.card + 1) (hy' : B.card ≤ Y.card + 1)
    (h0 : ∀ e ∈ X ∩ Y, ¬ Incident g e v)
    (hf : ¬ Incident g f v) (hf' : f ∈ border g A ∩ border g B)
    (hn : f ∉ X ∪ Y) : False := by
  obtain ⟨he,ht⟩ := trees hg h ha hb hx hy hx' hy' h0
  have h1 (u) (hu : Incident g f u) : ¬(u ∈ A ∧ u ∈ B) := by
    intro hh
    have hu' : u = v := mem_singleton.mp (he ▸ mem_inter.mpr hh)
    exact hf (hu' ▸ hu)
  have h2 := h1 (g f).1 (.inl rfl)
  have h3 := h1 (g f).2 (.inr rfl)
  simp only [mem_inter,mem_border] at hf'
  apply hn
  apply ht
  simp only [mem_inside,mem_union]
  tauto

/-- The edges common to two factors have disjoint ends. -/
def CommonMatching (g : E → V × V) (X Y : Finset E) : Prop :=
  ∀ e ∈ X ∩ Y, ∀ f ∈ X ∩ Y, ∀ v, Incident g e v → Incident g f v → e = f

private theorem long_sides (hg : Girth g n) (hX : Two g X) (hY : Two g Y)
    (hm : CommonMatching g X Y) (hne : e ≠ f)
    (hA : X ∩ border g A = {e,f}) (hB : Y ∩ border g B = {e,f})
    (hv : Incident g e v) (ha : v ∈ A) (hb : v ∈ B) :
    n < A.card + B.card := by
  have heX : e ∈ X ∩ border g A := by simp [hA]
  have heY : e ∈ Y ∩ border g B := by simp [hB]
  have hfX : f ∈ X ∩ border g A := by simp [hA]
  have hfY : f ∈ Y ∩ border g B := by simp [hB]
  have hm' := hm e (mem_inter.mpr ⟨(mem_inter.mp heX).1,(mem_inter.mp heY).1⟩)
  have hc : ({e,f} : Finset E).card = 2 := by simp [hne]
  have hx := hX.volume A
  have hy := hY.volume B
  rw [hA,hc] at hx
  rw [hB,hc] at hy
  by_contra! h
  refine incompatible (X := X ∩ inside g A) (Y := Y ∩ inside g B) (f := f)
    hg h ha hb inter_subset_right inter_subset_right (by omega) (by omega) ?_ ?_ ?_ ?_
  · intro j hj hj'
    obtain ⟨hx,hy⟩ := mem_inter.mp hj
    have heq := hm' j (mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩) v hv hj'
    subst j
    have ha' := mem_border.mp (mem_inter.mp heX).2
    exact ha' (iff_of_true (mem_inside.mp (mem_inter.mp hx).2).1
      (mem_inside.mp (mem_inter.mp hx).2).2)
  · exact fun h' => hne (hm' f (mem_inter.mpr
      ⟨(mem_inter.mp hfX).1,(mem_inter.mp hfY).1⟩) v hv h')
  · exact mem_inter.mpr ⟨(mem_inter.mp hfX).2,(mem_inter.mp hfY).2⟩
  · have ha' := mem_border.mp (mem_inter.mp hfX).2
    have hb' := mem_border.mp (mem_inter.mp hfY).2
    simp only [mem_union,mem_inter,mem_inside]
    tauto

/-- Two shortest factor cycles cannot have two common edges from a matching. -/
theorem Girth.common_eq (hg : Girth g n) (hX : Two g X) (hY : Two g Y)
    (hm : CommonMatching g X Y) (hA : Closed g X A) (hB : Closed g Y B)
    (ha : A.card ≤ n) (hb : B.card ≤ n)
    (heX : e ∈ X ∩ inside g A) (heY : e ∈ Y ∩ inside g B)
    (hfX : f ∈ X ∩ inside g A) (hfY : f ∈ Y ∩ inside g B) : e = f := by
  by_contra hne
  obtain ⟨S,hs,h₁,h₂,h₃⟩ := hg.sides hX hA ha heX hfX hne
  obtain ⟨T,ht,h₄,h₅,h₆⟩ := hg.sides hY hB hb heY hfY hne
  have hl := long_sides hg hX hY hm hne h₁ h₄ (.inl rfl) h₂ h₅
  have hr := long_sides hg hX hY hm hne ((hA.other hs).trans h₁)
    ((hB.other ht).trans h₄) (.inr rfl) h₃ h₆
  have hSA := card_sdiff_add_card_eq_card hs
  have hTB := card_sdiff_add_card_eq_card ht
  omega

#print axioms Girth.common_eq

/-- All edges on the vertices of a shortest cycle belong to that cycle. -/
theorem Girth.induced (hg : Girth g n) (hn : 3 ≤ n) (hX : Two g X) (hc : Closed g X A)
    (ha : A.card = n) : inside g A ⊆ X := by
  intro j hj
  have ht : ({(g j).1, (g j).2} : Finset V).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨u,hu,hne⟩ := exists_mem_not_mem_of_card_lt_card (t := A)
    (ht.trans_lt (ha.symm ▸ hn : 3 ≤ A.card))
  have hsub := singleton_subset_iff.mpr hu
  have hsize := card_sdiff_add_card_eq_card hsub
  rw [card_singleton] at hsize
  have hi := hg (A \ {u}) (card_pos.mp (by omega)) (by omega)
  have hv := hX.volume (A \ {u})
  rw [hc.other hsub] at hv
  have h1 := hX.volume {u}
  rw [card_singleton] at h1
  have hs := eq_of_subset_of_card_le
    (inter_subset_right : X ∩ inside g (A \ {u}) ⊆ inside g (A \ {u})) (by omega)
  refine (mem_inter.mp (show j ∈ X ∩ inside g (A \ {u}) from ?_)).1
  rw [hs]
  obtain ⟨h₁,h₂⟩ := mem_inside.mp hj
  simp only [mem_insert,mem_singleton] at hne
  exact mem_inside.mpr ⟨mem_sdiff.mpr ⟨h₁,fun h => hne (.inl (mem_singleton.mp h).symm)⟩,
    mem_sdiff.mpr ⟨h₂,fun h => hne (.inr (mem_singleton.mp h).symm)⟩⟩

/-- At most one lost edge cannot separate the initial cycle. -/
theorem Girth.retain (hg : Girth g n) (hX : Two g X) (hc : Closed g X A)
    (ha : A.card ≤ n) (hd : Closed g Y B) (hv : v ∈ A) (hw : v ∈ B)
    (h : ∀ j ∈ X ∩ inside g A, j ∉ Y → j = e) : A ⊆ B := by
  by_contra hn
  have hlt : (A ∩ B).card < n :=
    (card_lt_card (show A ∩ B ⊂ A from
      ⟨inter_subset_left,fun hs => hn (hs.trans inter_subset_right)⟩)).trans_le ha
  have hlow := hg.cut_two hX ⟨v,mem_inter.mpr ⟨hv,hw⟩⟩ hlt
  have hs : X ∩ border g (A ∩ B) ⊆ {e} := by
    intro j hj
    obtain ⟨hx,hb⟩ := mem_inter.mp hj
    refine mem_singleton.mpr (h j (mem_inter.mpr
      ⟨hx,hc.inside_of_border inter_subset_left hx hb⟩) fun hy => ?_)
    exact (mem_border.mp hb) (by simp only [mem_inter,hc j hx,hd j hy])
  simpa using hlow.trans (card_le_card hs)

#print axioms Girth.retain

/-- A shortest cycle that loses one edge must return along at least n - 1 other edges. -/
theorem Girth.return_length (hg : Girth g n) (hX : Two g X) (hY : Two g Y)
    (hc : Closed g X A) (ha : A.card ≤ n) (hd : Closed g Y B)
    (hv : v ∈ A) (hw : v ∈ B) (he : e ∈ X ∩ inside g A) (hout : e ∉ Y)
    (h : ∀ j ∈ X ∩ inside g A, j ∉ Y → j = e) : 2 * n ≤ B.card + 2 := by
  have hs := hg.retain hX hc ha hd hv hw h
  have heq := hg.lower hX ⟨v,hv⟩ hc
  let P : Finset V := {(g e).1,(g e).2}
  let S := A \ P
  let T := B \ S
  obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).2
  have hp : P ⊆ A := insert_subset h₁ (singleton_subset_iff.mpr h₂)
  have h2 : P.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hS : S ⊆ A := sdiff_subset
  have hT : S ⊆ B := hS.trans hs
  have heP : e ∈ X ∩ inside g P :=
    mem_inter.mpr ⟨(mem_inter.mp he).1,mem_inside.mpr ⟨by simp [P],by simp [P]⟩⟩
  have heT : e ∈ inside g T := mem_inside.mpr
    ⟨mem_sdiff.mpr ⟨hs h₁,by simp [S,P]⟩,mem_sdiff.mpr ⟨hs h₂,by simp [S,P]⟩⟩
  have hP := card_pos.mpr ⟨e,heP⟩
  have hcut : (X ∩ border g S).card ≤ 2 := by
    unfold S
    rw [hc.other hp]
    have := hX.volume P
    omega
  have hk : X ∩ inside g S ⊆ Y ∩ inside g S := by
    intro j hj
    obtain ⟨hx,hi⟩ := mem_inter.mp hj
    refine mem_inter.mpr ⟨?_,hi⟩
    by_contra hn
    obtain ⟨hu,hv'⟩ := mem_inside.mp hi
    have hje := h j (mem_inter.mpr ⟨hx,mem_inside.mpr ⟨hS hu,hS hv'⟩⟩) hn
    subst j
    exact (mem_sdiff.mp hu).2 (mem_insert_self _ _)
  have hcut' : (Y ∩ border g T).card ≤ 2 := by
    unfold T
    rw [hd.other hT]
    have := card_le_card hk
    have := hY.volume S
    have := hX.volume S
    omega
  have hlow : n ≤ T.card := by
    by_contra! hn
    have hi := hg T ⟨_,(mem_inside.mp heT).1⟩ hn
    have hlt := card_lt_card (show Y ∩ inside g T ⊂ inside g T from
      ⟨inter_subset_right,fun h' => hout (mem_inter.mp (h' heT)).1⟩)
    have := hY.volume T
    omega
  have hs' : S.card + P.card = A.card := card_sdiff_add_card_eq_card hp
  have ht' : T.card + S.card = B.card := card_sdiff_add_card_eq_card hT
  omega

#print axioms Girth.return_length

end
end RailBridge.FactorSwap
