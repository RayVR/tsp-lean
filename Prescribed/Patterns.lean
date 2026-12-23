import Prescribed.Four
import Prescribed.Empty

/-!
# Prescribed patterns at a vertex of a quartic atom

For any even subset of the four incident edges, every row uses that subset.
Each row connects all other vertices without the specified vertex.
The mean charge at each other vertex is at most one.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}


private theorem inside_patterns (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    {T : Finset V} (ht : T ⊆ univ.filter (Touch g r)) (he : Even T.card) :
    ∃ q : ℕ, 0 < q ∧ ∃ X F : Fin (3*q) → Finset E,
      (∀ i, Disjoint (X i ∪ F i) (star g r)) ∧
      (∀ i, ∀ z : V → ZMod 2, (∑ e ∈ X i, (z (g e).1 + z (g e).2)) =
        ∑ v ∈ T, z v) ∧
      (∀ i, Joins g (X i ∪ F i) (univ.erase r)) ∧
      ((∑ i, ((X i).card + 2 * (F i).card)) + q ≤
        q * (2 * (univ \ star g r).card + portCharge T.card)) ∧
      ∀ v ≠ r, (∑ i, portCharge ((X i ∩ star g v).card +
        if v ∈ T then 1 else 0)) ≤ 3*q := by
  have hc := contacts_card hg hl h6 hn r
  have hle := (card_le_card ht).trans_eq hc
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp
    (show 1 < (univ.filter (Touch g r)).card by omega)
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hcases : T.card = 0 ∨ T.card = 2 ∨ T.card = 4 := by
    rw [Nat.even_iff] at he
    omega
  rcases hcases with h|h|h
  · rw [card_eq_zero.mp h]
    obtain ⟨q,hq,X,F,hr,hev,hj,hc,hf⟩ := empty_terminal_atoms hg hl h6 hn hx'
    refine ⟨q,hq,X,F,hr,fun i z => by simpa using hev i z,hj,?_,?_⟩
    · rw [card_empty,show portCharge 0 = 3 by decide]
      rw [Nat.mul_add] at hc ⊢
      omega
    · simpa [portCharge] using hf
  · obtain ⟨u,v,huv,hT⟩ := card_eq_two.mp h
    subst T
    have hu := (mem_filter.mp (ht (mem_insert_self u {v}))).2
    have hv := (mem_filter.mp (ht (mem_insert_of_mem (mem_singleton_self v)))).2
    obtain ⟨S,D,_,hdis,_,hcnt,_,q,hq,X,hr,hpar,hj,hp,hf⟩ :=
      prescribed_walks hg hl h6 hn hu hv huv
    have hs := (disjoint_union_left.mp hdis).1
    refine ⟨q,hq,X,fun i => S \ X i,
      fun i => disjoint_union_left.mpr ⟨hr i,hs.mono_left sdiff_subset⟩,
      fun i z => by rw [hpar,sum_pair huv],hj,?_,?_⟩
    · have hcost := hp (fun _ => 1)
      simp only [sum_const,nsmul_eq_mul,mul_one,hcnt] at hcost
      push_cast at hcost
      rw [h,show portCharge 2 = 0 by decide,add_zero]
      apply le_of_eq
      apply Nat.cast_injective (R := ℝ)
      push_cast
      linarith only [hcost]
    · simpa only [portCharge,mem_insert,mem_singleton] using hf
  · have ht' := eq_of_subset_of_card_le ht (le_of_eq (hc.trans h.symm))
    rw [ht']
    obtain ⟨q,hq,X,F,hr,hp,hj,hb,hf⟩ := four_terminal_atoms hg hl h6 hn hx' hy' hxy
    refine ⟨q,hq,X,F,hr,hp,hj,?_,hf⟩
    rw [hc,show portCharge 4 = 2 by decide]
    rw [Nat.mul_add] at hb ⊢
    omega


omit [Fintype V] in
private theorem pattern_contact_count (hl : ∀ e, (g e).1 ≠ (g e).2)
    {v : V} (hv : v ≠ r) {P : Finset E} (hp : P ⊆ star g r)
    (hs : (star g r ∩ star g v).card ≤ 1) :
    (P ∩ star g v).card = if v ∈ P.image (otherEnd g r) then 1 else 0 := by
  have ht : (P ∩ star g v).Nonempty ↔ v ∈ P.image (otherEnd g r) := by
    constructor
    · rintro ⟨e,he⟩
      obtain ⟨h₁,h₂⟩ := mem_inter.mp he
      refine mem_image.mpr ⟨e,h₁,?_⟩
      rcases star_inter_ends hv.symm (mem_inter.mpr ⟨hp h₁,h₂⟩) with
        ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [otherEnd,ha,hb,hv]
    rintro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact ⟨e,mem_inter.mpr ⟨he,(other_inter hl (hp he)).2⟩⟩
  simp only [← ht,← card_pos]
  have := (card_le_card (inter_subset_inter hp (Subset.refl (star g v)))).trans hs
  split <;> omega

/-- Each pattern has one law for internal length and all other boundary charges. -/
theorem prescribed_patterns (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (r : V) :
    ∀ P : Finset E, P ⊆ star g r → Even P.card →
    ∃ q : ℕ, 0 < q ∧ ∃ Y F : Fin (3*q) → Finset E,
      (∀ i, EvenState g (Y i)) ∧
      (∀ i, Y i ∩ star g r = P) ∧
      (∀ i, Disjoint (F i) (star g r)) ∧
      (∀ i, Away g r (Y i ∪ F i)) ∧
      ((∑ i, ((Y i \ star g r).card + 2 * (F i).card)) + q ≤
        q * (2 * (univ \ star g r).card + portCharge P.card)) ∧
      ∀ v ≠ r, (∑ i, portCharge (Y i ∩ star g v).card) ≤ 3*q := by
  intro P hp he
  let T := P.image (otherEnd g r)
  have ht : T ⊆ univ.filter (Touch g r) := by
    rw [← contact_image hl r]
    exact image_subset_image hp
  have hc : T.card = P.card := card_image_of_injOn
    ((contact_inj hg hl h6 hn r).mono (show (P : Set E) ⊆ star g r from hp))
  obtain ⟨q,hq,X,F,hr,hz,hj,hb,hv⟩ := inside_patterns hg hl h6 hn ht (hc.symm ▸ he)
  have hxr i := (disjoint_union_left.mp (hr i)).1
  have hd i := (hxr i).mono_right hp
  refine ⟨q,hq,fun i => X i ∪ P,F,?_,?_,fun i => (disjoint_union_left.mp (hr i)).2,?_,?_,?_⟩
  · intro i z
    rw [sum_union (hd i),hz,parity_at_root hg hl h6 hn hp he]
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
  · intro i
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hxr i),empty_union,
      inter_eq_left.mpr hp]
  · intro i f hf u v hu hv
    apply hj i u (by simp [hu]) v (by simp [hv]) f
    intro e he'
    obtain ⟨ha,hi⟩ := mem_inter.mp he'
    obtain ⟨hl',hr'⟩ := mem_inside.mp hi
    refine hf e ?_ (mem_erase.mp hl').1 (mem_erase.mp hr').1
    exact (union_subset_union subset_union_left (Subset.refl (F i))) ha
  · have heq i : (X i ∪ P) \ star g r = X i := by
      rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (hxr i),
        sdiff_eq_empty_iff_subset.mpr hp,union_empty]
    simp only [heq]
    rwa [hc] at hb
  · intro v hvr
    have heq i : ((X i ∪ P) ∩ star g v).card =
        (X i ∩ star g v).card + if v ∈ T then 1 else 0 := by
      rw [union_inter_distrib_right,card_union_of_disjoint
        ((hd i).mono inter_subset_left inter_subset_left),
        pattern_contact_count hl hvr hp (SixCuts.simple hg h6 hn _ _ hvr.symm)]
    simp only [heq]
    exact hv v hvr

#print axioms prescribed_patterns

end
end RailBridge.Paired
