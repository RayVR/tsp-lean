import ManyPairs.RateSearch
import ManyPairs.SearchJoin
import Prescribed.Tree
import RegularGraphPoint

/-!
# Local prices and substitutions on quartic graphs

The edges of price at most b can have arbitrarily many components.
Select a matching among them for prices below b.
The thresholds 2b and 3b apply to atoms. The bound on a connected search set
also applies to quartic graphs with proper minimum cuts.
-/

namespace RailBridge.Paired
open Finset Uniform FractionalCuts TSPRealTours
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- The cheap edges can miss three vertices when the other prices are at least 3b. -/
private theorem loopless_price_walk (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (P : Finset E) (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ e ∈ P, w e ≤ b) (hm : ∀ v, ((star g v).filter fun e => w e < b).card ≤ 1)
    (hd : (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3)
    (hw : ∀ e ∉ P, 2*b ≤ w e)
    (hcase : (∀ v, 2 ≤ (star g v ∩ P).card) ∨ ∀ e ∉ P, 3*b ≤ w e) :
    PaidWalks g w 0 := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let W (e : E) := if e ∈ P then 0 else w e - b
  have hnw (e) : 0 ≤ W e := by
    unfold W
    split
    · exact le_rfl
    next he => linarith only [hw e he,hb]
  obtain ⟨A,hPA,ha,hbalance⟩ := weighted_search_join hl hg h6 P hd W hnw
  have ht (S : Finset E) (h : ∀ e ∈ S, e ∉ P) :
      (∑ e ∈ S, W e) = ∑ e ∈ S, (w e - b) := sum_congr rfl fun e he => if_neg (h e he)
  rw [ht (A \ P) (fun _ h => (mem_sdiff.mp h).2),
    ht Aᶜ (fun _ h hP => mem_compl.mp h (hPA hP))] at hbalance
  have hfinish (r : V) (H : Finset E) (a u : ℕ) (hh : H ⊆ Aᶜ)
      (hr : 2 ≤ (star g r ∩ A).card → star g r \ A ⊆ H)
      (ha0 : 0 < a) (hu : u ≤ a) (hu2 : a ≤ 2*u)
      (hdeg : 2*a ≤ 3*u ∨ ∀ v, 2 ≤ (star g v ∩ A).card)
      (hparam : (a = 2 ∧ u = 1 ∧ H ⊆ Aᶜ ∧ H.card ≤ 2) ∨
        (a = 3 ∧ u = 2 ∧ H = ∅ ∧ ∀ e ∉ A, 3*b ≤ w e)) :
      PaidWalks g w 0 := by
    intro s hs
    obtain ⟨z,hi,ho,hz⟩ := rate_price_weights hPA hb w hp hw hbalance hparam
    obtain ⟨X,F,hl',he,hc,hcst⟩ := atom_search_cost hg hl A ha r H hh hr a u
      ha0 hu hu2 (fun _ => ⟨h6,hn⟩) hdeg w z hb (fun e h => ⟨(hi e h).1,.inl (hi e h).2⟩)
      (fun v =>
        (card_le_card (filter_subset_filter _ inter_subset_left)).trans (hm v)) ho s hs
    exact ⟨X,F,hl',he,hc,by linarith only [hcst,hz]⟩
  by_cases hmid : ∀ v, 2 ≤ (star g v ∩ A).card
  · let r := Classical.arbitrary V
    have hh : star g r \ A ⊆ Aᶜ := fun _ he => mem_compl.mpr (mem_sdiff.mp he).2
    refine hfinish r _ 2 1 hh (fun _ => Subset.rfl) (by decide) (by decide)
      (by decide) (.inr hmid) (.inl ⟨rfl,rfl,hh,?_⟩)
    have hcard := card_sdiff_add_card_inter (star g r) A
    rw [hg.degree] at hcard
    have := hmid r
    omega
  obtain ⟨r,hr⟩ := not_forall.mp hmid
  have h3 := hcase.resolve_left (fun h => hr ((h r).trans (card_le_card (inter_subset_inter
    (Subset.refl _) hPA))))
  exact hfinish r ∅ 3 2 (empty_subset _) (fun h => (hr h).elim) (by decide) (by decide)
    (by decide) (.inl (by decide)) (.inr ⟨rfl,rfl,rfl,fun e he => h3 e (mt (fun h => hPA h) he)⟩)

omit [Fintype V] in
theorem trimmed_star_inter (P : Finset E) (v : V) :
    (star (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.val) v ∩
      univ.filter (fun e : {e : E // (g e).1 ≠ (g e).2} => e.val ∈ P)).card =
      (star g v ∩ P).card := by
  let D := {e : E // (g e).1 ≠ (g e).2}
  let G := fun e : D => g e.val
  let Q := univ.filter fun e : D => e.val ∈ P
  have hQ (e : D) : e ∈ Q ↔ e.val ∈ P := by simp [Q]
  have hs : (star G v).image Subtype.val = star g v := star_trim_image v
  change (star G v ∩ Q).card = _
  rw [← card_image_of_injective _ Subtype.val_injective, ← hs]
  congr 1
  ext e
  simp only [mem_image,mem_inter,hQ]
  constructor
  · rintro ⟨d,⟨h,h'⟩,rfl⟩
    exact ⟨⟨d,h,rfl⟩,h'⟩
  · rintro ⟨⟨d,h,rfl⟩,h'⟩
    exact ⟨d,⟨h,h'⟩,rfl⟩

#print axioms trimmed_star_inter

theorem exterior_loop_zero {S : Finset V} {c : V → V → ℝ} (cz : ∀ i, c i i = 0)
    (e : E) (he : (sideGraph g Sᶜ e).1 = (sideGraph g Sᶜ e).2) :
    (if e ∈ inside g S then 0 else c (g e).1 (g e).2) = 0 := by
  split
  · rfl
  next h =>
    have heq : (g e).1 = (g e).2 := by
      by_cases h₁ : (g e).1 ∈ S <;> by_cases h₂ : (g e).2 ∈ S <;>
        simp [sideGraph,sideVertex,h₁,h₂] at he h ⊢
      exact he
    rw [heq,cz]

#print axioms exterior_loop_zero

/-- Restore zero-price loops after a contraction. -/
theorem local_price_walk (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (h6 : SixCuts g)
    (P : Finset E) (w : E → ℝ) (hl : ∀ e, (g e).1 = (g e).2 → w e = 0)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ e ∈ P, w e ≤ b) (hm : ∀ v, ((star g v).filter fun e => w e < b).card ≤ 1)
    (hd : (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3)
    (hw : ∀ e ∉ P, 2*b ≤ w e)
    (hcase : (∀ v, 2 ≤ (star g v ∩ P).card) ∨ ∀ e ∉ P, 3*b ≤ w e) :
    PaidWalks g w 0 := by
  let D := {e : E // (g e).1 ≠ (g e).2}
  let G := fun e : D => g e.val
  let Q := univ.filter fun e : D => e.val ∈ P
  have hQ (e : D) : e ∈ Q ↔ e.val ∈ P := by simp [Q]
  have hcard (v : V) : (star G v ∩ Q).card = (star g v ∩ P).card :=
    trimmed_star_inter P v
  apply paid_of_trim hl
  refine loopless_price_walk hn (trim_quartic hg) (fun e => e.property)
    (fun T hT hT' => by rw [boundary_trim]; exact h6 T hT hT') Q (fun e => w e.val) hb
    (fun e he => hp _ ((hQ e).mp he)) ?_
    (by
      refine le_trans (card_le_card ?_) hd
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(hcard v).symm.trans (mem_filter.mp hv).2⟩)
    (fun e he => hw _ (mt (hQ e).mpr he)) ?_
  · intro v
    rw [← card_image_of_injective _ Subtype.val_injective]
    apply le_trans _ (hm v)
    apply card_le_card
    rintro e he
    obtain ⟨d,hd',rfl⟩ := mem_image.mp he
    rw [← star_trim_image (g := g) v]
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hd').1,(mem_filter.mp hd').2⟩
  · exact hcase.imp (fun h v => by rw [hcard]; exact h v)
      (fun h e he => h _ (mt (hQ e).mpr he))

#print axioms local_price_walk

/-- With no further substitutions, retain the reserve in the tour bound. -/
theorem PaidWalks.tour [Nontrivial V] {c : V → V → ℝ} {t : ℝ}
    (h : PaidWalks g (fun e => c (g e).1 (g e).2) t)
    (o : V) (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + t ≤ 4 * objective c (graphPoint 4 g) := by
  obtain ⟨X,F,_,he,hc,hcost⟩ := h (fun _ => 0) (fun _ => le_rfl)
  simp only [zero_mul,sum_const_zero,add_zero] at hcost
  obtain ⟨l,ht,hwalk⟩ := parity_completion_tour o he hc
  refine ⟨l,ht,?_⟩
  rw [graphPoint_cost 4 g c cs]
  push_cast
  linarith only [hcost,hwalk c cs cz ct]

#print axioms PaidWalks.tour

/-- A local test on the prices gives a tour within four thirds of the half-edge point. -/
theorem local_price_tour (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (h6 : SixCuts g)
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (P : Finset E) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ e ∈ P, c (g e).1 (g e).2 ≤ b)
    (hm : ∀ v, ((star g v).filter fun e => c (g e).1 (g e).2 < b).card ≤ 1)
    (hd : (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3)
    (hw : ∀ e ∉ P, 2*b ≤ c (g e).1 (g e).2)
    (hcase : (∀ v, 2 ≤ (star g v ∩ P).card) ∨ ∀ e ∉ P, 3*b ≤ c (g e).1 (g e).2) :
    ∃ l, IsTour o l ∧ pathCost c o l o ≤ 4/3 * objective c (graphPoint 4 g) := by
  have h := local_price_walk hn hg h6 P (fun e => c (g e).1 (g e).2)
    (fun e he => by simp only [he,cz]) hb hp hm hd hw hcase
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l,ht,hl⟩ := h.tour o cs cz ct
  exact ⟨l,ht,by linarith only [hl]⟩

#print axioms local_price_tour

/-- The search set can contain parallel edges of any price.
A matching in that set can have prices below the base. -/
theorem matching_price_walk [Nontrivial V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A : Finset E) (ha : Connected g A)
    (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ v, ((star g v ∩ A).filter fun e => w e < b).card ≤ 1)
    (hhi : ∀ e ∈ A, w e ≤ b ∨ ∃ d ∈ A, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    PaidWalks g w (2*b + ∑ e ∈ Aᶜ, (w e - 2*b)) := by
  let z (e : E) := if e ∈ A then 0 else 2*b - w e
  have hz : (∑ e, z e) = -(∑ e ∈ Aᶜ, (w e - 2*b)) := by
    rw [← sum_add_sum_compl A z,sum_eq_zero (s := A) (f := z) (fun e h => if_pos h),zero_add,
      ← sum_neg_distrib]
    exact sum_congr rfl fun e h => by simp [z,mem_compl.mp h]
  rw [← sub_neg_eq_add, ← hz]
  refine atom_search_cost hg hl A ha (Classical.arbitrary V) Aᶜ Subset.rfl
    (fun _ _ he => mem_compl.mpr (mem_sdiff.mp he).2) 1 1 (by decide) le_rfl
    (by decide) (fun h => (lt_irrefl _ h).elim) (.inl (by decide)) w z hb ?_ hm ?_
  · intro e he
    simp only [z,he,if_true,le_refl,true_and,add_zero]
    exact (hhi e he).imp_left (fun h => by linarith)
  · intro e he
    simp [he,z]
    linarith

#print axioms matching_price_walk

/-- The edges below b can be a matching. Edges above b that have a parallel
copy in the search need no charge. The remaining edges pay for the search. -/
theorem matching_price_tour [Nontrivial V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A : Finset E) (ha : Connected g A)
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    {b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ v, ((star g v ∩ A).filter fun e => c (g e).1 (g e).2 < b).card ≤ 1)
    (hhi : ∀ e ∈ A, c (g e).1 (g e).2 ≤ b ∨
      ∃ d ∈ A, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    ∃ l, IsTour o l ∧
      3 * pathCost c o l o + 2*b + (∑ e ∈ Aᶜ, (c (g e).1 (g e).2 - 2*b)) ≤
        4 * objective c (graphPoint 4 g) := by
  have h := matching_price_walk hg hl A ha (fun e => c (g e).1 (g e).2) hb hm hhi
  simpa only [add_assoc] using h.tour o cs cz ct

#print axioms matching_price_tour

/-- Substitute an arbitrary tree of atoms into a graph with local price bounds.
The four cut edges retain their original prices in the exterior. -/
theorem nested_price_tour [Nontrivial V] {S : Finset V} (s : S) (a : ↥(Sᶜ))
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    {d : ℝ} (hi : AtomPricing (sideGraph g S) none
      (fun e => if e ∈ inside g S then c (g e).1 (g e).2 else 0) d)
    (hn : 4 ≤ Fintype.card (Option ↥(Sᶜ)))
    (hg : Quartic (sideGraph g Sᶜ)) (h6 : SixCuts (sideGraph g Sᶜ))
    (P : Finset E) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ e ∈ P, e ∉ inside g S → c (g e).1 (g e).2 ≤ b)
    (hm : ∀ v, ((star (sideGraph g Sᶜ) v).filter
      fun e => c (g e).1 (g e).2 < b).card ≤ 1)
    (hd : (univ.filter fun v => (star (sideGraph g Sᶜ) v ∩ P).card = 0).card ≤ 3)
    (hw : ∀ e ∉ P, e ∉ inside g S → 2*b ≤ c (g e).1 (g e).2)
    (hcase : (∀ v, 2 ≤ (star (sideGraph g Sᶜ) v ∩ P).card) ∨
      ∀ e ∉ P, e ∉ inside g S → 3*b ≤ c (g e).1 (g e).2) :
    ∃ l, IsTour o l ∧ pathCost c o l o ≤ 4/3 * objective c (graphPoint 4 g) := by
  let w (e : E) := if e ∈ inside g S then 0 else c (g e).1 (g e).2
  have hloop (e) (he : (sideGraph g Sᶜ e).1 = (sideGraph g Sᶜ e).2) : w e = 0 :=
    exterior_loop_zero cz e he
  have hoff (v) (e) (he : e ∈ star (sideGraph g Sᶜ) v) : e ∉ inside g S := by
    intro hi'
    obtain ⟨h₁,h₂⟩ := mem_inside.mp hi'
    simp [star,sideGraph,sideVertex,h₁,h₂] at he
  have hcard (v) : star (sideGraph g Sᶜ) v ∩ (P ∪ inside g S) =
      star (sideGraph g Sᶜ) v ∩ P := by
    ext e
    simp only [mem_inter,mem_union]
    exact and_congr_right fun h => or_iff_left (hoff v e h)
  have ho : PaidWalks (sideGraph g Sᶜ) w 0 := by
    refine local_price_walk hn hg h6 (P ∪ inside g S) w hloop hb ?_ ?_
      (by simpa only [hcard] using hd) ?_ ?_
    · intro e he
      unfold w
      split
      · exact hb
      next h => exact hp e ((mem_union.mp he).resolve_right h) h
    · intro v
      apply le_trans _ (hm v)
      apply card_le_card
      intro e he
      obtain ⟨he,hlt⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he,by simpa only [w,if_neg (hoff v e he)] using hlt⟩
    · intro e he
      simp only [mem_union,not_or] at he
      simpa only [w,if_neg he.2] using hw e he.1 he.2
    · refine hcase.imp (fun h v => by rw [hcard]; exact h v) ?_
      intro h e he
      simp only [mem_union,not_or] at he
      simpa only [w,if_neg he.2] using h e he.1 he.2
  obtain ⟨hd',hi'⟩ := hi.charged
  have h := PaidWalks.splice (w := fun e => c (g e).1 (g e).2) s a hd' hi' ho
  obtain ⟨l,ht,hl⟩ := h.tour o cs cz ct
  exact ⟨l,ht,by linarith only [hl]⟩

#print axioms nested_price_tour

end
end RailBridge.Paired
