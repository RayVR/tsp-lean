import ManyPairs.Length
import RegularGraphPoint

/-!
# A search on a connected subset of edges

Use a connected set A for the search. Use the full graph for parity.
Each edge outside A then occurs in one third of the rows.
-/

namespace RailBridge.Paired
open Finset Uniform FractionalCuts TSPRealTours
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- Lift the groups from the connected subgraph and keep their original edge labels. -/
theorem spanning_search (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A : Finset E) (ha : Connected g A) (r : V) (p : E → ℝ) :
    ∃ L : Finset (SearchGroup V E), SpanningGroups g r (univ.erase r) L ∧
      L.biUnion SearchGroup.edges = A ∧
      ∀ c ∈ L, ∀ e ∈ c.edges, p e ≤ p c.link := by
  let I := {e : E // e ∈ A}
  let G : I → V × V := fun e => g e.val
  have hloop : ∀ e, (G e).1 ≠ (G e).2 := fun e => hl e.val
  have hconn : Connected G univ := by
    intro f hf u v
    exact ha f (fun e he => hf ⟨e, he⟩ (mem_univ _)) u v
  have hjoin : Joins G univ (insert r (univ.erase r)) := by
    rw [insert_erase (mem_univ r)]
    intro u _ v _ f hf
    apply hconn f
    intro e _
    exact hf e (by simp [inside])
  obtain ⟨K,hK,hk⟩ := search_priority hloop (fun e => p e.val) (not_mem_erase r univ) hjoin
  let liftGroup (c : SearchGroup V I) : SearchGroup V E :=
    ⟨c.center, c.link.val, c.edges.image Subtype.val⟩
  have hlift : Function.Injective liftGroup := by
    rintro ⟨c, l, B⟩ ⟨d, k, C⟩ h
    simp only [liftGroup, SearchGroup.mk.injEq] at h ⊢
    exact ⟨h.1, Subtype.ext h.2.1,
      Finset.image_injective Subtype.val_injective h.2.2⟩
  let L := K.image liftGroup
  refine ⟨L, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ hlift, hK.size]
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      constructor
      · exact mem_image_of_mem Subtype.val (hK.incident d hd).1
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have hs := (hK.incident d hd).2 hi
      simpa [G, star] using hs
    · intro c hc d hd hcd
      obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
      obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
      have hne : c' ≠ d' := fun h => hcd (congrArg liftGroup h)
      have hdis := hK.blocks hc' hd' hne
      change Disjoint (c'.edges.image Subtype.val) (d'.edges.image Subtype.val)
      rw [Finset.disjoint_left]
      intro e hec hed
      obtain ⟨i, hic, hi⟩ := mem_image.mp hec
      obtain ⟨j, hjd, hj⟩ := mem_image.mp hed
      have hij : i = j := Subtype.val_injective (hi.trans hj.symm)
      exact Finset.disjoint_left.mp hdis hic (hij ▸ hjd)
    · intro x hx
      obtain ⟨c, hc, hcx, hlink⟩ := hK.parent x hx
      refine ⟨liftGroup c, mem_image_of_mem liftGroup hc, hcx, ?_⟩
      simpa [G, star] using hlink
    · intro f hf x hx
      apply hK.connect f
      · intro c hc
        obtain ⟨e, he, hflat⟩ := hf (liftGroup c) (mem_image_of_mem liftGroup hc)
        obtain ⟨i, hi, rfl⟩ := mem_image.mp he
        exact ⟨i, hi, hflat⟩
      exact hx
  · ext e
    constructor
    · intro he
      obtain ⟨c, hc, hec⟩ := mem_biUnion.mp he
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      obtain ⟨i, _, rfl⟩ := mem_image.mp hec
      exact i.property
    · intro he
      let i : I := ⟨e, he⟩
      have hi : i ∈ K.biUnion SearchGroup.edges := by
        rw [hK.cover, insert_erase (mem_univ r)]
        simp [inside]
      obtain ⟨c, hc, hic⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨liftGroup c, mem_image_of_mem liftGroup hc,
        mem_image.mpr ⟨i, hic, rfl⟩⟩
  · intro c hc e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact hk d hd i hi

#print axioms spanning_search

omit [Fintype V] in
/-- Each search link has maximum priority in its group.
If the edges above a threshold are a matching, each of them is a link. -/
theorem SpanningGroups.discount {r : V} {U : Finset V} {L : Finset (SearchGroup V E)}
    (h : SpanningGroups g r U L) {A D : Finset E} (hall : L.biUnion SearchGroup.edges = A)
    (hd : SearchQuota g r L D) (p : E → ℝ) (hp : ∀ c ∈ L, ∀ e ∈ c.edges, p e ≤ p c.link)
    {b : ℝ} (hm : ∀ v, ((star g v ∩ A).filter fun e => b < p e).card ≤ 1)
    (e : E) (hD : e ∈ D) (hA : e ∈ A) : p e ≤ b := by
  by_contra! he
  obtain ⟨c,hc,hec⟩ := mem_biUnion.mp (hall.symm ▸ hA : e ∈ L.biUnion SearchGroup.edges)
  have hint : c.edges ⊆ star g c.center ∩ A := by
    refine subset_inter (h.incident c hc).2 ?_
    rw [← hall]
    exact subset_biUnion_of_mem SearchGroup.edges hc
  have eq := card_le_one.mp (hm c.center) e (mem_filter.mpr ⟨hint hec,he⟩)
    c.link (mem_filter.mpr ⟨hint (h.incident c hc).1, he.trans_le (hp c hc e hec)⟩)
  exact (hd c hc).1 (eq ▸ hD)

#print axioms SpanningGroups.discount

omit [Fintype V] in
theorem SpanningGroups.low_outside {r : V} {U : Finset V} {L : Finset (SearchGroup V E)}
    (h : SpanningGroups g r U L) {A : Finset E} (hall : L.biUnion SearchGroup.edges = A) :
    ∃ D : Finset E, Aᶜ ⊆ D ∧ SearchQuota g r L D := by
  obtain ⟨D,hd⟩ := h.low_many
  refine ⟨D ∪ Aᶜ,subset_union_right,?_⟩
  intro c hc
  have hs : c.edges ⊆ A := by rw [← hall]; exact subset_biUnion_of_mem SearchGroup.edges hc
  have hint : (D ∪ Aᶜ) ∩ c.edges = D ∩ c.edges := by
    ext e
    by_cases he : e ∈ c.edges
    · simp [he,hs he]
    simp [he]
  refine ⟨?_,by rw [hint]; exact (hd c hc).2⟩
  simpa only [mem_union,mem_compl,hs (h.incident c hc).1,not_true_eq_false,or_false]
    using (hd c hc).1

#print axioms SpanningGroups.low_outside

/-- An edge outside the search can give a credit if its price exceeds twice the base price. -/
theorem outside_reserve {R D B : Finset E} (hd : Disjoint R D) (hB : B ⊆ D)
    (hc : 2 * R.card + 2 ≤ D.card + B.card) (w z : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hz : ∀ e ∉ B, 0 ≤ z e)
    (hhi : ∀ e ∈ R, 2 * w e ≤ 2 * b + z e)
    (hlo : ∀ e ∈ D, (if e ∈ B then 2 * b else b) ≤ w e + z e) :
    2 * (∑ e ∈ R, w e) - (∑ e ∈ D, w e) + 2 * b ≤ ∑ e, z e := by
  have hu := sum_le_sum (s := R) hhi
  have hv := sum_le_sum (s := D) hlo
  have hsum :
      (∑ e ∈ D, if e ∈ B then 2 * b else b) =
        (D.card : ℝ) * b + (B.card : ℝ) * b := by
    rw [sum_congr rfl fun e _ => show (if e ∈ B then 2 * b else b) =
      b + if e ∈ B then b else 0 by split <;> ring]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter,
      filter_mem_eq_inter, inter_eq_right.mpr hB, sum_const, nsmul_eq_mul]
  have hadd : (∑ e ∈ R, z e) + ∑ e ∈ D, z e ≤ ∑ e, z e := by
    rw [← sum_union hd]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro e _ he
    exact hz e fun heB => he (mem_union_right R (hB heB))
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hu
  rw [hsum, sum_add_distrib] at hv
  have hc' : 2 * (R.card : ℝ) + 2 ≤ D.card + B.card := by
    exact_mod_cast hc
  linarith only [hu, hv, hadd, mul_le_mul_of_nonneg_right hc' hb]

#print axioms outside_reserve


/-- Only edges in A can require two copies. All edges outside A have frequency one third.
The search can use lower prices on a matching. Each omitted edge gives a credit
for the amount above twice the base price. -/
theorem mincut_search_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (A : Finset E) (ha : Connected g A)
    (w z : E → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ e ∈ A, 0 ≤ z e)
    (hlo : ∀ e ∉ A, 2 * b ≤ w e + z e)
    (hm : ∀ v, ((star g v ∩ A).filter fun e => w e + z e < b).card ≤ 1)
    (hhi : ∀ e ∈ A, 2 * w e ≤ 2 * b + z e ∨
      ∃ d ∈ A, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2 * b ≤
        2 * (∑ e, w e) + ∑ e, z e := by
  let r := Classical.arbitrary V
  obtain ⟨L,h,hall,hp⟩ := spanning_search g hl A ha r (fun e => -(w e + z e))
  obtain ⟨D,hout,hd⟩ := h.low_outside hall
  have h2 : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f :=
    fun f hn => le_trans (by decide) (hc f hn)
  have hmin (K : Finset E) (hk : 0 < K.card) (hk' : K.card ≤ 3) (f : V → Bool) :
      (univ.filter fun e => f (g e).1 ≠ f (g e).2) ≠ K := by
    intro heq
    obtain ⟨e,he⟩ := card_pos.mp hk
    have he' : e ∈ univ.filter fun e => f (g e).1 ≠ f (g e).2 := heq.symm ▸ he
    have hcut := hc f ⟨_,_,(mem_filter.mp he').2⟩
    have hcard : boundary g f = K.card := by
      rw [← heq]
      simp only [boundary,card_filter,ne_eq,jump,ite_not]
    omega
  obtain ⟨q,hq,X,he,hh,hf⟩ := h.many_rows hl h2 hd (Subset.refl D)
    (fun f heq e _ => by
      by_contra hn
      have := hc f ⟨_,_,hn⟩
      omega)
    (fun _ _ _ M _ hm => hmin M (by omega) (by omega))
    (fun _ _ _ M _ hm e _ hn => hmin (insert e M)
      (by rw [card_insert_of_not_mem hn]; omega) (by rw [card_insert_of_not_mem hn]; omega))
  have hcut := h.reserve hl (star_lower h2) hall hout hd
  have hdeg (v) : 4 - (star g v).card = 0 := Nat.sub_eq_zero_of_le (star_lower hc v)
  simp only [hdeg,sum_const_zero,add_zero] at hcut
  have hdis := high_single hd
  have hcharge := outside_reserve hdis hout hcut w z hb
    (fun e hn => hz e (by simpa using hn))
    (by
      intro e hsingle
      have hmem : e ∈ A := by
        by_contra hn
        exact disjoint_left.mp hdis hsingle (hout (mem_compl.mpr hn))
      apply (hhi e hmem).resolve_right
      rw [← hall]
      exact h.single_no_parallel hsingle)
    (by
      intro e he
      by_cases hi : e ∈ A
      · have hm' : ∀ v, ((star g v ∩ A).filter fun e => -b < -(w e + z e)).card ≤ 1 :=
          fun v => by simpa only [neg_lt_neg_iff] using hm v
        have := h.discount hall hd _ hp hm' e he hi
        simpa [hi] using this
      simpa [hi] using hlo e hi)
  obtain ⟨i,hi⟩ := low_cost_row hq hdis hf w hcharge
  exact ⟨_,_,he i,hh i,hi⟩

#print axioms mincut_search_cost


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
  let w (e : E) := c (g e).1 (g e).2
  let z (e : E) := if e ∈ A then 0 else 2*b - w e
  obtain ⟨X,F,he,hc,hcost⟩ := mincut_search_cost g hl hg.cuts A ha w z hb
    (fun e h => by simp [z,h])
    (fun e h => by simp [z,h])
    (by
      intro v
      apply le_trans _ (hm v)
      apply card_le_card
      intro e h
      obtain ⟨he,hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨he,by simpa [z,(mem_inter.mp he).2,w] using hlt⟩)
    (by
      intro e he
      refine (hhi e he).imp_left (fun h => ?_)
      simp only [z,he,if_true,add_zero,w]
      linarith)
  have hz : (∑ e, z e) = -(∑ e ∈ Aᶜ, (w e - 2*b)) := by
    rw [← sum_add_sum_compl A z,sum_eq_zero (s := A) (f := z) (fun e h => if_pos h),zero_add,
      ← sum_neg_distrib]
    exact sum_congr rfl fun e h => by simp [z,mem_compl.mp h]
  obtain ⟨l,ht,hwalk⟩ := parity_completion_tour o he hc
  refine ⟨l,ht,?_⟩
  rw [hz] at hcost
  unfold w at hcost
  rw [graphPoint_cost 4 g c cs]
  push_cast
  linarith only [hcost,hwalk c cs cz ct]

#print axioms matching_price_tour

end
end RailBridge.Paired
