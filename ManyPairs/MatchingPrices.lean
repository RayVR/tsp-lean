import ManyPairs.MatchingRates
import ManyPairs.MatchingSplit
import ManyPairs.RateTours

/-!
# A retained subgraph with arbitrary prices on a matching

Keep all discounts. The links above the base price can use at most
half the total price increase. Only these links need an extra allowance.
-/

namespace RailBridge.Paired
open Finset Uniform FractionalCuts TSPRealTours
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {C A : Finset E}

/-- Omitted edges have frequency zero. Each vertex still has mean charge at most one. -/
theorem retained_walk [Nontrivial V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hdeg : ∀ v, 3 ≤ (star g v ∩ C).card)
    (hCA : C ⊆ A)
    (hmin : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      2 ≤ (A.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (h2 : ∀ f : V → Bool,
      (A.filter fun e => f (g e).1 ≠ f (g e).2).card = 2 →
      ∀ e ∈ A, f (g e).1 ≠ f (g e).2 → e ∉ C)
    (h3 : ∀ (f : V → Bool) v (M : Finset E), M ⊆ star g v → M ⊆ A →
      M.card = 2 → ∀ e ∈ A, e ∉ M →
      (A.filter fun d => f (g d).1 ≠ f (g d).2) = insert e M →
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) → e ∉ C)
    (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ e ∈ C, w e = b)
    (hle : ∀ e ∉ A, b ≤ w e)
    (hprice : 2 * (∑ e ∈ A, max (w e - b) 0) ≤ ∑ e, max (w e - b) 0) :
    PaidWalks g w (2*b) := by
  have ha : Connected g A := by
    intro f hf x y
    by_contra hne
    have ht := hmin f ⟨x,y,hne⟩
    have hempty : (A.filter fun e => f (g e).1 ≠ f (g e).2) = ∅ :=
      filter_eq_empty_iff.mpr (fun e he hn => hn (hf _ he))
    rw [hempty,card_empty] at ht
    omega
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun v => (star g v ∩ A).card) univ_nonempty
  let score (e) : ℝ := if e ∈ C then 0 else 1
  obtain ⟨L,h,hall,hpri⟩ := spanning_search g hl A ha r score
  obtain ⟨D,hout,hd⟩ := h.low_outside hall
  obtain ⟨B,hBD,hBA,hcount,hroot⟩ :=
    h.retained_quota hg hl hall hd hout (fun v => hr v (mem_univ _))
  have hlow (e : E) (he : e ∈ B) (heA : e ∈ A) : e ∈ C := by
    have hm (v : V) : ((star g v ∩ A).filter fun e => 0 < score e).card ≤ 1 := by
      have ht : ((star g v ∩ A).filter fun e => 0 < score e) ⊆ star g v \ C := by
        intro d hd'
        obtain ⟨hi,hh⟩ := mem_filter.mp hd'
        exact mem_sdiff.mpr ⟨(mem_inter.mp hi).1,fun hc => by simp [score,hc] at hh⟩
      have hc := card_sdiff_add_card_inter (star g v) C
      rw [hg.degree] at hc
      have := hdeg v
      exact (card_le_card ht).trans (by omega)
    have ht := h.discount hall hd _ hpri hm e (hBD he) heA
    by_contra hn
    norm_num [score,hn] at ht
  let p (e) := if e ∈ Aᶜ then 0 else if e ∈ B then 1 else 2
  have hp (e) (he : e ∉ D) : p e = 2 := by
    unfold p
    rw [if_neg (fun hn => he (hout hn)),if_neg (fun hn => he (hBD hn))]
  have hz (e) (he : e ∉ A) : p e = 0 := by simp [p,he]
  have hm (e) (he : e ∈ A) : p e = 1 ∨ p e = 2 := by
    unfold p
    rw [if_neg (show e ∉ Aᶜ by simpa using he)]
    split <;> simp
  have ht (e) (he : e ∈ A \ C) : p e = 2 := by
    obtain ⟨heA,heC⟩ := mem_sdiff.mp he
    have hn : e ∉ B := fun h => heC (hlow e h heA)
    simp [p,heA,hn]
  have hcross (f : V → Bool) (hn : PathSubtour.Nonconstant f) :
      ∃ e ∈ A, f (g e).1 ≠ f (g e).2 ∧ p e = 2 := by
    obtain ⟨c,hc,hf⟩ := h.link_crosses f hn
    have heA : c.link ∈ A := by rw [← hall]; exact mem_biUnion.mpr ⟨c,hc,(h.incident c hc).1⟩
    exact ⟨c.link,heA,hf,hp _ (hd c hc).1⟩
  have hex (v : V) : ∃ e ∈ star g v, p e = 2 := by
    obtain ⟨x,hx⟩ := exists_ne v
    obtain ⟨e,_,he,ht⟩ := hcross (fun x => decide (x = v)) ⟨x,v,by simp [hx]⟩
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,ht⟩
  have hcut := retained_rate_boundary hmin h2 p hz hm ht hcross
  have hstar (v) : 3 ≤ (star g v ∩ A).card :=
    (hdeg v).trans (card_le_card (inter_subset_inter (Subset.refl _) hCA))
  obtain ⟨q,hq,X,he,hconn,hf,hport⟩ :=
    h.many_rates hd p 1 hl (by decide) (by intro e; unfold p; split_ifs <;> decide)
      hcut hg hp (by intro e; unfold p; split_ifs <;> decide) hex
      (by
        intro M v hM hsize htop hcond f hfx
        by_cases hn : ∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y
        · exact retained_rate_pair hmin h2 h3 hg hdeg p hz hm ht M v hM hsize htop f hfx hn
        push_neg at hn
        exact h.retained_star hg hl hall hd hstar hBD hBA hroot p (fun _ => rfl)
          M v hM hsize hcond f hfx hn)
  let z (e) := if e ∈ A then 2 * max (w e - b) 0 else 2 * (b - w e)
  have hzsum : (∑ e, z e) ≤ 0 := by
    have hout' : (∑ e ∈ Aᶜ, z e) = -2 * ∑ e ∈ Aᶜ, max (w e - b) 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      have hn := mem_compl.mp he
      simp only [z, if_neg hn,max_eq_left (sub_nonneg.mpr (hle e hn))]
      ring
    have hin' : (∑ e ∈ A, z e) = 2 * ∑ e ∈ A, max (w e - b) 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ h => if_pos h
    rw [← sum_add_sum_compl A z,hout',hin']
    rw [← sum_add_sum_compl A (fun e => max (w e - b) 0)] at hprice
    linarith only [hprice]
  intro s hs
  have hdis := (high_single hd).mono_right hBD
  obtain ⟨i,hcost⟩ := rate_price_row (a := 1) (u := 0) (by decide)
    hdis hBA (empty_subset _) hcount hq (X := X) (by simpa [p] using hf) hb w z
    (by
      intro e he
      have heA : e ∈ A := by simpa using he
      simp only [z,if_pos heA]
      positivity)
    (by
      intro e he
      have heA : e ∈ A := by
        by_contra hn
        exact disjoint_left.mp hdis he (hBA (mem_compl.mpr hn))
      simp only [z,if_pos heA]
      linarith only [le_max_left (w e - b) 0])
    (by
      intro e he
      by_cases hA : e ∈ A
      · simp [hA,z,hw e (hlow e he hA)]
      simp [hA,z]
      linarith)
    hport s hs
  exact ⟨_,_,fun e _ => hl e,he i,hconn i,by linarith only [hcost,hzsum]⟩

#print axioms retained_walk

/-- Choose the cheaper half by the excess above b. Retain all lower prices on either side. -/
theorem matching_link_walk [Nontrivial V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hdeg : ∀ v, 3 ≤ (star g v ∩ C).card)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    (hv : ∀ (v : V) (f : V → Bool),
      (∑ e ∈ C \ star g v, jump (f (g e).1) (f (g e).2)) ≠ 1)
    (h6 : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) → 6 ≤ boundary g f)
    (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ e ∈ C, w e = b) :
    PaidWalks g w (2*b) := by
  let d := fun e => max (w e - b) 0
  obtain ⟨D,hD⟩ := matching_split hg C h6
  have hex : ∃ R : Finset E, (∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) → 2 ≤ ∑ e ∈ R, jump (f (g e).1) (f (g e).2)) ∧
      2 * (∑ e ∈ R, d e) ≤ ∑ e, d e := by
    rcases le_total (∑ e ∈ D, d e) (∑ e ∈ Dᶜ, d e) with h|h
    · exact ⟨D,fun f hn hf => (hD f hn hf).1, by linarith only [h,sum_add_sum_compl D d]⟩
    · exact ⟨Dᶜ,fun f hn hf => (hD f hn hf).2, by linarith only [h,sum_add_sum_compl D d]⟩
  obtain ⟨R,hR,hprice⟩ := hex
  let A := R ∪ univ.filter fun e => w e ≤ b
  have hRA : R ⊆ A := subset_union_left
  have hCA : C ⊆ A := by
    intro e he
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(hw e he).le⟩)
  obtain ⟨hmin,h2,h3⟩ := retained_cuts hCA (fun v => (hg.degree v).le) hc hv
    (fun f hn hf => (hR f hn hf).trans
      (sum_le_sum_of_subset_of_nonneg hRA fun _ _ _ => Nat.zero_le _))
  refine retained_walk hg hl hdeg hCA hmin h2 h3 w hb hw ?_ ?_
  · intro e he
    exact le_of_not_ge fun h => he (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  · change 2 * (∑ e ∈ A, d e) ≤ _
    rw [← sum_subset hRA]
    · exact hprice
    intro e he hn
    have h := (mem_filter.mp ((mem_union.mp he).resolve_left hn)).2
    exact max_eq_right (sub_nonpos.mpr h)

#print axioms matching_link_walk

private theorem cubic_link_loopless [Nontrivial V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hdeg : ∀ v, (star g v ∩ C).card = 3)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ e ∈ C, w e = b) :
    PaidWalks g w (2*b) := by
  have hwide : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) → 6 ≤ boundary g f := by
    intro f hn hf
    rcases cut_size_or_star h6 f hn with h|⟨v,hv⟩
    · simpa only [boundary,card_filter,ne_eq,jump,ite_not] using h
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star g v ∩ C).card by rw [hdeg]; decide)
    obtain ⟨hs,hC⟩ := mem_inter.mp he
    rw [← hv] at hs
    exact False.elim ((mem_filter.mp hs).2 (hf _ hC))
  exact matching_link_walk hg hl (fun v => (hdeg v).ge) hc
    (fun v => cubic_off_star hl hc v (hdeg v)) hwide w hb hw

/-- The cubic components have common price b and edge connectivity at least three.
The complementary matching has arbitrary prices. -/
theorem cubic_link_tour [Nontrivial V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hdeg : ∀ v, (star g v ∩ C).card = 3)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    {b : ℝ} (hb : 0 ≤ b) (hw : ∀ e ∈ C, c (g e).1 (g e).2 = b) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + 2*b ≤ 4 * objective c (graphPoint 4 g) := by
  exact (cubic_link_loopless hg hl h6 hdeg hc (fun e => c (g e).1 (g e).2) hb hw).tour
    o cs cz ct

#print axioms cubic_link_tour

/-- Contraction can produce loops of price zero. They have no effect on the charge. -/
theorem cubic_link_walk [Nontrivial V]
    (hg : Quartic g) (h6 : SixCuts g)
    (hdeg : ∀ v, (star g v ∩ C).card = 3)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    (w : E → ℝ) (hl : ∀ e, (g e).1 = (g e).2 → w e = 0)
    {b : ℝ} (hb : 0 ≤ b) (hw : ∀ e ∈ C, (g e).1 ≠ (g e).2 → w e = b) :
    PaidWalks g w (2*b) := by
  let D := {e : E // (g e).1 ≠ (g e).2}
  let G := fun e : D => g e.val
  let Q := univ.filter fun e : D => e.val ∈ C
  have hQ (e : D) : e ∈ Q ↔ e.val ∈ C := by simp [Q]
  apply paid_of_trim hl
  refine cubic_link_loopless (C := Q) (trim_quartic hg) (fun e => e.property)
    (fun T h h' => by rw [boundary_trim]; exact h6 T h h')
    (fun v => (trimmed_star_inter C v).trans (hdeg v)) ?_ _ hb
    (fun e he => hw e.val ((hQ e).mp he) e.property)
  intro f
  rcases hc f with h|h
  · exact .inl (fun e he => h e.val ((hQ e).mp he))
  right
  have hsum : (∑ e ∈ Q, jump (f (G e).1) (f (G e).2)) =
      ∑ e ∈ C, jump (f (g e).1) (f (g e).2) := by
    change (∑ e ∈ Q, jump (f (g e.val).1) (f (g e.val).2)) = _
    rw [← sum_image (f := fun e => jump (f (g e).1) (f (g e).2)) Subtype.val_injective.injOn]
    refine sum_subset ?_ ?_
    · rintro e he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      exact (hQ d).mp hd
    intro e he hn
    have ht : (g e).1 = (g e).2 := by
      by_contra hne
      exact hn (mem_image.mpr ⟨⟨e,hne⟩,(hQ _).mpr he,rfl⟩)
    simp [jump, ht]
  exact h.trans_eq hsum.symm

#print axioms cubic_link_walk

/-- An interior tree of arbitrary depth preserves the saving for matching prices. -/
theorem nested_cubic_link_tour [Nontrivial V] {S : Finset V} (s : S) (a : ↥(Sᶜ))
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    {d : ℝ} (hi : AtomPricing (sideGraph g S) none
      (fun e => if e ∈ inside g S then c (g e).1 (g e).2 else 0) d)
    (hg : Quartic (sideGraph g Sᶜ)) (h6 : SixCuts (sideGraph g Sᶜ))
    (hdeg : ∀ v, (star (sideGraph g Sᶜ) v ∩ C).card = 3)
    (hc : ∀ f : Option ↥(Sᶜ) → Bool, (∀ e ∈ C, f (sideGraph g Sᶜ e).1 = f (sideGraph g Sᶜ e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (sideGraph g Sᶜ e).1) (f (sideGraph g Sᶜ e).2))
    {b : ℝ} (hb : 0 ≤ b) (hw : ∀ e ∈ C, e ∉ inside g S → c (g e).1 (g e).2 = b) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + 2*b ≤ 4 * objective c (graphPoint 4 g) := by
  letI : Nontrivial (Option ↥(Sᶜ)) := ⟨⟨none, some a, nofun⟩⟩
  let w (e : E) := if e ∈ inside g S then 0 else c (g e).1 (g e).2
  have ho : PaidWalks (sideGraph g Sᶜ) w (2*b) := by
    refine cubic_link_walk hg h6 hdeg hc w (exterior_loop_zero cz) hb ?_
    intro e he hn
    have ht : e ∉ inside g S := by
      intro h
      obtain ⟨h₁,h₂⟩ := mem_inside.mp h
      simp [sideGraph,sideVertex,h₁,h₂] at hn
    exact (if_neg ht).trans (hw e he ht)
  obtain ⟨hd',hi'⟩ := hi.charged
  exact (PaidWalks.splice (w := fun e => c (g e).1 (g e).2) s a hd' hi' ho).tour o cs cz ct

#print axioms nested_cubic_link_tour

end
end RailBridge.Paired
