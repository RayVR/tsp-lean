import ManyPairs.MatchingCuts
import ManyPairs.MatchingSplit
import RegularGraphPoint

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

/-- The total degree deficit of a retained graph counts each missing edge twice. -/
theorem retained_degrees (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (A : Finset E) :
    (∑ v, (4 - (star (fun e : A => g e.val) v).card)) = 2 * Aᶜ.card := by
  let G := fun e : A => g e.val
  have heq (v : V) : (star G v).card + (4 - (star G v).card) = (star g v).card := by
    have hs : (star G v).card ≤ 4 := by
      rw [restricted_star_card]
      exact (card_le_card inter_subset_left).trans_eq (hg.degree v)
    rw [Nat.add_sub_of_le hs,hg.degree]
  have htotal : (∑ v, ((star G v).card + (4 - (star G v).card))) =
      ∑ v, (star g v).card := sum_congr rfl fun v _ => heq v
  rw [sum_add_distrib,incidence_total (g := G) (fun e => hl e.val),
    incidence_total hl,Fintype.card_coe] at htotal
  change (∑ v, (4 - (star G v).card)) = _
  have := card_add_card_compl A
  omega

#print axioms retained_degrees

omit [Fintype V] [DecidableEq V] in
private theorem retained_balance (A : Finset E) (w : E → ℝ) (b : ℝ)
    (hle : ∀ e ∉ A, b ≤ w e)
    (hprice : 2 * (∑ e ∈ A, max (w e - b) 0) ≤ ∑ e, max (w e - b) 0) :
    2 * (∑ e : A, w e.val) +
      ((∑ e : A, 2 * max (w e.val - b) 0) + ((2 * Aᶜ.card : ℕ) : ℝ) * b) ≤
        2 * ∑ e, w e := by
  have hrest : (∑ e ∈ Aᶜ, max (w e - b) 0) =
      (∑ e ∈ Aᶜ, w e) - Aᶜ.card * b := by
    rw [sum_congr rfl fun e he => max_eq_left (sub_nonneg.mpr (hle e (mem_compl.mp he))),
      sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [← sum_add_sum_compl A (fun e => max (w e - b) 0),hrest] at hprice
  rw [sum_coe_sort A w, ← mul_sum, sum_coe_sort A (fun e => max (w e - b) 0),
    ← sum_add_sum_compl A w]
  push_cast
  linarith only [hprice]


/-- A search on the retained subgraph gives the full bound for the original graph. -/
theorem retained_walk [Nontrivial V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hdeg : ∀ v, 3 ≤ (star g v ∩ C).card)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    (hv : ∀ (v : V) (f : V → Bool),
      (∑ e ∈ C \ star g v, jump (f (g e).1) (f (g e).2)) ≠ 1)
    (hCA : C ⊆ A)
    (hA : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) → 2 ≤ ∑ e ∈ A, jump (f (g e).1) (f (g e).2))
    (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ e ∈ C, w e = b)
    (hle : ∀ e ∉ A, b ≤ w e)
    (hprice : 2 * (∑ e ∈ A, max (w e - b) 0) ≤ ∑ e, max (w e - b) 0) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*b ≤ 2 * ∑ e, w e := by
  let G := fun e : A => g e.val
  let P := univ.filter fun e : A => e.val ∉ C
  have hstar (v) : 3 ≤ (star G v).card := by
    rw [restricted_star_card]
    exact (hdeg v).trans (card_le_card (inter_subset_inter (Subset.refl _) hCA))
  have hp (v) : (P ∩ star G v).card ≤ 1 := by
    have hsub : (P ∩ star G v).image Subtype.val ⊆ star g v \ C := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      obtain ⟨hp,hs⟩ := mem_inter.mp hd
      exact mem_sdiff.mpr ⟨by simpa [star,G] using hs, (mem_filter.mp hp).2⟩
    have heq := card_sdiff_add_card_inter (star g v) C
    rw [← card_image_of_injective _ Subtype.val_injective]
    refine (card_le_card hsub).trans ?_
    have := hdeg v
    rw [hg.degree] at heq
    omega
  let z := fun e : A => 2 * max (w e.val - b) 0
  have hz (e : A) : 0 ≤ z e := by unfold z; positivity
  have hlo (e : A) (h : e ∉ P) : b ≤ w e.val + z e := by
    have he : e.val ∈ C := by simpa [P] using h
    rw [hw _ he]
    exact le_add_of_nonneg_right (hz e)
  have hhi (e : A) : 2 * w e.val ≤ 2 * b + z e := by
    unfold z
    linarith only [le_max_left (w e.val - b) 0]
  obtain ⟨hmin,h2,h3⟩ := retained_cuts hCA (fun v => (hg.degree v).le) hc hv hA
  obtain ⟨X,F,hX,hF,hcost⟩ := priority_cost G (fun e => hl e.val) hmin
    ⟨Classical.arbitrary V,hstar _⟩ P (fun v _ => hp v) h2 h3
    (fun e => w e.val) z hb hz hlo (fun e => .inl (hhi e))
  refine ⟨X.image Subtype.val, F.image Subtype.val, ?_, ?_, ?_⟩
  · intro f
    rw [sum_image Subtype.val_injective.injOn]
    exact hX f
  · intro f hf u v
    apply hF f
    intro e he
    apply hf e.val
    rw [← image_union]
    exact mem_image_of_mem _ he
  · rw [sum_image Subtype.val_injective.injOn,sum_image Subtype.val_injective.injOn]
    rw [retained_degrees hg hl] at hcost
    exact hcost.trans (retained_balance A w b hle hprice)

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
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*b ≤ 2 * ∑ e, w e := by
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
  refine retained_walk hg hl hdeg hc hv hCA ?_ w hb hw ?_ ?_
  · intro f hn hf
    exact (hR f hn hf).trans (sum_le_sum_of_subset_of_nonneg hRA fun _ _ _ => Nat.zero_le _)
  · intro e he
    exact le_of_not_ge fun h => he (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  · change 2 * (∑ e ∈ A, d e) ≤ _
    rw [← sum_subset hRA]
    · exact hprice
    intro e he hn
    have h := (mem_filter.mp ((mem_union.mp he).resolve_left hn)).2
    exact max_eq_right (sub_nonpos.mpr h)

#print axioms matching_link_walk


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
  have hwide : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) → 6 ≤ boundary g f := by
    intro f hn hf
    rcases cut_size_or_star h6 f hn with h|⟨v,hv⟩
    · simpa only [boundary,card_filter,ne_eq,jump,ite_not] using h
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star g v ∩ C).card by rw [hdeg]; decide)
    obtain ⟨hs,hC⟩ := mem_inter.mp he
    rw [← hv] at hs
    exact False.elim ((mem_filter.mp hs).2 (hf _ hC))
  obtain ⟨X,F,he,hconn,hcost⟩ := matching_link_walk hg hl (fun v => (hdeg v).ge) hc
    (fun v => cubic_off_star hl hc v (hdeg v)) hwide (fun e => c (g e).1 (g e).2) hb hw
  obtain ⟨l,ht,hwalk⟩ := parity_completion_tour o he hconn
  refine ⟨l,ht,?_⟩
  rw [graphPoint_cost 4 g c cs]
  push_cast
  linarith only [hcost,hwalk c cs cz ct]

#print axioms cubic_link_tour

end
end RailBridge.Paired
