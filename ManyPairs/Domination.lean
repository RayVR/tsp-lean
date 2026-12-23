import ManyPairs.RateTours
import ManyPairs.VertexWalk

/-!
# Prices on the edges at an independent set

Count the ends of edges inside the paid vertex set.
With three or more parts, each nonsingleton part has six or more ends.
The count is a multiple of four.
-/

namespace RailBridge.Paired
open Finset Uniform FractionalCuts TSPRealTours
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

private theorem incidence_on (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A : Finset E) (Q : Finset V) :
    (∑ v ∈ Q, (star g v ∩ A).card) =
      ∑ e ∈ A, ((if (g e).1 ∈ Q then 1 else 0) +
        if (g e).2 ∈ Q then 1 else 0) := by
  have h := price_visits hl (fun e => if e ∈ A then 1 else 0)
    (fun v => if v ∈ Q then 1 else 0)
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul,
    mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.symm

private theorem few_parts (hg : Quartic g) (P : Finset E) (f : V → V)
    (hflat : ∀ e ∈ P, f (g e).1 = f (g e).2)
    (hn : 1 < (univ.image f).card) : 4 ≤ Pᶜ.card := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hn
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  obtain ⟨w,_,rfl⟩ := mem_image.mp hj
  let t (u : V) := decide (f u = f w)
  have ht := hg.cuts t ⟨v,w,by simp [t,hij]⟩
  have hs : (univ.filter fun e => t (g e).1 ≠ t (g e).2) ⊆ Pᶜ := by
    intro e he
    exact mem_compl.mpr (fun h => (mem_filter.mp he).2 (by simp [t,hflat e h]))
  refine le_trans ?_ (card_le_card hs)
  simpa only [boundary,card_filter,ne_eq,jump,ite_not] using ht


private theorem paid_ends (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hcover : ∀ e, (g e).1 ∈ S ∨ (g e).2 ∈ S)
    (Q : Finset V)
    (hflat : ∀ e, (g e).1 ∉ S ∨ (g e).2 ∉ S → ((g e).1 ∈ Q ↔ (g e).2 ∈ Q)) :
    let P := univ.filter fun e => (g e).1 ∉ S ∨ (g e).2 ∉ S
    (∑ v ∈ Q, (star g v ∩ Pᶜ).card) + 8 * (Q \ S).card = 4 * Q.card := by
  intro P
  have hcheap : (∑ v ∈ Q, (star g v ∩ P).card) =
      2 * ∑ v ∈ Q \ S, (star g v ∩ P).card := by
    rw [incidence_on hl,incidence_on hl,mul_sum]
    apply sum_congr rfl
    intro e he
    have h := (mem_filter.mp he).2
    have hf := hflat e h
    rcases hcover e with ha|hb
    · have hb := h.resolve_left (not_not.mpr ha)
      by_cases hq : (g e).2 ∈ Q <;> simp [hf,ha,hb,hq]
    have ha := h.resolve_right (not_not.mpr hb)
    by_cases hq : (g e).2 ∈ Q <;> simp [hf,ha,hb,hq]
  have hfree : (∑ v ∈ Q \ S, (star g v ∩ P).card) = 4 * (Q \ S).card := by
    rw [sum_congr rfl (g := fun _ => 4) (fun v hv =>
      by rw [inter_eq_left.mpr (free_star S (mem_sdiff.mp hv).2),hg.degree])]
    simp [mul_comm]
  have hall : (∑ v ∈ Q, ((star g v ∩ Pᶜ).card + (star g v ∩ P).card)) = 4 * Q.card := by
    have hx (v : V) : (star g v ∩ Pᶜ).card + (star g v ∩ P).card = 4 := by
      have heq : star g v \ P = star g v ∩ Pᶜ := by ext; simp
      rw [← heq,card_sdiff_add_card_inter,hg.degree]
    simp [hx,mul_comm]
  rw [sum_add_distrib,hcheap,hfree] at hall
  omega


/-- Each nonsingleton part has eight or more paid ends.
Each singleton has four ends and no edge to a free vertex. -/
theorem quartic_domination
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (S : Finset V) (hcover : ∀ e, (g e).1 ∈ S ∨ (g e).2 ∈ S)
    (f : V → V) (hn : 3 ≤ (univ.image f).card) :
    let P := univ.filter fun e => (g e).1 ∉ S ∨ (g e).2 ∉ S
    (∀ e ∈ P, f (g e).1 = f (g e).2) →
    4 * (univ.image f).card ≤ Pᶜ.card +
      2 * (univ.filter fun v => (star g v ∩ P).card = 0).card := by
  intro P hflat
  let z (v : V) := if (star g v ∩ P).card = 0 then 4 else 0
  let a (v : V) := (star g v ∩ Pᶜ).card + z v
  have hlocal (j : V) (hj : j ∈ univ.image f) :
      8 ≤ ∑ v ∈ univ.filter (fun v => f v = j), a v := by
    obtain ⟨v,_,hv⟩ := mem_image.mp hj
    let Q := univ.filter fun v => f v = j
    have hvQ : v ∈ Q := mem_filter.mpr ⟨mem_univ _,hv⟩
    by_cases hQ : 2 ≤ Q.card
    · have hf (e : E) (he : e ∈ P) :
          (g e).1 ∈ Q ↔ (g e).2 ∈ Q := by simp [Q,hflat e he]
      have hi := paid_ends hg hl S hcover Q
        (fun e he => hf e (mem_filter.mpr ⟨mem_univ _,he⟩))
      have hb : 6 ≤ ∑ v ∈ Q, (star g v ∩ Pᶜ).card := by
        refine (h6 Q hQ (fiber_compl_two f hn j)).trans ?_
        rw [incidence_on hl,boundary]
        conv_rhs => arg 1; rw [← univ_inter Pᶜ,← filter_mem_eq_inter]
        rw [sum_filter]
        apply sum_le_sum
        intro e _
        by_cases he : e ∈ P
        · simp [jump,hf e he,he]
        by_cases h1 : (g e).1 ∈ Q <;> by_cases h2 : (g e).2 ∈ Q <;>
          simp [jump,h1,h2,he]
      change (∑ v ∈ Q, (star g v ∩ Pᶜ).card) + 8 * (Q \ S).card = 4 * Q.card at hi
      exact (show 8 ≤ ∑ v ∈ Q, (star g v ∩ Pᶜ).card by omega).trans
        (sum_le_sum fun _ _ => Nat.le_add_right _ _)
    have hz := singleton_misses hl P f hflat j v hv (lt_of_not_ge hQ)
    have hR : star g v ∩ Pᶜ = star g v := by
      refine inter_eq_left.mpr fun e he => mem_compl.mpr fun heP => ?_
      have h := mem_inter.mpr ⟨he,heP⟩
      simp [hz] at h
    have ha : 8 = a v := by simp [a,hR,hg.degree,z,hz]
    exact ha.trans_le (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hvQ)
  have hsum := sum_le_sum hlocal
  rw [sum_fiberwise_of_maps_to (g := f) (fun i hi => mem_image_of_mem f hi),
    sum_const,smul_eq_mul] at hsum
  simp only [a,sum_add_distrib,incidence_on hl,mem_univ,if_true,sum_const,smul_eq_mul,
    z,← sum_filter] at hsum
  omega

#print axioms quartic_domination


private theorem domination_rank
    (hn : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (S : Finset V) (hcover : ∀ e, (g e).1 ∈ S ∨ (g e).2 ∈ S) :
    let P := univ.filter fun e => (g e).1 ∉ S ∨ (g e).2 ∉ S
    (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3 →
    (∃ r, r ∉ S) ∧ ∀ f : V → V, (∀ e ∈ P, f (g e).1 = f (g e).2) →
      4 * ((univ.image f).card - 1) + 1 ≤ Pᶜ.card + 3 := by
  intro P hd
  constructor
  · by_contra! hall
    have hempty : P = ∅ := by ext e; simp [P,hall]
    simp [hempty] at hd
    omega
  intro f hf
  by_cases h3 : 3 ≤ (univ.image f).card
  · have : 4 * (univ.image f).card ≤ Pᶜ.card +
        2 * (univ.filter fun v => (star g v ∩ P).card = 0).card :=
      quartic_domination hg hl h6 S hcover f h3 hf
    omega
  by_cases h2 : 1 < (univ.image f).card
  · have := few_parts hg P f hf h2
    omega
  omega

/-- The degree sum on a vertex cover stays strictly below the allowance
if at most three vertices lack a free neighbor. -/
theorem dominating_vertex_walk
    (hn : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (S : Finset V) (hcover : ∀ e, (g e).1 ∈ S ∨ (g e).2 ∈ S) :
    let P := univ.filter fun e => (g e).1 ∉ S ∨ (g e).2 ∉ S
    (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3 →
    ∃ m : E → ℕ, Connected g (univ.filter fun e => 0 < m e) ∧
      (∀ v, Even (∑ e ∈ star g v, m e)) ∧
      3 * (∑ v ∈ S, ∑ e ∈ star g v, m e) < 8 * S.card := by
  intro P hd
  obtain ⟨⟨r,hr⟩,hrank⟩ := domination_rank hn hg hl h6 S hcover hd
  have heq : Pᶜ = univ.filter fun e => (g e).1 ∈ S ∧ (g e).2 ∈ S := by
    ext e; simp [P]
  obtain ⟨m,hc,he,hcost⟩ := rank_vertex_walk hn hg hl h6 S hcover r hr (d := 1)
    (fun f hf => heq ▸ hrank f (fun e he => hf e (mem_filter.mp he).2))
  exact ⟨m,hc,he,by omega⟩

#print axioms dominating_vertex_walk

/-- The edges incident to free vertices cost at most b. Discounts form a
matching. The other edges cost at least twice the base price. -/
theorem dominating_price_tour
    (hn : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (S : Finset V) (hcover : ∀ e, (g e).1 ∈ S ∨ (g e).2 ∈ S)
    {b : ℝ} (hb : 0 ≤ b) :
    let P := univ.filter fun e => (g e).1 ∉ S ∨ (g e).2 ∉ S
    (univ.filter fun v => (star g v ∩ P).card = 0).card ≤ 3 →
    (∀ e ∈ P, c (g e).1 (g e).2 ≤ b) →
    (∀ v, ((star g v).filter fun e => c (g e).1 (g e).2 < b).card ≤ 1) →
    (∀ e ∉ P, 2*b ≤ c (g e).1 (g e).2) →
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + 2*b/3 ≤ 4 * objective c (graphPoint 4 g) := by
  intro P hd hp hm hw
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨r,hr⟩,hrank⟩ := domination_rank hn hg hl h6 S hcover hd
  have h := rank_price_walk hn hg hl h6 P r (free_star S hr)
    (fun e => c (g e).1 (g e).2) hb hp hm hw (.inl hd) hrank
  simpa using h.tour o cs cz ct

#print axioms dominating_price_tour

end
end RailBridge.Paired
