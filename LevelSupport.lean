import LevelBalance

/-!
# Paid edges in a balanced test

A positive price requires a repair cut of positive probability.
Edges between the same two free components can supply only one
repair. Such a repair needs agreement on the entire set of edges.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype I]
    {g : E → V × V} {G : E → W × W} {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ}
    {c : (E → Bool) → ℝ} {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {P K : Finset E} {l : ℝ}

namespace BalancedTest

variable (h : BalancedTest g u r s w c ρ p x H)
    (hg : ∀ Y, Connected G Y ↔ Away g u Y)
include h

omit hg in
/-- The weighted count over a set of positive edges uses the same rate. -/
theorem price_sum (hK : ∀ d ∈ K, 0 < w d) (v : E → ℝ) :
    (∑ i, p i * ∑ d ∈ H i ∩ K, v d) = ρ * ∑ d ∈ K, v d := by
  have he (i) : (∑ d ∈ H i ∩ K, v d) = ∑ d ∈ K, if d ∈ H i then v d else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  simp only [he,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← h.paid d (hK d hd),sum_mul]
  simp only [ite_mul,zero_mul]

include hg

/-- Minimum repairs and equal frequencies give price sparsity
without a second choice of prices. -/
theorem sparse : SparseLevels G w := by
  intro t ht K F hne hK hF hs
  have ht' : 0 ≤ t := by
    rcases mem_insert.mp ht with rfl|ht
    · exact le_rfl
    obtain ⟨e,_,rfl⟩ := mem_image.mp ht
    exact h.prices.1 e
  by_contra! hpay
  have hh (i) : p i * (6 * ∑ e ∈ H i ∩ K, (w e - t)) ≤ p i * ∑ e ∈ K, (w e - t) := by
    rcases (h.mass.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    obtain ⟨D,hD,hc⟩ := hs.lower h.prices.1 ht' hK hF hpay
      (fun b => (hg _).mpr (h.away i b))
    have hmin := h.cheapest i hi D (fun b => (hg _).mp (hD b))
    have ha := lowerTo_savings w K univ t
    rw [univ_inter] at ha
    exact mul_le_mul_of_nonneg_left (by linarith only [lowerTo_savings w K (H i) t,ha,hmin,hc]) hi.le
  have hsum := sum_le_sum (s := univ) (fun i _ => hh i)
  simp only [mul_left_comm (p _) 6,← mul_sum,← sum_mul,h.mass.2,one_mul] at hsum
  rw [h.price_sum (fun d hd => ht'.trans_lt (hK d hd)) (fun e => w e - t)] at hsum
  have hpos := sum_pos (s := K) (f := fun e => w e - t)
    (fun e he => sub_pos.mpr (hK e he)) hne
  linarith only [hsum,mul_lt_mul_of_pos_right h.high hpos]

/-- Every edge of positive repair cost has a cut in the opposite color
with no other repair edge and no free edge. -/
theorem repair_cut (hl : 0 ≤ l) (hp : ∀ e, e ∈ P ↔ l < w e) {i : I} (hi : 0 < p i)
    {e : E} (he : e ∈ H i) (hep : e ∈ P) :
    ∃ y : W → Bool, y (G e).1 ≠ y (G e).2 ∧
      ∀ d, y (G d).1 ≠ y (G d).2 → d ∈ P ∧ x i d = x i e ∧ (d ∈ H i → d = e) := by
  have hn := minimum_essential hl hp (fun b => (hg _).mpr (h.away i b))
    (fun D hD => h.cheapest i hi D (fun b => (hg _).mp (hD b))) he hep
    (b := !x i e) (by cases hh : x i e <;> simp [color,hh])
  unfold Connected at hn
  push_neg at hn
  obtain ⟨y,hy,j,k,hjk⟩ := hn
  refine ⟨y,?_,fun d hd => ?_⟩
  · intro hh
    apply hjk
    apply (hg _).mpr (h.away i (!x i e)) y
    intro d hd
    by_cases hde : d = e
    · rwa [hde]
    exact hy d (by simpa [hde,or_assoc] using Or.inl hd :
      d ∈ color (x i) (!x i e) ∪ (H i).erase e ∪ Pᶜ)
  have h' : d ∉ color (x i) (!x i e) ∪ (H i).erase e ∪ Pᶜ := fun h' => hd (hy d h')
  simp only [mem_union,mem_erase,mem_compl,color,mem_filter,mem_univ,true_and,not_or,
    not_not] at h'
  refine ⟨h'.2,?_,fun hh => by_contra fun hde => h'.1.2 ⟨hde,hh⟩⟩
  have ha := h'.1.1
  cases hd : x i d <;> cases he : x i e <;> simp [hd,he] at ha ⊢

/-- All edges of the bundle cross each free cut together. Each row
that repairs one of them must agree in color on all of them. -/
theorem bundle (hl : 0 ≤ l) (hp : ∀ e, e ∈ P ↔ l < w e) (hk : K ⊆ P)
    (hspan : ∀ d ∈ K, Spans G (insert d Pᶜ) K) {e : E} (he : e ∈ K) :
    ρ * K.card ≤ ∑ i, if ∀ d ∈ K, x i d = x i e then p i else 0 := by
  have hh := h.price_sum (K := K) (fun d hd => hl.trans_lt ((hp d).mp (hk hd))) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← hh]
  refine sum_le_sum fun i _ => ?_
  rcases (h.mass.1 i).eq_or_lt with hi|hi
  · simp [← hi]
  by_cases h0 : (H i ∩ K).Nonempty
  · obtain ⟨d,hd⟩ := h0
    obtain ⟨hdH,hdK⟩ := mem_inter.mp hd
    obtain ⟨y,hy,hcut⟩ := h.repair_cut hg hl hp hi hdH (hk hdK)
    have hK (a) (ha : a ∈ K) : y (G a).1 ≠ y (G a).2 := by
      intro ha'
      apply hy
      apply hspan a ha y _ d hdK
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact ha'
      exact not_not.mp fun hb' => mem_compl.mp hb (hcut b hb').1
    have hsingle : H i ∩ K = {d} := eq_singleton_iff_unique_mem.mpr
      ⟨hd,fun a ha => (hcut a (hK a (mem_inter.mp ha).2)).2.2 (mem_inter.mp ha).1⟩
    have hcol (a) (ha : a ∈ K) : x i a = x i e :=
      (hcut a (hK a ha)).2.1.trans (hcut e (hK e he)).2.1.symm
    rw [hsingle,card_singleton,if_pos hcol,Nat.cast_one,mul_one]
  rw [not_nonempty_iff_eq_empty.mp h0,card_empty,Nat.cast_zero,mul_zero]
  split
  · exact hi.le
  exact le_rfl

/-- Two edges that have to differ in two thirds of the rows cannot
be parallel after contraction at a level where both remain paid. -/
theorem pair_separated (hl : 0 ≤ l) (hp : ∀ e, e ∈ P ↔ l < w e)
    {a b : E} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) (hs : 2/3 ≤ sep p x a b) :
    ¬ (∀ d ∈ ({a,b} : Finset E), Spans G (insert d Pᶜ) {a,b}) := by
  intro hpar
  have hc := h.bundle hg hl hp (insert_subset ha (singleton_subset_iff.mpr hb))
    hpar (mem_insert_self a _)
  rw [card_pair hab,Nat.cast_ofNat] at hc
  have ht : (∑ i, if ∀ d ∈ ({a,b} : Finset E), x i d = x i a then p i else 0) +
      sep p x a b = 1 := by
    unfold sep rate
    rw [← sum_add_distrib,← h.mass.2]
    exact sum_congr rfl fun i _ => by by_cases he : x i a = x i b <;> simp [diff,he,Ne.symm]
  linarith only [ht,hs,hc,h.high]

end BalancedTest

#print axioms BalancedTest.sparse
#print axioms BalancedTest.repair_cut
#print axioms BalancedTest.bundle
#print axioms BalancedTest.pair_separated

end
end RailBridge.Paired
