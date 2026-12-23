import ManyPairs.SixRates
import Prescribed.Rates
import Prescribed.Charge

/-!
# The two pairs at each vertex
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E} {p : E → ℕ} {R : Finset E}

omit [Fintype E] in
private theorem four_triangle (hp : ∀ e, 1 ≤ p e ∧ p e ≤ 5)
    (B : Finset E) (hc : B.card = 2)
    (hs : 4 ≤ (∑ e ∈ B, p e) ∧ (∑ e ∈ B, p e) ≤ 8) :
    PairTriangle 6 p B 4 := by
  refine ⟨hs.1,by omega,?_⟩
  intro e he
  obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp hc
  have ha := hp a
  have hb := hp b
  rw [sum_pair hne]
  rcases mem_insert.mp he with rfl|he
  · omega
  rw [mem_singleton.mp he]
  omega

/-- The pair totals of eight sixths force a hit.
The separation count pays for the boundary charge at each vertex. -/
theorem six_rows (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hp : ∀ e, 1 ≤ p e ∧ p e ≤ 5)
    (hb : ∀ v B, B = M v ∨ B = star g v \ M v →
      4 ≤ (∑ e ∈ B, p e) ∧ (∑ e ∈ B, p e) ≤ 8) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (6*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      (∀ v, (∑ i, portCharge (X i ∩ star g v).card) ≤ 6*q) ∧
      (∀ i, ∀ v B, B = M v ∨ B = star g v \ M v →
        (∑ e ∈ B, p e) = 8 → (X i ∩ B).Nonempty) := by
  have hc (v : V) : (star g v \ M v).card = 2 := by
    rw [card_sdiff (hm v).1,hg.degree,(hm v).2]
  have ht (v : V) : PairTriangle 6 p (M v) 4 ∧
      PairTriangle 6 p (star g v \ M v) 4 :=
    ⟨four_triangle hp _ (hm v).2 (hb v _ (Or.inl rfl)),
      four_triangle hp _ (hc v) (hb v _ (Or.inr rfl))⟩
  obtain ⟨q,hq,X,he,hf,ho⟩ :=
    local_six_rates (v := id) (z := fun _ => 4) hg hl h6 hn (k := 6)
      (by decide) (fun e => by have := hp e; omega) (fun _ => by norm_num)
      hm Function.injective_id (fun v h => (h v rfl).elim) ht
  refine ⟨q,hq,X,he,hf,?_,?_⟩
  · intro v
    have hdeg (i) (hodd : Odd (X i ∩ M v).card) : (X i ∩ star g v).card = 2 := by
      have hd := CycleMidpoint.degree_even (he i) v
      have hd' := (card_le_card (inter_subset_right (s₁ := X i) (s₂ := star g v))).trans
        (hg.degree v).le
      have hlow := card_le_card (inter_subset_inter (Subset.refl (X i)) (hm v).1)
      have hfour (h : (X i ∩ star g v).card = 4) : (X i ∩ M v).card = 2 := by
        have hfull := eq_of_subset_of_card_le (inter_subset_right (s₁ := X i) (s₂ := star g v))
          (by rw [hg.degree,h])
        have hsub : M v ⊆ X i := (hm v).1.trans (by rw [← hfull]; exact inter_subset_left)
        rw [inter_eq_right.mpr hsub,(hm v).2]
      rw [Nat.odd_iff] at hodd
      rw [Nat.even_iff] at hd
      omega
    have hfee := marked_fee_bound (fun i => (X i ∩ star g v).card)
      (fun i => (X i ∩ M v).card) (2*q)
      (by rw [Fintype.card_fin]; omega) (by rw [ho v]; omega) hdeg
    rw [show 3 * (2*q) = 6*q by omega] at hfee
    exact hfee
  · intro i v B hB heq
    have hsize : B.card = 2 := by rcases hB with rfl|rfl; exact (hm v).2; exact hc v
    have hodd : (∑ a, if Odd (X a ∩ B).card then 1 else 0) = q * 4 := by
      rcases hB with rfl|rfl
      · exact ho v
      · simpa only [fun a => odd_other_pair (hm v).1 (he a)] using ho v
    apply pair_sum_hit hsize _ i
    rw [sum_congr rfl fun e _ => hf e,← mul_sum,heq,hodd,Fintype.card_fin]
    omega

#print axioms six_rows

end
end RailBridge.Paired
