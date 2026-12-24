import ManyPairs.CoverMarks
import ManyPairs.PortMinimum
import ManyPairs.SixRates

/-!
# Vertex tests for coverage and mean charge
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped symmDiff Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V} {k q : ℕ}
    {p : E → ℕ} {z : J → ℕ} {v : J → V} {M : J → Finset E}

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype E] in
private theorem count_from_rates {X : Fin (k*q) → Finset E}
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (S : Finset E) :
    (∑ i, (X i ∩ S).card) = q * ∑ e ∈ S, p e := by
  rw [sum_inter_counts,sum_congr rfl fun e _ => hf e,← mul_sum]

omit [Fintype V] [Fintype J] [DecidableEq J] in
private theorem charge_lower (hg : Quartic g)
    {X : Fin (k*q) → Finset E} (hq : 0 < q)
    (he : ∀ i, EvenState g (X i))
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (x : V) (hfee : (∑ i, portCharge (X i ∩ star g x).card) ≤ k*q) :
    4*k ≤ 3 * (∑ e ∈ star g x, p e) ∧ (∑ e ∈ star g x, p e) ≤ 3*k := by
  have h := (port_minimum (d := fun i => (X i ∩ star g x).card)
    (fun i => CycleMidpoint.degree_even (he i) x)
    (fun i => (card_le_card inter_subset_right).trans (hg.degree x).le)).1
  simp only [Fintype.card_fin, count_from_rates hf] at h
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_left_comm q,mul_left_comm q 3,mul_comm q k]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_left_comm q 3,mul_comm q k]
    omega

/-- Each mark must supply an edge in every row. Vertices in S must occur in
every row. At each vertex the total charge cannot exceed the number of rows. -/
theorem local_cover_iff (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hk : 0 < k)
    (hp : ∀ e, k ≤ 6 * p e ∧ 6 * p e ≤ 5 * k)
    (hz : ∀ j, k ≤ 3 * z j ∧ 3 * z j ≤ 2 * k)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v)
    (hh : ∀ j, (∑ e ∈ M j, p e) + z j = 2*k) (S : Finset V) :
    ((∀ x, (∀ j, v j ≠ x) → LocalParity k p (star g x)) ∧
      (∀ j, PairTriangle k p (M j) (z j) ∧ PairTriangle k p (star g (v j) \ M j) (z j)) ∧
      (∀ x, 4*k ≤ 3 * (∑ e ∈ star g x, p e) ∧ (∑ e ∈ star g x, p e) ≤ 3*k) ∧
      (∀ x ∈ S, 2*k ≤ ∑ e ∈ star g x, p e)) ↔
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (k*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      (∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * z j) ∧
      (∀ i j, (X i ∩ M j).Nonempty) ∧
      (∀ x, (∑ i, portCharge (X i ∩ star g x).card) ≤ k*q) ∧
      (∀ x ∈ S, ∀ i, (X i ∩ star g x).Nonempty) := by
  constructor
  · rintro ⟨hr,ht,hd,hs⟩
    obtain ⟨q,hq,X,he,hf,ho⟩ := local_six_rates hg hl h6 hn hk hp hz hm hv hr ht
    obtain ⟨Y,hy,hc,hmk,hb⟩ :=
      balance_unmarked hl (fun x => (hg.degree x).le) hm hv he
    have hyf (e) : (∑ i, if e ∈ Y i then 1 else 0) = q * p e := (hc e).trans (hf e)
    have hyo (j) : (∑ i, if Odd (Y i ∩ M j).card then 1 else 0) = q * z j :=
      (hmk j).trans (ho j)
    have hhit (i j) : (Y i ∩ M j).Nonempty := by
      apply pair_sum_hit (hm j).2 _ i
      rw [sum_congr rfl fun e _ => hyf e,← mul_sum,hyo,← mul_add,hh,Fintype.card_fin]
      ring
    have hbal (x : V) : ∀ i j, (Y i ∩ star g x).card = 0 → (Y j ∩ star g x).card ≠ 4 := by
      by_cases h : ∃ j, v j = x
      · obtain ⟨a,rfl⟩ := h
        intro i _ hzero
        have hne := (hhit i a).mono (inter_subset_inter (Subset.refl _) (hm a).1)
        exact ((card_pos.mpr hne).ne' hzero).elim
      exact hb x (fun j hj => h ⟨j,hj⟩)
    refine ⟨q,hq,Y,hy,hyf,hyo,hhit,?_,?_⟩
    · intro x
      have hcharge := balance_charge hy (hg.degree x).le (hbal x)
      rw [Fintype.card_fin,count_from_rates hyf] at hcharge
      apply hcharge.mpr
      have hlower := Nat.mul_le_mul_left q (hd x).1
      have hupper := Nat.mul_le_mul_left q (hd x).2
      rw [mul_left_comm q 4,mul_left_comm q 3,mul_comm q k] at hlower
      rw [mul_left_comm q 3,mul_comm q k] at hupper
      exact ⟨hlower,hupper⟩
    · intro x hx
      apply covered_of_balance hy (hg.degree x).le (hbal x)
      rw [Fintype.card_fin,count_from_rates hyf,← mul_assoc,mul_comm _ q]
      exact Nat.mul_le_mul_left q (hs x hx)
  · rintro ⟨q,hq,X,he,hf,ho,_,hfee,hcov⟩
    have h := (local_rates_iff hg hl h6 hn hk hp hz hm hv).mpr ⟨q,hq,X,he,hf,ho⟩
    refine ⟨h.1,h.2,fun x => charge_lower hg hq he hf x (hfee x),?_⟩
    intro x hx
    have ht : (∑ _ : Fin (k*q), 2) ≤ ∑ i, (X i ∩ star g x).card := by
      refine sum_le_sum fun i _ => ?_
      have := card_pos.mpr (hcov x hx i)
      obtain ⟨n,hn⟩ := CycleMidpoint.degree_even (he i) x
      omega
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,count_from_rates hf,
      mul_comm k q,mul_assoc,mul_comm k 2] at ht
    exact Nat.le_of_mul_le_mul_left ht hq

#print axioms local_cover_iff

end
end RailBridge.Paired
