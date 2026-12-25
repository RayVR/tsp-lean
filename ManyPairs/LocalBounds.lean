import ManyPairs.LocalParity

/-!
# Necessary inequalities from one list of even sets
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}
    {k : ℕ} {p : E → ℕ} {z : J → ℕ} {v : J → V} {M : J → Finset E}

omit [Fintype E] in
private theorem pair_triangle_of_rows {B : Finset E} {q z₀ : ℕ}
    (hB : B.card = 2) (hq : 0 < q) (X : Fin (k * q) → Finset E)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (ho : (∑ i, if Odd (X i ∩ B).card then 1 else 0) = q * z₀) :
    PairTriangle k p B z₀ := by
  have hcard (i) : (X i ∩ B).card ≤ 2 := by
    rw [← hB]
    exact card_le_card inter_subset_right
  have hcount : (∑ i, (X i ∩ B).card) = q * ∑ e ∈ B, p e := by
    rw [sum_inter_counts,sum_congr rfl fun e _ => hf e,mul_sum]
  have hodd_le (i) : (if Odd (X i ∩ B).card then 1 else 0) ≤ (X i ∩ B).card := by
    split
    · next h => obtain ⟨a,ha⟩ := h; omega
    · omega
  have hperimeter (i) :
      (X i ∩ B).card + (if Odd (X i ∩ B).card then 1 else 0) ≤ 2 := by
    split
    · next h => obtain ⟨a,ha⟩ := h; have := hcard i; omega
    · exact (hcard i).trans (by omega)
  have hedge (i) (e : E) (heB : e ∈ B) :
      2 * (if e ∈ X i then 1 else 0) ≤
        (X i ∩ B).card + (if Odd (X i ∩ B).card then 1 else 0) := by
    by_cases heX : e ∈ X i
    · have hpos : 1 ≤ (X i ∩ B).card := card_pos.mpr ⟨e,mem_inter.mpr ⟨heX,heB⟩⟩
      by_cases hodd : Odd (X i ∩ B).card
      · simp only [heX,hodd,if_true]
        omega
      · have hone : (X i ∩ B).card ≠ 1 := by
          intro heq
          exact hodd (heq ▸ (by decide : Odd 1))
        simp only [heX,hodd,if_true,if_false]
        have := hcard i
        omega
    · simp [heX]
  refine ⟨?_,?_,?_⟩
  · have hs := sum_le_sum (s := univ) fun i _ => hodd_le i
    rw [ho,hcount] at hs
    exact Nat.le_of_mul_le_mul_left hs hq
  · have hs := sum_le_sum (s := univ) fun i _ => hperimeter i
    rw [sum_add_distrib,hcount,ho,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hs
    have hs' : q * ((∑ e ∈ B, p e) + z₀) ≤ q * (2 * k) := by
      rw [mul_add]
      calc
        q * (∑ e ∈ B, p e) + q * z₀ ≤ (k * q) * 2 := hs
        _ = q * (2 * k) := by ring
    exact Nat.le_of_mul_le_mul_left hs' hq
  · intro e heB
    have hs := sum_le_sum (s := univ) fun i _ => hedge i e heB
    rw [← mul_sum,hf e,sum_add_distrib,hcount,ho] at hs
    have hs' : q * (2 * p e) ≤ q * ((∑ a ∈ B, p a) + z₀) := by
      rw [mul_add]
      calc
        q * (2 * p e) = 2 * (q * p e) := by ring
        _ ≤ q * (∑ a ∈ B, p a) + q * z₀ := hs
    exact Nat.le_of_mul_le_mul_left hs' hq

omit [Fintype V] in
theorem odd_other_pair {x : V} {X B : Finset E} (hsub : B ⊆ star g x)
    (he : EvenState g X) :
    Odd (X ∩ (star g x \ B)).card ↔ Odd (X ∩ B).card := by
  have htotal := CycleMidpoint.degree_even he x
  have hsum : (X ∩ (star g x \ B)).card + (X ∩ B).card = (X ∩ star g x).card := by
    simpa only [inter_sdiff_assoc,inter_assoc,inter_eq_right.mpr hsub] using
      card_sdiff_add_card_inter (X ∩ star g x) B
  rw [← hsum,Nat.even_add] at htotal
  exact (Nat.not_even_iff_odd.symm.trans (not_congr htotal)).trans Nat.not_even_iff_odd

#print axioms odd_other_pair

omit [Fintype E] in
/-- Even counts on a set imply all odd pattern inequalities there. -/
theorem LocalParity.of_rows (hp : ∀ e, p e ≤ k) {B : Finset E}
    {q : ℕ} (hq : 0 < q) (X : Fin (k * q) → Finset E)
    (he : ∀ i, Even (X i ∩ B).card)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) :
    LocalParity k p B := by
  intro d hodd
  let dist (i : Fin (k * q)) : ℕ :=
    ∑ e ∈ B,
      if d e then (if e ∈ X i then 0 else 1) else (if e ∈ X i then 1 else 0)
  have hpos (i : Fin (k * q)) : 1 ≤ dist i := by
    by_contra hn
    have hz : dist i = 0 := by omega
    have hsame (e : E) (heS : e ∈ B) : d e = decide (e ∈ X i) := by
      have ht := (Finset.sum_eq_zero_iff.mp hz) e heS
      by_cases hd : d e <;> by_cases hx : e ∈ X i <;> simp [dist,hd,hx] at ht ⊢
    have hrow : (∑ e ∈ B, (d e).toNat) = (X i ∩ B).card := by
      calc
        _ = ∑ e ∈ B, if e ∈ X i then 1 else 0 := by
          apply sum_congr rfl
          intro e heS
          rw [hsame e heS]
          by_cases hx : e ∈ X i <;> simp [hx]
        _ = _ := by
          rw [inter_comm,← sum_filter,filter_mem_eq_inter,card_eq_sum_ones]
    have hrowOdd : Odd (X i ∩ B).card := hrow ▸ hodd
    exact (Nat.not_even_iff_odd.mpr hrowOdd) (he i)
  have hdist : (∑ i, dist i) =
      q * ∑ e ∈ B, if d e then k - p e else p e := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro e heS
    cases hd : d e with
    | false =>
      simp only [dist,hd,Bool.false_eq_true,if_false]
      exact hf e
    | true =>
      simp only [dist,hd,if_true]
      have hall :
          (∑ i, if e ∈ X i then 0 else 1) +
            (∑ i, if e ∈ X i then 1 else 0) = k * q := by
        rw [← sum_add_distrib]
        simp only [ite_add_ite,zero_add,add_zero,ite_self,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        norm_num
      rw [hf e] at hall
      have hle : q * p e ≤ k * q := by
        simpa only [Nat.mul_comm k q] using Nat.mul_le_mul_left q (hp e)
      calc
        (∑ i, if e ∈ X i then 0 else 1) = k * q - q * p e := by omega
        _ = q * (k - p e) := by
          rw [Nat.mul_sub_left_distrib,Nat.mul_comm q k]
  have hs := sum_le_sum (s := univ) fun i _ => hpos i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hdist] at hs
  have hs' : q * k ≤ q *
      (∑ e ∈ B, if d e then k - p e else p e) := by
    calc
      q * k = (k * q) * 1 := by ring
      _ ≤ q * (∑ e ∈ B, if d e then k - p e else p e) := hs
  exact Nat.le_of_mul_le_mul_left hs' hq

omit [Fintype V] [Fintype J] [DecidableEq J] in
theorem local_necessary
    (hg : Quartic g) (hp : ∀ e, p e ≤ k)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    {q : ℕ} (hq : 0 < q) (X : Fin (k * q) → Finset E)
    (he : ∀ i, EvenState g (X i))
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (ho : ∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * z j) :
    (∀ x, LocalParity k p (star g x)) ∧
      ∀ j, PairTriangle k p (M j) (z j) ∧
        PairTriangle k p (star g (v j) \ M j) (z j) := by
  constructor
  · exact fun x => LocalParity.of_rows hp hq X (fun i => CycleMidpoint.degree_even (he i) x) hf
  · intro j
    have hM := pair_triangle_of_rows (k := k) (p := p) (z₀ := z j)
      (hm j).2 hq X hf (ho j)
    refine ⟨hM,?_⟩
    have hsub := (hm j).1
    have hC : (star g (v j) \ M j).card = 2 := by
      rw [card_sdiff hsub,hg.degree,(hm j).2]
    apply pair_triangle_of_rows hC hq X hf
    have hpar (i) := odd_other_pair hsub (he i)
    simpa only [hpar] using ho j

#print axioms local_necessary

end
end RailBridge.Paired
