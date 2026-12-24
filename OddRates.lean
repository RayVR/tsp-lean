import ManyPairs.SixRates
import CycleMidpoint.Signs

/-!
# An odd number of edges of frequency one third

Assign frequencies zero, one third or two thirds to the physical edges.
A connector has frequency two thirds. Two zero frequencies are possible
if each pair passes its triangle inequalities.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {M : V → Finset E} {p : E → ℕ}

/-- With three selected edges the odd pattern costs at least 3r.
With one selected edge it can fail only when every high edge is selected.
Count one unit per physical edge and two per connector. -/
theorem spread_rates (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ t, M t ⊆ star g t ∧ (M t).card = 2)
    {r l : ℕ} (hrp : 0 < r) (hlr : l ≤ r)
    (hp : ∀ e, p e ≤ 2*r) {D : Finset E}
    (hd : ∀ f : V ⊕ V → Bool,
      let d := manySplit g id M
      let B := univ.filter fun a => f (d a).1 ≠ f (d a).2
      let c := Sum.elim (fun _ : E => (1 : ℕ)) (fun _ : V => 2)
      6 ≤ (∑ a ∈ B, c a) →
      (B.filter fun a => Sum.elim p (fun _ => 2*r) a = 2*r).card ≤ 1 →
      3*r + 2*l + l * D.card ≤ r + l * (∑ a ∈ B, c a))
    (ho : ∀ e ∉ D, l ≤ p e)
    (ht : ∀ t, PairTriangle (3*r) p (M t) (2*r) ∧
      PairTriangle (3*r) p (star g t \ M t) (2*r)) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*r*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      ∀ t, (∑ i, if Odd (X i ∩ M t).card then 1 else 0) = q * (2*r) := by
  let z : V → ℕ := fun _ => 2*r
  have hr (x : V) (h : ∀ i : V, id i ≠ x) : LocalParity (3*r) p (star g x) := (h x rfl).elim
  refine split_cut_rates (v := id) (p := p) (z := z) hl (by omega : 0 < 3*r)
    (fun e => le_trans (hp e) (by omega)) (fun _ => by unfold z; omega)
      hm Function.injective_id ?_
  intro f hf
  rcases split_cut_or_star hg hl h6 hn id M hm Function.injective_id f hf with
    hbig | ⟨x,hx⟩ | ⟨x,hx⟩
  · intro d odd
    let B := univ.filter fun a => f (manySplit g id M a).1 ≠ f (manySplit g id M a).2
    let c := Sum.elim (fun _ : E => (1 : ℕ)) (fun _ : V => 2)
    let W e := if d e then 3*r - Sum.elim p z e else Sum.elim p z e
    let O : Finset (E ⊕ V) := D.image Sum.inl
    have h₀ : (∑ a ∈ B, if a ∈ O then 1 else 0 : ℕ) ≤ D.card := by
      rw [← card_filter]
      exact (card_le_card (show B.filter (· ∈ O) ⊆ O from fun _ h => (mem_filter.mp h).2)).trans
        card_image_le
    have low (e) : r * (d e).toNat ≤ W e := by
      have he : Sum.elim p z e ≤ 2*r := by cases e with | inl a => exact hp a | inr => exact le_rfl
      cases h : d e <;> simp [W,h]
      omega
    have h₁ : r * (∑ a ∈ B, (d a).toNat) ≤ ∑ a ∈ B, W a := by
      rw [mul_sum]
      exact sum_le_sum fun e _ => low e
    have h₂ : l * (∑ a ∈ B, c a) + r * (∑ a ∈ B, (d a).toNat) ≤
        (∑ a ∈ B, W a) + 2*l * (∑ a ∈ B, (d a).toNat) +
        l * (∑ a ∈ B, if a ∈ O then 1 else 0) := by
      simp only [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      rintro (e|t) _
      · have hlow := ho e
        have := hp e
        cases h : d (.inl e) <;> by_cases he : e ∈ D <;>
          simp [W,c,O,h,he] at hlow ⊢ <;> omega
      cases h : d (.inr t) <;> simp [W,c,z,O,h] <;> omega
    change 6 ≤ ∑ a ∈ B, c a at hbig
    change Odd (∑ a ∈ B, (d a).toNat) at odd
    rw [Nat.odd_iff] at odd
    change 3*r ≤ ∑ a ∈ B, W a
    by_cases hone : (∑ a ∈ B, (d a).toNat) = 1
    · rw [hone,mul_one,mul_one] at h₂
      have h₃ := Nat.mul_le_mul_left l h₀
      by_contra! hbad
      have high (a) (ha : a ∈ B) (he : Sum.elim p z a = 2*r) : d a = true := by
        by_contra! h
        have ht := single_le_sum (s := B) (f := fun b => W b - r * (d b).toNat)
          (fun _ _ => Nat.zero_le _) ha
        rw [sum_tsub_distrib B (f := W) (g := fun e => r * (d e).toNat) (fun e _ => low e),
          ← mul_sum,hone,mul_one] at ht
        have hw : W a = 2*r := by simp [W,h,he]
        dsimp only at ht
        rw [hw,Bool.eq_false_iff.mpr h,Bool.toNat_false,mul_zero,tsub_zero] at ht
        omega
      have hbound := hd f hbig (by
        refine (card_le_card (show B.filter (fun a => Sum.elim p z a = 2*r) ⊆
          B.filter (fun a => d a = true) from ?_)).trans ?_
        · intro a ha
          obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨h₁,high a h₁ h₂⟩
        rw [card_filter]
        exact (sum_congr rfl fun a _ => by cases h : d a <;> simp : (∑ a ∈ B,
          if d a = true then 1 else 0 : ℕ) = ∑ a ∈ B, (d a).toNat).trans_le hone.le)
      change 3*r + 2*l + l * D.card ≤ r + l * (∑ a ∈ B, c a) at hbound
      omega
    rw [mul_comm]
    exact (Nat.mul_le_mul_left r (by omega)).trans h₁
  · rw [hx]
    exact split_local hl hg hm Function.injective_id hr (z := z) ht x
  · rw [hx]
    exact (all_local hg hm (fun _ => by unfold z; omega) hr (z := z) ht x).left z

#print axioms spread_rates

variable {q : ℕ} {X : Fin (3*q) → Finset E}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem pair_rate_bound {n : ℕ} (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = n * p e)
    (B : Finset E) (hb : B.card = 2)
    (h : n * (∑ d ∈ B, p d) ≤ 2*q ∨ 4*q ≤ n * (∑ d ∈ B, p d)) :
    (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q := by
  let k i := (X i ∩ B).card
  let u i : ℕ := if Odd (k i) then 1 else 0
  have hsum : (∑ i, k i) = n * ∑ d ∈ B, p d := by
    unfold k
    rw [sum_inter_counts,sum_congr rfl fun e _ => hf e,mul_sum]
  have hu : (∑ i, u i) ≤ ∑ i, k i := by
    apply sum_le_sum
    intro i _
    unfold u
    split
    · next h => obtain ⟨m,hm⟩ := h; omega
    omega
  have ht : (∑ i, k i) + (∑ i, u i) ≤ 3*q*2 := by
    rw [← sum_add_distrib]
    refine (sum_le_card_nsmul _ _ 2 ?_).trans_eq (by simp)
    intro i _
    have hm : k i ≤ 2 := le_trans (card_le_card inter_subset_right) hb.le
    unfold u
    split
    · next h => obtain ⟨m,hm'⟩ := h; omega
    omega
  change (∑ i, u i) ≤ 2*q
  omega

omit [Fintype V] in
/-- At an odd total, each pair or its complement has total different
from three. A total of six also works if all rates are even. -/
theorem odd_rate_pair (hg : Quartic g) (he : ∀ i, EvenState g (X i))
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (ht : Odd (∑ e ∈ star g v, p e) ∨ ∀ e ∈ star g v, Even (p e))
    (B : Finset E) (hs : B ⊆ star g v) (hb : B.card = 2) :
    (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q := by
  have bound (S : Finset E) (hS : S.card = 2) (h : (∑ d ∈ S, p d) ≠ 3) :
      (∑ i, if Odd (X i ∩ S).card then 1 else 0 : ℕ) ≤ 2*q := by
    apply pair_rate_bound hf _ hS
    rcases lt_or_gt_of_ne h with h|h
    · exact .inl ((Nat.mul_le_mul_left q (show ∑ d ∈ S, p d ≤ 2 by omega)).trans_eq (mul_comm _ _))
    exact .inr ((mul_comm 4 q).trans_le (Nat.mul_le_mul_left q h))
  by_cases h : (∑ e ∈ B, p e) = 3
  · have hh : (∑ e ∈ star g v \ B, p e) ≠ 3 := by
      intro hh
      rcases ht with ht|ht
      · rw [← sum_sdiff hs,hh,h] at ht
        exact absurd ht (by decide)
      have hl := Finset.even_sum (s := B) (f := p) (fun e he => ht e (hs he))
      rw [h] at hl
      exact absurd hl (by decide)
    simpa only [fun i => odd_other_pair hs (he i)] using
      bound (star g v \ B) (by rw [card_sdiff hs,hg.degree,hb]) hh
  exact bound B hb h

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem mono_of_spread {k δ : ℕ} {B C : Finset E} (hb : B.card = 2) (hc : C.card = 2)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = k * p e)
    (hodd : ∀ i, Odd (X i ∩ C).card ↔ Odd (X i ∩ B).card)
    (ho : (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) = 2*q)
    (hlt : (∑ e ∈ B, p e) + δ ≤ ∑ e ∈ C, p e)
    (P : Fin (3*q) → Prop) [DecidablePred P]
    (hm : ∀ i, P i → ((X i ∩ B).card = 0 ∧ (X i ∩ C).card = 0) ∨
      ((X i ∩ B).card = 2 ∧ (X i ∩ C).card = 2)) :
    2 * (∑ i, if P i then 1 else 0 : ℕ) + k * δ ≤ 2*q := by
  have hsum (F : Finset E) : (∑ i, (X i ∩ F).card) = k * ∑ d ∈ F, p d := by
    rw [sum_inter_counts,sum_congr rfl fun e _ => hf e,mul_sum]
  have hw : (∑ i, (X i ∩ C).card) + 2 * (∑ i, if Odd (X i ∩ B).card then 1 else 0) +
      2 * (∑ i, if P i then 1 else 0) ≤ (∑ i, (X i ∩ B).card) + (∑ _ : Fin (3*q), 2) := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h₁ := (card_le_card (inter_subset_right (s₁ := X i))).trans hb.le
    have h₂ := (card_le_card (inter_subset_right (s₁ := X i))).trans hc.le
    have h₃ := hodd i
    by_cases hP : P i
    · rcases hm i hP with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,hP,Nat.odd_iff]
    simp only [Nat.odd_iff,if_neg hP] at h₃ ⊢
    split_ifs <;> omega
  rw [hsum,hsum,ho,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hw
  have hgap := Nat.mul_le_mul_left k hlt
  rw [mul_add] at hgap
  omega

omit [Fintype V] in
/-- The gap between the two totals forces split rows on which each
marked pair agrees. Only the other agreements can be monochrome. -/
theorem spread_mono {k δ : ℕ} (hg : Quartic g) (he : ∀ i, EvenState g (X i))
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = k * p e)
    {B : Finset E} (hs : B ⊆ star g v) (hb : B.card = 2)
    (ho : (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) = 2*q)
    (ht : (∑ e ∈ B, p e) + δ ≤ ∑ e ∈ star g v \ B, p e ∨
      (∑ e ∈ star g v \ B, p e) + δ ≤ ∑ e ∈ B, p e) (a : E) :
    2 * (∑ i, if ∀ e ∈ star g v, decide (e ∈ X i) = decide (a ∈ X i) then 1 else 0 : ℕ) +
      k * δ ≤ 2*q := by
  let C := star g v \ B
  let P i := ∀ e ∈ star g v, decide (e ∈ X i) = decide (a ∈ X i)
  have hc : C.card = 2 := by unfold C; rw [card_sdiff hs,hg.degree,hb]
  have hodd (i) : Odd (X i ∩ C).card ↔ Odd (X i ∩ B).card := odd_other_pair hs (he i)
  have hm (i) (hi : P i) : ((X i ∩ B).card = 0 ∧ (X i ∩ C).card = 0) ∨
      ((X i ∩ B).card = 2 ∧ (X i ∩ C).card = 2) := by
    by_cases ha : a ∈ X i
    · have hh : star g v ⊆ X i := fun e he => by simpa [ha] using hi e he
      right
      rw [inter_eq_right.mpr (hs.trans hh),inter_eq_right.mpr
        (show C ⊆ X i from (show C ⊆ star g v from sdiff_subset).trans hh)]
      exact ⟨hb,hc⟩
    have hh (F) (hh : F ⊆ star g v) : (X i ∩ F).card = 0 := by
      rw [card_eq_zero,← disjoint_iff_inter_eq_empty]
      exact disjoint_left.mpr fun e he h' => by simpa [he,ha] using hi e (hh h')
    exact .inl ⟨hh B hs,hh C sdiff_subset⟩
  rcases ht with h|h
  · exact mono_of_spread hb hc hf hodd ho h P hm
  have ho' : (∑ i, if Odd (X i ∩ C).card then 1 else 0 : ℕ) = 2*q := by
    simpa only [hodd] using (show (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) = 2*q from ho)
  exact mono_of_spread hc hb hf (fun i => (hodd i).symm) ho' h P
    (fun i hi => (hm i hi).imp And.symm And.symm)

omit [Fintype V] in
/-- For rates in thirds, distinct totals give the one-sixth bound. -/
theorem odd_rate_mono (hg : Quartic g) (he : ∀ i, EvenState g (X i))
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    {B : Finset E} (hs : B ⊆ star g v) (hb : B.card = 2)
    (ho : (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) = 2*q)
    (ht : (∑ e ∈ B, p e) ≠ ∑ e ∈ star g v \ B, p e) (a : E) :
    2 * (∑ i, if ∀ e ∈ star g v, decide (e ∈ X i) = decide (a ∈ X i) then 1 else 0 : ℕ) ≤ q := by
  have := spread_mono (δ := 1) hg he hf hs hb ho (by omega) a
  omega

#print axioms spread_mono
#print axioms odd_rate_pair
#print axioms odd_rate_mono
end
end RailBridge.Paired
