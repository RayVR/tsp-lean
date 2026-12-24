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

/-- The two omissions can be anywhere. All other physical frequencies
can take either value if the local tests hold. -/
theorem two_omissions (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ t, M t ⊆ star g t ∧ (M t).card = 2)
    (hp : ∀ e, p e ≤ 2) {D : Finset E} (hd : D.card ≤ 2)
    (ho : ∀ e ∉ D, 1 ≤ p e)
    (ht : ∀ t, PairTriangle 3 p (M t) 2 ∧ PairTriangle 3 p (star g t \ M t) 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      ∀ t, (∑ i, if Odd (X i ∩ M t).card then 1 else 0) = q * 2 := by
  let z : V → ℕ := fun _ => 2
  have hr (x : V) (h : ∀ i : V, id i ≠ x) : LocalParity 3 p (star g x) := (h x rfl).elim
  refine split_cut_rates (v := id) (p := p) (z := z) hl (by decide : 0 < 3)
    (fun e => le_trans (hp e) (by decide)) (fun _ => by norm_num [z])
      hm Function.injective_id ?_
  intro f hf
  rcases split_cut_or_star hg hl h6 hn id M hm Function.injective_id f hf with
    hbig | ⟨x,hx⟩ | ⟨x,hx⟩
  · intro d odd
    let B := univ.filter fun a => f (manySplit g id M a).1 ≠ f (manySplit g id M a).2
    let c := Sum.elim (fun _ : E => (1 : ℕ)) (fun _ : V => 2)
    let W e := if d e then 3 - Sum.elim p z e else Sum.elim p z e
    let O : Finset (E ⊕ V) := D.image Sum.inl
    have h₀ : (∑ a ∈ B, if a ∈ O then 1 else 0 : ℕ) ≤ 2 := by
      rw [← card_filter]
      exact (card_le_card (show B.filter (· ∈ O) ⊆ O from fun _ h => (mem_filter.mp h).2)).trans
        (card_image_le.trans hd)
    have h₁ : (∑ a ∈ B, (d a).toNat) ≤ ∑ a ∈ B, W a := by
      refine sum_le_sum fun e _ => ?_
      have he : Sum.elim p z e ≤ 2 := by cases e with | inl a => exact hp a | inr => exact le_rfl
      cases h : d e <;> simp [W,h]
      omega
    have h₂ : (∑ a ∈ B, c a) ≤ (∑ a ∈ B, W a) + (∑ a ∈ B, (d a).toNat) +
        ∑ a ∈ B, if a ∈ O then 1 else 0 := by
      simp only [← sum_add_distrib]
      apply sum_le_sum
      rintro (e|t) _
      · have := ho e
        cases h : d (.inl e) <;> by_cases he : e ∈ D <;>
          simp [W,c,O,h,he] at this ⊢
        omega
      cases h : d (.inr t) <;> simp [W,c,z,O,h]
    change 6 ≤ ∑ a ∈ B, c a at hbig
    change Odd (∑ a ∈ B, (d a).toNat) at odd
    rw [Nat.odd_iff] at odd
    change 3 ≤ ∑ a ∈ B, W a
    omega
  · rw [hx]
    exact split_local hl hg hm Function.injective_id hr (z := z) ht x
  · rw [hx]
    exact (all_local hg hm (fun _ => by norm_num [z]) hr (z := z) ht x).left z

#print axioms two_omissions

variable {q : ℕ} {X : Fin (3*q) → Finset E}

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem pair_rate_bound (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (B : Finset E) (hb : B.card = 2) (h : (∑ d ∈ B, p d) ≠ 3) :
    (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q := by
  let k i := (X i ∩ B).card
  let u i : ℕ := if Odd (k i) then 1 else 0
  have hsum : (∑ i, k i) = q * ∑ d ∈ B, p d := by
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
  rcases lt_or_gt_of_ne h with h|h
  · have hh := Nat.mul_le_mul_left q (show ∑ d ∈ B, p d ≤ 2 by omega)
    omega
  have hh := Nat.mul_le_mul_left q (show 4 ≤ ∑ d ∈ B, p d by omega)
  omega

omit [Fintype V] in
/-- At an odd total, each pair or its complement has total different
from three. A total of six also works if all rates are even. -/
theorem odd_rate_pair (hg : Quartic g) (he : ∀ i, EvenState g (X i))
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (ht : Odd (∑ e ∈ star g v, p e) ∨ ∀ e ∈ star g v, Even (p e))
    (B : Finset E) (hs : B ⊆ star g v) (hb : B.card = 2) :
    (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q := by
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
      pair_rate_bound hf (star g v \ B) (by rw [card_sdiff hs,hg.degree,hb]) hh
  exact pair_rate_bound hf B hb h

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem mono_of_spread {B C : Finset E} (hb : B.card = 2) (hc : C.card = 2)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (hodd : ∀ i, Odd (X i ∩ C).card ↔ Odd (X i ∩ B).card)
    (ho : (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) = 2*q)
    (hlt : (∑ e ∈ B, p e) < ∑ e ∈ C, p e)
    (P : Fin (3*q) → Prop) [DecidablePred P]
    (hm : ∀ i, P i → ((X i ∩ B).card = 0 ∧ (X i ∩ C).card = 0) ∨
      ((X i ∩ B).card = 2 ∧ (X i ∩ C).card = 2)) :
    2 * (∑ i, if P i then 1 else 0 : ℕ) ≤ q := by
  have hsum (F : Finset E) : (∑ i, (X i ∩ F).card) = q * ∑ d ∈ F, p d := by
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
  have hgap := Nat.mul_le_mul_left q (show (∑ e ∈ B, p e) + 1 ≤ ∑ e ∈ C, p e from hlt)
  rw [mul_add,mul_one] at hgap
  omega

omit [Fintype V] in
/-- Different totals on the two marked halves leave at most one sixth
of the rows with a monochrome star. -/
theorem odd_rate_mono (hg : Quartic g) (he : ∀ i, EvenState g (X i))
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    {B : Finset E} (hs : B ⊆ star g v) (hb : B.card = 2)
    (ho : (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) = 2*q)
    (ht : (∑ e ∈ B, p e) ≠ ∑ e ∈ star g v \ B, p e) (a : E) :
    2 * (∑ i, if ∀ e ∈ star g v, decide (e ∈ X i) = decide (a ∈ X i) then 1 else 0 : ℕ) ≤ q := by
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
  rcases lt_or_gt_of_ne ht with h|h
  · exact mono_of_spread hb hc hf hodd ho h P hm
  have ho' : (∑ i, if Odd (X i ∩ C).card then 1 else 0 : ℕ) = 2*q := by
    simpa only [hodd] using (show (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) = 2*q from ho)
  exact mono_of_spread hc hb hf (fun i => (hodd i).symm) ho' h P
    (fun i hi => (hm i hi).imp And.symm And.symm)

#print axioms odd_rate_pair
#print axioms odd_rate_mono
end
end RailBridge.Paired
