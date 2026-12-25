import ManyPairs.LocalBounds
import ManyPairs.LocalLaw
import FourComplements

/-!
# Increase all frequencies of a change by the same factor

The frequencies are initially zero, one third or two thirds.
Reserve some probability for the empty change. On each cut the
cheapest pattern selects the high edges. If their number is even,
a cheapest odd pattern differs on one low edge whenever possible.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} {q r : ℕ} {p : E → ℕ}

/-- The odd pattern tests at denominator 2q+r with numerators
zero, q and 2q depend only on two counts. -/
theorem cut_capacity_iff (hp : ∀ e, p e ≤ 2) (hr : r ≤ q) (B : Finset E) :
    let l := (B.filter fun e => p e = 1).card
    let h := (B.filter fun e => p e = 2).card
    LocalParity (2*q+r) (fun e => q * p e) B ↔
      (Odd h → 2*q+r ≤ q*l + r*h) ∧ (Even h → 0 < l → 2*q ≤ q*l + r*h) := by
  classical
  intro l h
  let t (e) := decide (p e = 2)
  let c (e : E) (b : Bool) := if b then 2*q+r - q*p e else q*p e
  have ht : (∑ e ∈ B, (t e).toNat) = h := by
    simp only [t,h,card_filter]
    exact sum_congr rfl fun e _ => by by_cases he : p e = 2 <;> simp [he]
  have hc : (∑ e ∈ B, c e (t e)) = q*l + r*h := by
    simp only [l,h,card_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    have := hp e
    unfold c t
    interval_cases p e <;> simp
    omega
  constructor
  · intro hh
    constructor
    · intro ho
      rw [← hc]
      exact hh t (by rw [ht]; exact ho)
    intro he hl
    obtain ⟨e,he'⟩ := card_pos.mp hl
    obtain ⟨heB,hpe⟩ := mem_filter.mp he'
    let d (a : E) := if a = e then true else t a
    have hd : (∑ a ∈ B, (d a).toNat) = h + 1 := by
      rw [← ht,← add_sum_erase _ _ heB,← add_sum_erase B (fun a => (t a).toNat) heB,
        sum_congr rfl (show ∀ a ∈ B.erase e, (d a).toNat = (t a).toNat from
          fun a ha => by rw [show d a = t a from if_neg (mem_erase.mp ha).1])]
      simp [d,t,hpe,add_comm]
    have hcost : (∑ a ∈ B, c a (d a)) = q*l + r*h + r := by
      rw [← hc,← add_sum_erase _ _ heB,← add_sum_erase B (fun a => c a (t a)) heB,
        sum_congr rfl (show ∀ a ∈ B.erase e, c a (d a) = c a (t a) from
          fun a ha => by rw [show d a = t a from if_neg (mem_erase.mp ha).1])]
      simp [d,t,c,hpe]
      omega
    have hu : 2*q+r ≤ ∑ a ∈ B, c a (d a) := hh d (by rw [hd]; exact he.add_one)
    omega
  rintro ⟨ho,he⟩ d hd
  change 2*q+r ≤ ∑ e ∈ B, c e (d e)
  have hm (e) : c e (t e) ≤ c e (d e) := by
    have := hp e
    unfold c t
    interval_cases p e <;> cases d e <;> simp <;> omega
  rcases Nat.even_or_odd h with heven|hodd
  · obtain ⟨e,heB,hdiff⟩ : ∃ e ∈ B, t e ≠ d e := by
      by_contra! heq
      rw [← ht,sum_congr rfl fun a ha => congrArg Bool.toNat (heq a ha)] at heven
      exact (Nat.not_even_iff_odd.mpr hd) heven
    have hsum := sum_le_sum (s := B.erase e) fun a _ => hm a
    rw [← add_sum_erase _ _ heB] at hc ⊢
    have hp' := hp e
    by_cases hl : 0 < l
    · have hh := he heven hl
      have hgap : c e (t e) + r ≤ c e (d e) := by
        unfold c t
        unfold t at hdiff
        interval_cases h : p e <;> cases hd' : d e <;> simp [h,hd'] at hdiff ⊢ <;> omega
      omega
    have hl' : p e ≠ 1 := fun h1 => hl (card_pos.mpr ⟨e,mem_filter.mpr ⟨heB,h1⟩⟩)
    have ha : p e = 0 ∨ p e = 2 := by omega
    rcases ha with h₀ | h₂
    · simp [t,h₀] at hdiff
      simp [c,h₀,hdiff]
    have hh : 0 < h := card_pos.mpr ⟨e,mem_filter.mpr ⟨heB,h₂⟩⟩
    have hh' : 2 ≤ h := by rw [Nat.even_iff] at heven; omega
    have hh'' : r*2 ≤ r*h := Nat.mul_le_mul_left _ hh'
    simp [t,h₂] at hdiff
    rw [show c e (t e) = r by simp [c,t,h₂]; omega] at hc
    rw [show c e (d e) = q*2 by simp [c,hdiff,h₂]]
    omega
  exact (ho hodd).trans (hc ▸ sum_le_sum fun e _ => hm e)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {g : E → V × V}

/-- Reserve q-r of 3q units for the empty change. On each edge
the total number of changes must be q times its original numerator.
A common multiple of all counts is permitted. -/
theorem reserve_changes_iff (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : ∀ e, p e ≤ 2)
    (hq : 0 < q) (hr : r ≤ q) :
    (∀ U : Finset V,
      let l := ((border g U).filter fun e => p e = 1).card
      let h := ((border g U).filter fun e => p e = 2).card
      (Odd h → 2*q+r ≤ q*l + r*h) ∧ (Even h → 0 < l → 2*q ≤ q*l + r*h)) ↔
    ∃ a : ℕ, 0 < a ∧ ∃ X : Fin ((2*q+r)*a) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) = a * (q * p e) := by
  have hcap (e) : q * p e ≤ 2*q+r := by
    have := Nat.mul_le_mul_left q (hp e)
    omega
  constructor
  · intro hc
    apply parity_cut_rates hl _ (by omega) _ hcap
    intro f F hF
    let U := univ.filter (fun v => f v)
    have heq : (univ.filter fun a => f (g a).1 ≠ f (g a).2) = border g U := by
      ext e
      cases h : f (g e).1 <;> cases h' : f (g e).2 <;> simp [U,border,h,h']
    refine LocalParity.cut ?_ hF
    rw [heq]
    exact (cut_capacity_iff hp hr _).mpr (hc U)
  rintro ⟨a,ha,X,he,hf⟩ U
  exact (cut_capacity_iff hp hr _).mp
    (LocalParity.of_rows hcap ha X (fun i => even_inter_border (he i) U) hf)

/-- For feasible initial frequencies one cut pattern prevents
a prescribed row of mass one sixth. The cut must have three high
changes and no low change. -/
theorem reserve_sixth_iff (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : ∀ e, p e ≤ 2)
    {a : ℕ} (ha : 0 < a) {X : Fin (3*a) → Finset E} (he : ∀ i, EvenState g (X i))
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = a * p e) :
    (∀ U : Finset V, ((border g U).filter fun e => p e = 1).card = 0 →
      ((border g U).filter fun e => p e = 2).card ≠ 3) ↔
    ∃ b : ℕ, 0 < b ∧ ∃ Y : Fin (5*b) → Finset E,
      (∀ i, EvenState g (Y i)) ∧
      ∀ e, (∑ i, if e ∈ Y i then 1 else 0) = b * (2 * p e) := by
  have hb := (reserve_changes_iff (q := 1) (r := 1) hl hp (by decide) le_rfl).mpr
    ⟨a,ha,X,he,by simpa using hf⟩
  rw [← reserve_changes_iff (q := 2) (r := 1) hl hp (by decide) (by decide)]
  constructor
  · intro hn U
    specialize hb U
    specialize hn U
    simp only [Nat.even_iff,Nat.odd_iff] at hb ⊢
    omega
  intro h U he' hh
  have := (h U).1 (hh.symm ▸ (by decide : Odd 3))
  rw [hh,he'] at this
  omega

#print axioms cut_capacity_iff
#print axioms reserve_changes_iff
#print axioms reserve_sixth_iff

end
end RailBridge.Paired
