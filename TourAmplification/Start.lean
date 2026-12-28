import TourAmplification.Destinations
import TreeMarginals
import JointFee

/-!
# Spanning walks with prescribed destination probabilities

For each cut, twice the destination mass on either side is a lower
bound on the required capacity. A single spanning set of cost at most
the fractional cost suffices as a starting point for every root.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

open RailBridge
variable {V E I : Type} [Fintype E] [Fintype I]
    {g : E → V × V} {t : I → V} {b : E → ℕ}
    {y w : E → ℝ} {p A : I → ℝ}
variable {x : E → ℝ}

/-- The total probability of destinations on the specified side. -/
def sideMass (t : I → V) (p : I → ℝ) (f : V → Bool) (z : Bool) : ℝ :=
  ∑ i, if f (t i) = z then p i else 0

theorem side_sum (t : I → V) (p : I → ℝ) (f : V → Bool) :
    sideMass t p f false + sideMass t p f true = ∑ i, p i := by
  rw [sideMass,sideMass,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases f (t i) <;> simp

private theorem spanning_start [Fintype V] (r : I)
    (hs : ∑ i, p i = 1)
    (hx : ∀ e, 0 ≤ x e) (hw : ∀ e, 0 ≤ w e)
    (hc : ∀ f, Nonconstant f → ∀ z, 2 * sideMass t p f z ≤ mass g x f) :
    ∃ b, Spans g b ∧ price w b ≤ ∑ e, x e * w e := by
  classical
  letI : Nonempty V := ⟨t r⟩
  have hall : Connected g univ := by
    intro f hf u v
    by_contra h
    have hn : Nonconstant f := ⟨u,v,h⟩
    have hh : mass g x f = 0 := by
      exact sum_eq_zero fun e he => if_neg (not_not.mpr (hf e he))
    linarith [hc f hn true,hc f hn false,side_sum t p f]
  have hpin (f : V → Bool) (ht : ∃ u, f u = true) :
      2 ≤ (∑ e, if f (g e).1 ≠ f (g e).2 then x e else 0) +
        ∑ i, if f (t i) then 2*p i else 0 := by
    have he : (∑ i, if f (t i) then 2*p i else 0) = 2 * sideMass t p f true := by
      simp [sideMass,mul_sum,mul_ite]
    rw [he]
    change 2 ≤ mass g x f + _
    by_cases hn : Nonconstant f
    · linarith [hc f hn false,side_sum t p f]
    obtain ⟨u,hu⟩ := ht
    have hall (v : V) : f v = true :=
      Eq.trans (not_not.mp fun h => hn ⟨v,u,h⟩) hu
    simp [mass,sideMass,hall,hs]
  have hpart : PartitionBounds (fun _ : Unit => g) (fun _ => ∅) (fun _ => 1) x := by
    intro P z hz
    have hr := pin_rank hall t x hx (fun i => 2*p i) (by rw [← mul_sum,hs,mul_one]) hpin P
    rw [Fintype.sum_unique,one_mul]
    exact le_trans (Nat.cast_le.mpr (labels_le_repair_rank hall (z ()) (hz ()))) hr
  obtain ⟨F,hf,hc'⟩ := joint_fee (fun _ => hall) (fun _ => zero_le_one) hpart w hw
  have hf' : Connected g (F ()) := by simpa using hf ()
  let b : E → ℕ := fun e => if e ∈ F () then 1 else 0
  refine ⟨b,?_,?_⟩
  · rintro f ⟨i,j,h⟩
    by_contra! hh
    apply h
    apply hf' f _ i j
    intro e he
    by_contra hm
    have hle : (if f (g e).1 ≠ f (g e).2 then b e else 0) ≤ crossing g b f :=
      single_le_sum (f := fun e => if f (g e).1 ≠ f (g e).2 then b e else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ e)
    rw [if_pos hm,show b e = 1 by simp [b,he]] at hle
    omega
  simpa [price,b,mul_ite] using hc'

theorem demand_side (r : I) (f : V → Bool) :
    demand g b r t p f = sideMass t p f
      (if crossing g b f % 2 = 0 then !(f (t r)) else f (t r)) := by
  have h (n : ℕ) (a c : Bool) (x : ℝ) :
      (if n % 2 = (if a = c then 0 else 1) then 0 else x) =
      if c = (if n % 2 = 0 then !a else a) then x else 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with hn|hn <;>
      cases a <;> cases c <;> simp [hn]
  exact sum_congr rfl fun i _ => h _ _ _ _

theorem half_demand (r : I)
    (hc : ∀ f, Nonconstant f → ∀ z, 2 * sideMass t p f z ≤ mass g x f) (f : V → Bool) :
    demand g b r t p f ≤ mass g (fun e => x e / 2) f := by
  by_cases hn : Nonconstant f
  · have hd : mass g (fun e => x e / 2) f = mass g x f / 2 := by
      rw [mass,mass,sum_div]
      exact sum_congr rfl fun e _ => by split <;> simp
    rw [hd,demand_side,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact hc _ hn _
  have h : f = fun _ => f (t r) := by
    funext v
    exact not_not.mp fun he => hn ⟨v,t r,he⟩
  rw [h]
  simp [demand,crossing,mass]

/-- Start with any spanning multigraph. The mean extra cost is at most
half the fractional cost, for any start and the given law of the end. -/
theorem with_start [Fintype V] (r : I)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : ∀ e, 0 ≤ x e) (hw : ∀ e, 0 ≤ w e)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : ∀ f, Nonconstant f → ∀ z, 2 * sideMass t p f z ≤ mass g x f)
    (hb : Spans g b)
    (ha : ∀ i n, Spans g n → Ends g n (t r) (t i) 1 → A i ≤ price w n) :
    ∑ i, p i * A i ≤ price w b + (∑ e, x e * w e) / 2 := by
  have hh (i : I) (n : E → ℕ) (he : Ends g (b + n) (t r) (t i) 1) :
      A i - price w b ≤ price w n := by
    have h := ha i _ (hb.plus n) he
    rw [price_plus] at h
    linarith
  have H := destination_bound r hl hw (fun e => div_nonneg (hx e) (by norm_num : (0:ℝ) ≤ 2))
    hp hs (half_demand r hc) hh
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul,div_mul_eq_mul_div,← sum_div] at H
  linarith

/-- One fractional vector gives a bound for every starting point.
The destination probabilities need not be rational. -/
theorem destination_walks [Fintype V] (r : I)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : ∀ e, 0 ≤ x e) (hw : ∀ e, 0 ≤ w e)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : ∀ f, Nonconstant f → ∀ z, 2 * sideMass t p f z ≤ mass g x f)
    (ha : ∀ i n, Spans g n → Ends g n (t r) (t i) 1 → A i ≤ price w n) :
    2 * ∑ i, p i * A i ≤ 3 * ∑ e, x e * w e := by
  obtain ⟨b,hb,hc'⟩ := spanning_start r hs hx hw hc
  linarith only [with_start r hl hx hw hp hs hc hb ha,hc']

#print axioms destination_walks
end
end TourAmplification
