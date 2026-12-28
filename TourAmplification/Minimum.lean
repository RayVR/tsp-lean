import TourAmplification.Destinations
import TourAmplification.Joint

/-!
# The least common cost for prescribed destinations

The fractional problem has one edge vector. Its cut constraints use
the probabilities of a parity change. The integral problem can choose
different traversals after the destination is known.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

variable {V E I : Type} [Fintype E] [Fintype I]
    {g : E → V × V} {t : I → V} {b : E → ℕ}
    {y w : E → ℝ} {p A : I → ℝ}

/-- The mean edge vector of any set of choices covers the demand. -/
theorem demand_le_mean (r : I) (hp : ∀ i, 0 ≤ p i)
    {n : I → E → ℕ} (hn : ∀ i, Ends g (b + n i) (t r) (t i) 1) (f : V → Bool) :
    demand g b r t p f ≤ mass g (fun e => ∑ i, p i * n i e) f := by
  have he : mass g (fun e => ∑ i, p i * n i e) f =
      ∑ i, p i * crossing g (n i) f := by
    simp only [mass,crossing,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      split <;> simp
  rw [he]
  refine sum_le_sum fun i _ => ?_
  by_cases h : crossing g b f % 2 = (if f (t r) = f (t i) then 0 else 1)
  · rw [if_pos h]
    exact mul_nonneg (hp i) (Nat.cast_nonneg _)
  rw [if_neg h]
  have ha := hn i f
  rw [crossing_plus] at ha
  have hk : 1 ≤ crossing g (n i) f := by omega
  exact le_mul_of_one_le_right (hp i) (by exact_mod_cast hk)

private theorem mean_cost (w : E → ℝ) (p : I → ℝ) (n : I → E → ℕ) :
    (∑ e, (∑ i, p i * n i e) * w e) = ∑ i, p i * price w (n i) := by
  simp only [price,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring

/-- Turn a bound for all lower estimates into one set of integral choices.
Each choice has minimum cost at its index. Their mean also has minimum cost. -/
theorem mean_minimum {P : I → (E → ℕ) → Prop} {Q : (E → ℝ) → Prop}
    (hw : ∀ e, 0 ≤ w e) (hp : ∀ i, 0 < p i) (hy : Q y)
    (hf : ∀ n : I → E → ℕ, (∀ i, P i (n i)) → Q (fun e => ∑ i, p i * n i e))
    (hb : ∀ z, Q z → ∀ a : I → ℝ, (∀ i n, P i n → a i ≤ price w n) →
      ∑ i, p i * a i ≤ ∑ e, z e * w e) :
    ∃ n : I → E → ℕ, (∀ i, P i (n i)) ∧ (∀ i u, P i u → price w (n i) ≤ price w u) ∧
      Q (fun e => ∑ i, p i * n i e) ∧
      ∀ z, Q z → (∑ e, (∑ i, p i * n i e) * w e) ≤ ∑ e, z e * w e := by
  let L := ∑ e, y e * w e
  choose C hn hc hmin using fun i => price_floor (L / p i) hw (P i)
  have h := hb y hy C hc
  have hget (i : I) : C i ≤ L / p i := by
    rw [le_div_iff₀ (hp i),mul_comm]
    exact (single_le_sum (f := fun i => p i * C i)
      (fun j _ => mul_nonneg (hp j).le (hn j)) (mem_univ i)).trans h
  choose n hn he using fun i => hmin i (hget i)
  refine ⟨n,hn,fun i u hu => (he i).trans_le (hc i u hu),hf n hn,fun z hz => ?_⟩
  rw [mean_cost]
  simp_rw [he]
  exact hb z hz C hc

/-- At a positive probability for every listed end, some set of integral
extensions attains the minimum of the common fractional problem. -/
theorem destination_minimum [Fintype V] (r : I)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : ∀ e, 0 ≤ w e)
    (hy : ∀ e, 0 ≤ y e)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hcut : ∀ f, demand g b r t p f ≤ mass g y f) :
    ∃ n : I → E → ℕ,
      (∀ i, Ends g (b + n i) (t r) (t i) 1) ∧
      (∀ f, demand g b r t p f ≤ mass g (fun e => ∑ i, p i * n i e) f) ∧
      ∀ z : E → ℝ, (∀ e, 0 ≤ z e) → (∀ f, demand g b r t p f ≤ mass g z f) →
        (∑ e, (∑ i, p i * n i e) * w e) ≤ ∑ e, z e * w e := by
  let Q (z : E → ℝ) := (∀ e, 0 ≤ z e) ∧ ∀ f, demand g b r t p f ≤ mass g z f
  have hp' := fun i => (hp i).le
  obtain ⟨n,hn,_,hm,hmin⟩ := mean_minimum
    (P := fun i n => Ends g (b + n) (t r) (t i) 1) (Q := Q) hw hp
    (y := y) ⟨hy,hcut⟩
    (fun n hn => ⟨fun e => sum_nonneg fun i _ => mul_nonneg (hp' i) (Nat.cast_nonneg _),
      demand_le_mean r hp' hn⟩)
    (fun z hz _ ha => destination_bound r hl hw hz.1 hp' hs hz.2 ha)
  exact ⟨n,hn,hm.2,fun z hz hc => hmin z ⟨hz,hc⟩⟩

#print axioms destination_minimum

end
end TourAmplification
