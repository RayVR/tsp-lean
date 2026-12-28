import TourAmplification.Multiply
import TourAmplification.Removal
import ShoreTour

/-!
# Strict improvement of a ratio by removal of one heavy edge

Deleting the pair costs at most one copy in the open state and
two copies in the disconnected state. The fractional saving is
proportional to its mass in the subtour point.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V] {x c : V → V → ℝ}
    {s t r : V} {d : ℕ} {G : ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem Spans.connected {E : Type} [Fintype E] {g : E → V × V} {m : E → ℕ}
    (hc : Spans g m) : Connected g (univ.filter fun e => 0 < m e) := by
  intro f hf i j
  by_contra h
  have hh : crossing g m f = 0 := sum_eq_zero fun e _ => by
    by_cases hm : 0 < m e
    · exact if_neg (not_not.mpr (hf e (mem_filter.mpr ⟨mem_univ _,hm⟩)))
    simp [Nat.eq_zero_of_le_zero (not_lt.mp hm)]
  exact (hc f ⟨i,j,h⟩).ne hh.symm

theorem close [Nontrivial V]
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (r : V) (m : Pair V → ℕ) (k : ℕ)
    (hc : Reaches Subtype.val m s t) (hfull : k = 0 → Spans Subtype.val m)
    (hp : Ends Subtype.val m s t (k%2)) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ price (label c) m + c s t * k := by
  let g : Pair V ⊕ Unit → V × V := Sum.elim Subtype.val (fun _ => (s,t))
  let n : Pair V ⊕ Unit → ℕ := Sum.elim m (fun _ => k)
  have ha (f) : crossing g n f = crossing Subtype.val m f + if f s ≠ f t then k else 0 := by
    simp [g,n,crossing,Fintype.sum_sum_type]
  have hs' : Spans g n := by
    intro f hf
    rw [ha]
    by_cases hk : k = 0
    · exact Nat.add_pos_left (hfull hk f hf) _
    by_cases h : f s = f t
    · exact Nat.add_pos_left (hc f hf h) _
    rw [if_pos h]
    omega
  have he (f) : Even (crossing g n f) := by
    have hx := hp f
    rw [Nat.even_iff,ha]
    by_cases h : f s = f t
    · rw [if_pos h] at hx
      simpa [h] using hx
    rw [if_neg h] at hx
    rw [if_pos h]
    omega
  obtain ⟨l,hm,hcost⟩ := copies_tour g n hs'.connected he id Function.surjective_id r
  refine ⟨l,hm,?_⟩
  simpa [g,n,price,label,Fintype.sum_sum_type] using hcost c hs hz ht

theorem segment_of_pair (hv : 3 ≤ Fintype.card V) (hx : SubtourFeasible x)
    (h : s ≠ t) (hd : NatScaled d x) (he : ∃ k : ℕ, Even k ∧ (d : ℝ) * x s t = k)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hl : ∀ l, IsTour r l → G ≤ pathCost c r l r) :
    Segment d Subtype.val (label (residual x s t)) (label c) s t
      (objective c x - x s t * c s t) G (G - c s t) (2 * c s t) := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have low (m : Pair V → ℕ) (k : ℕ)
      (hc : Reaches Subtype.val m s t) (hfull : k = 0 → Spans Subtype.val m)
      (hp : Ends Subtype.val m s t (k%2)) :
      G ≤ price (label c) m + c s t * k := by
    obtain ⟨l,hm,hc'⟩ := close hs hz ht r m k hc hfull hp
    exact (hl l hm).trans hc'
  refine ⟨removed_data hx h hd he hs hn,h,removed_cut hv hx h,?_,?_,?_⟩
  · intro m hm hp
    have hl' : Reaches Subtype.val m s t := fun f hf _ => hm f hf
    simpa using low m 0 hl' (fun _ => hm) hp
  · intro m hm hp
    have hl' : Reaches Subtype.val m s t := fun f hf _ => hm f hf
    have := low m 1 hl' (fun _ => hm) hp
    norm_num at this
    linarith
  intro m hm hp
  have := low m 2 hm (by simp) hp
  norm_num at this
  linarith

/-- Each chain can lose the full disconnection allowance only once. -/
theorem amplify {k : ℕ} (hk : 2 ≤ k) (hv : 3 ≤ Fintype.card V) (hx : SubtourFeasible x)
    (h : s ≠ t) (hd : NatScaled d x) (hd' : Even d)
    (he : ∃ k : ℕ, Even k ∧ (d : ℝ) * x s t = k)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hl : ∀ l, IsTour r l → G ≤ pathCost c r l r) :
    Realizes d (3*(k*Fintype.card V)+2) (3*k*(objective c x - x s t*c s t))
      (3*k*G - 2*(k+1)*c s t) := by
  have hg := segment_of_pair hv hx h hd he hs hz hn ht hl
  have hm := hg.multiply hd' (C := 0) le_rfl (by linarith [hn s t]) k (by omega)
  have heq : 2 * c s t ≤ k * c s t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (hn s t)
  simp only [add_zero,mul_zero,sub_zero] at hm
  convert hm using 1
  · ring
  · rw [min_eq_right (by linarith)]
    ring

#print axioms amplify

end
end TourAmplification
