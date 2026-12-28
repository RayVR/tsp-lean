import TourAmplification.Force

/-!
# The exact common cost of connected walks with prescribed visits

The destinations, the edge prices and the probabilities are arbitrary.
The initial cut condition makes connectivity automatic at each destination.
A single fractional vector then gives the full minimum.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


namespace Visits
variable {V E I J : Type} [Fintype E] [Fintype J]
    {c : J → V} {g : E → (V ⊕ J) × (V ⊕ J)}
    {t : I → V} {x w : E → ℝ} {p A : I → ℝ}

variable [Fintype I] [Fintype V]

/-- Minimum cost for each destination and for the full law of destinations.
The visits can use different edges in different walks. -/
theorem minimum (r : I) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hcut : ∀ f, need c t p r f ≤ mass g x f)
    (hf : ∀ i, Forces c g (t r) (t i)) :
    ∃ m : I → E → ℕ,
      (∀ i, Accepts c g (m i) (t r) (t i)) ∧
      (∀ i, Spans (project c g) (m i) ∧ Ends (project c g) (m i) (t r) (t i) 1) ∧
      (∀ i n, Accepts c g n (t r) (t i) → price w (m i) ≤ price w n) ∧
      (∀ f, need c t p r f ≤ mass g (fun e => ∑ i, p i * m i e) f) ∧
      ∀ z : E → ℝ, (∀ e, 0 ≤ z e) → (∀ f, need c t p r f ≤ mass g z f) →
        (∑ e, (∑ i, p i * m i e) * w e) ≤ ∑ e, z e * w e := by
  let Q (z : E → ℝ) := (∀ e, 0 ≤ z e) ∧ ∀ f, need c t p r f ≤ mass g z f
  have hp' := fun i => (hp i).le
  obtain ⟨m,hm,hlow,hz,hmin⟩ := mean_minimum
    (P := fun i n => Accepts c g n (t r) (t i)) (Q := Q) hw hp
    (y := x) ⟨hx,hcut⟩
    (fun m hm => ⟨fun e => sum_nonneg fun i _ => mul_nonneg (hp' i) (Nat.cast_nonneg _),
      necessary r hp' hm⟩)
    (fun z hz _ ha => bound r hl hw hz.1 hp' hs hz.2 ha)
  exact ⟨m,hm,fun i => ⟨(hf i).spans (hm i),(hm i).ends⟩,hlow,hz.2,
    fun z hn hc => hmin z ⟨hn,hc⟩⟩

/-- For one closed and two open walks, a cut needs zero, one, two or three units.
A separated pair of copies reverses its parity test. -/
def quota (c : J → V) (s u : V) (z : V ⊕ J → Bool) : ℕ :=
  if z (.inl s) = z (.inl u) then
    if crossing (copies c) (fun _ => 1) z % 2 = 0 then 0 else 3
  else
    if crossing (copies c) (fun _ => 1) z % 2 = 0 then 2 else 1

private def law (i : Bool) : ℝ := if i then 2/3 else 1/3
private def dest (s u : V) (i : Bool) := if i then u else s

omit [Fintype V] in
theorem quota_eq (s u : V) (z : V ⊕ J → Bool) :
    (quota c s u z : ℝ) = 3 * need c (dest s u) law false z := by
  rcases Nat.mod_two_eq_zero_or_one (crossing (copies c) (fun _ => 1) z) with h|h <;>
    by_cases he : z (.inl s) = z (.inl u) <;>
    norm_num [quota,need,Fintype.sum_bool,law,dest,he,h]

/-- A sufficient cut test with integral conclusions. The input vector
can use real weights, with no degree, support size or density conditions. -/
theorem joint {s u : V} (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e)
    (hcut : ∀ f, (quota c s u f : ℝ) ≤ mass g x f)
    (h0 : Forces c g s s) (h1 : Forces c g s u) :
    ∃ m n, Accepts c g m s s ∧ Accepts c g n s u ∧
      Spans (project c g) m ∧ Ends (project c g) m s u 0 ∧
      Spans (project c g) n ∧ Ends (project c g) n s u 1 ∧
      price w m + 2*price w n ≤ ∑ e, x e * w e := by
  have hc (f) : need c (dest s u) law false f ≤ mass g (fun e => x e / 3) f := by
    have h := hcut f
    rw [quota_eq] at h
    have he : mass g (fun e => x e / 3) f = mass g x f / 3 := by
      rw [mass,mass,sum_div]
      exact sum_congr rfl fun e _ => by split <;> simp
    rw [he]
    linarith
  have hf (i) : Forces c g (dest s u false) (dest s u i) := by
    cases i
    · exact h0
    exact h1
  have hx' (e) := div_nonneg (hx e) (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨m,hm,hs,_,_,hmin⟩ := minimum false hl hw hx'
    (fun i => by cases i <;> norm_num [law]) (by norm_num [law,Fintype.sum_bool]) hc hf
  have h := hmin _ hx' hc
  refine ⟨m false,m true,hm false,hm true,(hs false).1,
    fun f => by simpa [dest] using (hs false).2 f,(hs true).1,(hs true).2,?_⟩
  have h' : price w (m false) + 2 * price w (m true) =
      3 * ∑ e, (∑ i, law i * m i e) * w e := by
    rw [price,price,Finset.mul_sum,← sum_add_distrib,Finset.mul_sum]
    exact sum_congr rfl fun e _ => by
      norm_num [Fintype.sum_bool,law]
      ring
  rw [h']
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by ring

#print axioms minimum
#print axioms joint

end Visits
end
end TourAmplification
