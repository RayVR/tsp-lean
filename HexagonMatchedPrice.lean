import HexagonPrices

/-!
# Price of a matched square

Each matched edge has one active endpoint.
In each bit state, the square cost equals the heavy price or the light price.
-/

namespace Hexagon

open Finset

private lemma heavy_slot_count {V E : Type} (w : Wiring V E)
    (h : V → Slot) (n : E → ℕ) (a : V → Bool) (s : E → Bool) (z : Bool)
    (e : E) (b : Bool) (hpb : (w.port (e, b)).2 = h (w.port (e, b)).1) :
    w.axisCount h n a s z (.inr (.inl (w.port (e, b)))) = if n e = 2 then 0 else 1 := by
  have hedge : w.edge (w.port (e, b)).1 (h (w.port (e, b)).1) = e := by
    rw [← hpb, w.port_edge]
  rcases hport : w.port (e, b) with ⟨v, i⟩
  rw [hport] at hpb hedge
  dsimp only at hpb hedge
  dsimp only [Wiring.axisCount, axisHeavy]
  rw [if_pos hpb, hedge]
  by_cases hn : n e = 2 <;> simp [hn]

private lemma light_slot_count {V E : Type} (w : Wiring V E)
    (h : V → Slot) (n : E → ℕ) (a : V → Bool) (s : E → Bool) (z : Bool)
    (e : E) (b : Bool) (hn : n e = 0 ∨ n e = 2) :
    w.axisCount h n a s z (.inr (.inr (e, b))) = if n e = 2 then 1 else 0 := by
  rcases hn with hn | hn <;> simp [Wiring.axisCount, lightCount, hn]

private lemma squareCost_axisCount {V E : Type} (w : Wiring V E) (c : Label V E → ℝ)
    (h : V → Slot) (n : E → ℕ) (a : V → Bool) (s : E → Bool) (z : Bool)
    (e : E) (hn : n e = 0 ∨ n e = 2)
    (hp : ∀ b, (w.port (e, b)).2 = h (w.port (e, b)).1) :
    w.squareCost c (w.axisCount h n a s z) e =
      if n e = 2 then lightPrice c e else w.heavyPrice c e := by
  unfold Wiring.squareCost lightPrice Wiring.heavyPrice
  have h1 :
      (∑ b, (w.axisCount h n a s z (.inr (.inl (w.port (e, b)))) : ℝ) *
        c (.inr (.inl (w.port (e, b))))) =
      ∑ b, (((if n e = 2 then 0 else 1 : ℕ) : ℝ)) * c (.inr (.inl (w.port (e, b)))) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [heavy_slot_count w h n a s z e b (hp b)]
  have h2 :
      (∑ b, (w.axisCount h n a s z (.inr (.inr (e, b))) : ℝ) * c (.inr (.inr (e, b)))) =
      ∑ b, (((if n e = 2 then 1 else 0 : ℕ) : ℝ)) * c (.inr (.inr (e, b))) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [light_slot_count w h n a s z e b hn]
  rw [h1, h2]
  rcases hn with hn | hn <;> simp [hn]

private lemma extra_anchor_eq {V E : Type} (w : Wiring V E)
    (h : V → Slot) (A : V → Bool) (r : E → Bool) (B : E → Bool) (e : E)
    (hp : ∀ b, (w.port (e, b)).2 = h (w.port (e, b)).1)
    (hd : A (w.ends e).1 ≠ A (w.ends e).2) :
    ∃ x y : Bool, ∀ t z : Bool,
      w.extra (w.anchor h A (fun f => r f ^^ t) z B) e = (B e && choice (x ^^ t) (y ^^ t) z) := by
  have he0 : w.edge (w.ends e).1 (h (w.ends e).1) = e := by
    unfold Wiring.ends
    rw [← hp false, w.port_edge]
  have he1 : w.edge (w.ends e).2 (h (w.ends e).2) = e := by
    unfold Wiring.ends
    rw [← hp true, w.port_edge]
  cases hA0 : A (w.ends e).1 <;> cases hA1 : A (w.ends e).2
  · exact False.elim (hd (by rw [hA0, hA1]))
  · refine ⟨w.view (w.ends e).2 r (h (w.ends e).2 + 1),
      w.view (w.ends e).2 r (h (w.ends e).2 + 2), fun t z => ?_⟩
    simp [Wiring.extra, Wiring.anchor, hA0, hA1, he1, Wiring.view_xor]
  · refine ⟨w.view (w.ends e).1 r (h (w.ends e).1 + 1),
      w.view (w.ends e).1 r (h (w.ends e).1 + 2), fun t z => ?_⟩
    simp [Wiring.extra, Wiring.anchor, hA0, hA1, he0, Wiring.view_xor]
  · exact False.elim (hd (by rw [hA0, hA1]))

private lemma sum_ite_choice (H L : ℝ) (x y : Bool) :
    (∑ t : Bool, ∑ z : Bool, if choice (x ^^ t) (y ^^ t) z then L else H) = 2 * H + 2 * L := by
  cases x <;> cases y <;> simp [choice] <;> ring

/-- The mean cost in the four bit states equals the square price. -/
theorem Wiring.matched_cost {V E J : Type}
    (w : Wiring V E)
    (c : Label V E → ℝ)
    (h : V → Slot) (m : E → ℕ) (A : J → V → Bool) (r : J → E → Bool)
    (j : J) (e : E) (he : m e = 0 ∨ m e = 2)
    (hp : ∀ b, (w.port (e,b)).2 = h (w.port (e,b)).1)
    (hd : A j (w.ends e).1 ≠ A j (w.ends e).2) :
    (∑ t : Bool, ∑ z : Bool, w.squareCost c (w.sample h m (w.saving c) A r j t z) e) =
      4 * squarePrice (w.heavyPrice c e) (lightPrice c e) (m e) := by
  have hrow : ∀ t z : Bool,
      w.squareCost c (w.sample h m (w.saving c) A r j t z) e =
        if w.raised m (w.anchor h (A j) (fun f => r j f ^^ t) z (w.saving c)) e = 2
        then lightPrice c e else w.heavyPrice c e := by
    intro t z
    have hraised :
        w.raised m (w.anchor h (A j) (fun f => r j f ^^ t) z (w.saving c)) e = 0 ∨
        w.raised m (w.anchor h (A j) (fun f => r j f ^^ t) z (w.saving c)) e = 2 := by
      unfold Wiring.raised
      rcases he with hm | hm
      · by_cases hx : w.extra (w.anchor h (A j) (fun f => r j f ^^ t) z (w.saving c)) e = true
        · right; simp [hm, hx]
        · left; simp [hm, hx]
      · right; simp [hm]
    exact squareCost_axisCount w c h _ _ _ _ e hraised hp
  simp_rw [hrow]
  rcases he with hm | hm
  · rcases extra_anchor_eq w h (A j) (r j) (w.saving c) e hp hd with ⟨x, y, hxy⟩
    have hstep : ∀ t z : Bool,
        (if w.raised m (w.anchor h (A j) (fun f => r j f ^^ t) z (w.saving c)) e = 2
         then lightPrice c e else w.heavyPrice c e) =
        if w.saving c e && choice (x ^^ t) (y ^^ t) z
        then lightPrice c e else w.heavyPrice c e := by
      intro t z
      simp [Wiring.raised, hm, hxy t z]
    simp_rw [hstep]
    by_cases hlt : lightPrice c e < w.heavyPrice c e
    · have hsav : w.saving c e = true := by
        unfold Wiring.saving
        exact decide_eq_true hlt
      simp_rw [hsav, Bool.true_and]
      rw [sum_ite_choice (w.heavyPrice c e) (lightPrice c e) x y]
      unfold squarePrice
      rw [hm]
      have hmin : min (lightPrice c e - w.heavyPrice c e) 0 = lightPrice c e - w.heavyPrice c e :=
        min_eq_left (by linarith)
      simp [hmin]
      ring
    · have hsav : w.saving c e = false := by
        unfold Wiring.saving
        exact decide_eq_false hlt
      simp_rw [hsav, Bool.false_and]
      unfold squarePrice
      rw [hm]
      have hmin : min (lightPrice c e - w.heavyPrice c e) 0 = 0 :=
        min_eq_right (by linarith)
      simp [hmin]
      ring
  · have hstep : ∀ t z : Bool,
        (if w.raised m (w.anchor h (A j) (fun f => r j f ^^ t) z (w.saving c)) e = 2
         then lightPrice c e else w.heavyPrice c e) = lightPrice c e := by
      intro t z
      simp [Wiring.raised, hm]
    simp_rw [hstep]
    unfold squarePrice
    rw [hm]
    simp
    ring

#print axioms Wiring.matched_cost

end Hexagon
