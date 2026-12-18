import OrientHall
import DirectedWalk

/-!
# Tours from an even connected edge family

An even connected multigraph gives a metric tour at most as expensive as its edges.
-/

namespace RailBridge

open Finset TSPRealTours DirectedGap EvenComplements

noncomputable section

theorem parity_tour {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E]
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (ends : E → V × V)
    (heven : ∀ f : V → ZMod 2, (∑ e, (f (ends e).1 + f (ends e).2)) = 0)
    (hconn : ∀ f : V → Bool,
      (∀ e, f (ends e).1 = f (ends e).2) → ∀ i j, f i = f j) :
    ∃ r l, IsTour r l ∧ pathCost c r l r ≤ ∑ e, c (ends e).1 (ends e).2 := by
  classical
  let E' := {e : E // (ends e).1 ≠ (ends e).2}
  have hnonempty : Nonempty E' := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    by_contra hempty
    have hall (e : E) : (ends e).1 = (ends e).2 := by
      by_contra he
      exact hempty ⟨⟨e, he⟩⟩
    let f : V → Bool := fun x ↦ decide (x = u)
    have hf := hconn f (fun e ↦ by rw [hall e]) u v
    simp [f, huv] at hf
    exact huv hf.symm
  let ends' : E' → V × V := fun e ↦ ends e.1
  letI : Nonempty E' := hnonempty
  have heven' (v : V) :
      Even (univ.filter fun e : E' ↦ Incident ends' e v).card := by
    let f : V → ZMod 2 := fun x ↦ if x = v then 1 else 0
    have hz := heven f
    have hterm (e : E') :
        f (ends' e).1 + f (ends' e).2 =
          if Incident ends' e v then 1 else 0 := by
      have hne := e.2
      unfold f ends' Incident
      by_cases h₁ : (ends e.1).1 = v <;> by_cases h₂ : (ends e.1).2 = v <;>
        simp_all [eq_comm]
    have hloop (e : E) (he : (ends e).1 = (ends e).2) :
        f (ends e).1 + f (ends e).2 = 0 := by
      rw [he]
      calc
        f (ends e).2 + f (ends e).2 = 2 * f (ends e).2 := by ring
        _ = 0 := by
          have htwo : (2 : ZMod 2) = 0 := by decide
          rw [htwo, zero_mul]
    have hz' :
        (∑ e : E', (if Incident ends' e v then 1 else 0 : ZMod 2)) = 0 := by
      calc
        (∑ e : E', (if Incident ends' e v then 1 else 0 : ZMod 2)) =
            ∑ e : E', (f (ends' e).1 + f (ends' e).2) := by
              apply sum_congr rfl
              intro e _
              exact (hterm e).symm
        _ = ∑ e ∈ univ.filter (fun e : E ↦ (ends e).1 ≠ (ends e).2),
              (f (ends e).1 + f (ends e).2) := by
              symm
              exact Finset.sum_subtype _ (by simp [E']) _
        _ = ∑ e : E, (f (ends e).1 + f (ends e).2) := by
              rw [sum_filter]
              apply sum_congr rfl
              intro e _
              by_cases he : (ends e).1 ≠ (ends e).2
              · simp [he]
              · simp [he, hloop e (not_ne_iff.mp he)]
        _ = 0 := hz
    have hcast :
        ((univ.filter fun e : E' ↦ Incident ends' e v).card : ZMod 2) = 0 := by
      rw [card_filter]
      push_cast
      simpa using hz'
    exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hcast)
  have hconnected : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      ∃ e : E', f (ends' e).1 ≠ f (ends' e).2 := by
    intro f hf
    by_cases hcross : ∃ e : E', f (ends' e).1 ≠ f (ends' e).2
    · exact hcross
    have hnone : ∀ e : E', f (ends' e).1 = f (ends' e).2 := by
      intro e
      exact not_ne_iff.mp (fun he ↦ hcross ⟨e, he⟩)
    have hall (e : E) : f (ends e).1 = f (ends e).2 := by
      by_cases he : (ends e).1 = (ends e).2
      · rw [he]
      · exact hnone ⟨e, he⟩
    obtain ⟨u, v, huv⟩ := hf
    exact (huv (hconn f hall u v)).elim
  obtain ⟨orient, horient, hspan⟩ :=
    spanning_orientation_of_even_degrees ends' (fun e ↦ e.2) heven' hconnected
  obtain ⟨r, l, hl, hcost⟩ := spanning_tour c h0 hn ht orient hspan
  refine ⟨r, l, hl, hcost.trans_eq ?_⟩
  calc
    (∑ e : E', c (orient e).1 (orient e).2) =
        ∑ e : E', c (ends' e).1 (ends' e).2 := by
          apply sum_congr rfl
          intro e _
          rcases horient e with h | h
          · rw [h]
          · rw [h]
            exact hc _ _
    _ = ∑ e ∈ univ.filter (fun e : E ↦ (ends e).1 ≠ (ends e).2),
          c (ends e).1 (ends e).2 := by
          symm
          exact Finset.sum_subtype _ (by simp [E']) _
    _ = ∑ e : E, c (ends e).1 (ends e).2 := by
          rw [sum_filter]
          apply sum_congr rfl
          intro e _
          by_cases he : (ends e).1 ≠ (ends e).2
          · simp [he]
          · simp [he, h0, not_ne_iff.mp he]

#print axioms parity_tour

end
end RailBridge
