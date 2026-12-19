import HexagonAxisLocal
import HexagonTour

/-!
# Connectivity after the insertion of light edges

At one end of each new pair the positive ring edges connect all six cities.
Thus the two cities at the other end have the same color.
The color test can use the heavy edges again.
The other doubled edges are bridges.
-/

namespace Hexagon

open Finset TSPRealTours

variable {V E : Type} {w : Wiring V E} {m : E → ℕ} (h : V → Slot)
    (a : V → Bool) (r : E → Bool) (z : Bool)
    (ha : ∀ v, a v = true → choice (w.view v r (h v + 1)) (w.view v r (h v + 2)) z = true)

include ha

private theorem local_constant {n : E → ℕ} {g : City V → Bool}
    (hg : ∀ u, 0 < w.axisCount h n a r z u → g (w.link u).1 = g (w.link u).2)
    (v : V) (ht : a v = false → n (w.edge v (h v)) = 2 →
      g (v,h v,false) = g (v,h v,true)) :
    ∀ u t : Corner, g (v,u) = g (v,t) :=
  axis_connected (h v) _ _ z (a v) (decide (n (w.edge v (h v)) = 2))
    (ha v) (fun u => g (v,u)) (fun i => hg (.inl (v,i)))
    (fun i => hg (.inr (.inl (v,i)))) (fun hv hd => ht hv (of_decide_eq_true hd))

private theorem extra_tips {g : City V → Bool}
    (hg : ∀ u, 0 < w.axisCount h (w.raised m a) a r z u → g (w.link u).1 = g (w.link u).2)
    (e : E) (he : w.raised m a e ≠ m e) (s : Bool) :
    g (w.tip e s false) = g (w.tip e s true) := by
  have hn : w.raised m a e = 2 ∧ w.extra a e = true := by
    unfold Wiring.raised at *
    split_ifs at he ⊢ with hcond
    · exact ⟨rfl,(Bool.and_eq_true _ _).mp hcond |>.2⟩
    exact False.elim (he rfl)
  have hcross (b : Bool) : g (w.tip e false b) = g (w.tip e true b) :=
    hg (.inr (.inr (e,b))) (by simp [Wiring.axisCount,lightCount,hn.1])
  have hlocal (d : Bool) (hd : a (w.port (e,d)).1 = true) :
      g (w.tip e d false) = g (w.tip e d true) :=
    local_constant h a r z ha hg (w.port (e,d)).1 (by simp [hd]) _ _
  rcases Bool.or_eq_true _ _ |>.mp hn.2 with h₀ | h₁
  · cases s
    · exact hlocal false h₀
    rw [← hcross, ← hcross, hlocal false h₀]
  cases s
  · rw [hcross, hcross, hlocal true h₁]
  exact hlocal true h₁

private theorem restore_edges {g : City V → Bool}
    (hg : ∀ u, 0 < w.axisCount h (w.raised m a) a r z u → g (w.link u).1 = g (w.link u).2) :
    ∀ u, 0 < w.axisCount h m a r z u → g (w.link u).1 = g (w.link u).2 := by
  rintro (⟨v,i⟩ | ⟨v,i⟩ | ⟨e,b⟩) ht
  · exact hg (.inl (v,i)) ht
  · by_cases hd : w.raised m a (w.edge v (h v)) = m (w.edge v (h v))
    · apply hg (.inr (.inl (v,i)))
      simpa only [Wiring.axisCount,hd] using ht
    by_cases hi : i = h v
    · subst i
      change g (v,h v,false) = g (v,h v,true)
      apply Wiring.slot_of_tips
      rintro e s rfl
      exact extra_tips h a r z ha hg _ hd s
    apply hg (.inr (.inl (v,i)))
    simpa only [Wiring.axisCount,axisHeavy,hi,↓reduceIte] using ht
  apply hg (.inr (.inr (e,b)))
  have hn : m e ≠ 0 := by
    intro h0
    simp [Wiring.axisCount,lightCount,h0] at ht
  simpa only [Wiring.axisCount,Wiring.raised,hn,decide_false,Bool.false_and,↓reduceIte] using ht

variable [Fintype V] [Fintype E]
    (hm : Walk w m) (hs : ∀ v i, m (w.edge v i) = 1 ↔ i ≠ h v)

private theorem axis_parity {n : E → ℕ} (hn : ∀ e, n e ≤ 2)
    (hsn : ∀ v i, n (w.edge v i) = 1 ↔ i ≠ h v) (f : City V → ZMod 2) :
    ∑ u, (w.axisCount h n a r z u : ZMod 2) * (f (w.link u).1 + f (w.link u).2) = 0 := by
  apply w.count_parity _ n r (fun _ _ => rfl)
  intro v i b
  have hd : n (w.edge v (h v)) = 0 ∨ n (w.edge v (h v)) = 2 := by
    have hne := mt (hsn v (h v)).mp (not_not.mpr rfl)
    have := hn (w.edge v (h v))
    omega
  have he := axis_even (h v) (w.view v r) z (a v) (n ∘ w.edge v) hd
    (fun j => (hsn v j).mpr) (ha v) i b
  rw [← ZMod.eq_zero_iff_even, Nat.cast_add, Nat.cast_add] at he
  exact he

include hm hs in
theorem Walk.axis_tour [DecidableEq V] [Nonempty V] (u : City V) :
    ∃ l, IsTour u l ∧ ∀ c : City V → City V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c u l u ≤ ∑ t, (w.axisCount h (w.raised m a) a r z t : ℝ) *
        c (w.link t).1 (w.link t).2 := by
  refine w.tour_of_count _ (axis_parity h a r z ha ?_ ?_) ?_ u
  · intro e
    unfold Wiring.raised
    split
    · exact le_rfl
    exact hm.bound _
  · intro v i
    by_cases h0 : m (w.edge v i) = 0
    · have hi : i = h v := by
        by_contra hne
        have := (hs v i).mpr hne
        omega
      subst i
      simp [Wiring.raised,h0]
      split <;> decide
    simpa [Wiring.raised,h0] using hs v i
  intro g hg
  have ho := restore_edges h a r z ha hg
  have hp := axis_parity h a r z ha hm.bound hs
  refine hm.global_constant r (fun _ _ => rfl) ho fun v => ?_
  exact local_constant h a r z ha ho v fun _ hd =>
    hm.double_slot r hp (fun _ _ => rfl) ho v (h v) hd

#print axioms Walk.axis_tour

end Hexagon
