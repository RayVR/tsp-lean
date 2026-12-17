import VariableOrder

/-!
# Permitted tour steps on correct rows

Each node has one parity equation.
If an assignment gives the specified parity for that equation, the step from the node is an arc of the graph.
-/

namespace XorTour
open XorExpansion Node

/-- Each node has one parity equation. If an assignment gives the specified parity for that equation, the step is an arc. -/
theorem step_allowed {n : ℕ} [NeZero n] (P : Ports n) (b : Eqn n → Bool) (u : Node n) :
    ∃ i : Eqn n, ∀ x : Var n → Bool, parity P x i = b i → Arc P b u (step P b x u) := by
  cases u with
  | terminal v t =>
    refine ⟨(0, 0), fun x _ => ?_⟩
    simp only [step]
    split
    · exact following_adjacent v
    · rw [guard_in]
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, prev_zero, true_or]
      · simp only [↓reduceIte, post_last, or_true]
  | guardNode v k =>
    refine ⟨(0, 0), fun x _ => ?_⟩
    simp only [step]
    rw [guard_out]
    split <;> simp
  | left w =>
    by_cases h : ∃ q, Attach P b w q
    · obtain ⟨q, hq⟩ := h
      refine ⟨q.1, fun x he => ?_⟩
      simp only [step]
      cases hd : direction P x w.1
      · simp only [Bool.false_eq_true, ↓reduceIte, guard_in]
        exact .inr (by rw [post_cast, Prod.mk.eta])
      · have hp : place P b x q = w := (active_iff_place P b x hq he).mp hd
        simp only [↓reduceIte, via_eq P b x hp]
        exact hq
    · refine ⟨(0, 0), fun x _ => ?_⟩
      simp only [step]
      cases hd : direction P x w.1
      · simp only [Bool.false_eq_true, ↓reduceIte, guard_in]
        exact .inr (by rw [post_cast, Prod.mk.eta])
      · have hn : ¬∃ q, place P b x q = w := fun ⟨q, hp⟩ => h ⟨q, hp ▸ place_attach P b x q⟩
        simp only [↓reduceIte, via_none P b x hn]
        exact ⟨rfl, h⟩
  | right w =>
    by_cases h : ∃ q, Attach P b w q
    · obtain ⟨q, hq⟩ := h
      refine ⟨q.1, fun x he => ?_⟩
      simp only [step]
      cases hd : direction P x w.1
      · have hn : ¬∃ q', place P b x q' = w := by
          rintro ⟨q', hp⟩
          have hqq' : q = q' := unique_attach P b hq (hp ▸ place_attach P b x q')
          have htrue : direction P x w.1 = true :=
            (active_iff_place P b x hq he).mpr (hqq' ▸ hp)
          rw [hd] at htrue
          cases htrue
        simp only [Bool.false_eq_true, ↓reduceIte, via_none P b x hn]
        exact rfl
      · simp only [↓reduceIte, guard_in]
        exact .inl (by rw [prev_succ, Prod.mk.eta])
    · refine ⟨(0, 0), fun x _ => ?_⟩
      simp only [step]
      cases hd : direction P x w.1
      · have hn : ¬∃ q, place P b x q = w := fun ⟨q, hp⟩ => h ⟨q, hp ▸ place_attach P b x q⟩
        simp only [Bool.false_eq_true, ↓reduceIte, via_none P b x hn]
        exact rfl
      · simp only [↓reduceIte, guard_in]
        exact .inl (by rw [prev_succ, Prod.mk.eta])
  | clause q =>
    refine ⟨q.1, fun x he => ?_⟩
    simp only [step]
    have hq : Attach P b (place P b x q) q := place_attach P b x q
    have hd : direction P x (place P b x q).1 = true := (active_iff_place P b x hq he).mpr rfl
    simp only [hd, ↓reduceIte]
    exact hq

#print axioms step_allowed

end XorTour
