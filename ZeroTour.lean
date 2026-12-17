import OrderedTour
import ParityTours

/-!
The all-false order gives a tour with one shortcut for each nonzero sign.
-/

namespace XorTour

open XorExpansion TripleMetric
open Node

noncomputable section

variable {n : ℕ}

/-- The selector edge for a nonzero sign at equation `i`. -/
def bypass (i : Eqn n) : City (Node n) × City (Node n) :=
  ((left (.inr (i, (false, false)), label (some 2)), 2),
    (right (.inr (i, (false, false)), label (some 2)), 0))

private theorem left_right_support (P : Ports n) (b : Eqn n → Bool)
    (w u : Cell n)
    (hz : step P (fun _ => false) (fun _ => false) (left w) = right u)
    (hfalse : w = u ∧ ¬∃ q, Attach P (fun _ => false) w q) :
    (w = u ∧ ¬∃ q, Attach P b w q) ∨
      ∃ i, b i = true ∧
        (left w, right u) =
          (left (.inr (i, (false, false)), label (some 2)),
            right (.inr (i, (false, false)), label (some 2))) := by
  rcases hfalse with ⟨rfl, hfalse⟩
  rcases w with ⟨v | ⟨i, p⟩, j⟩
  · left
    refine ⟨rfl, ?_⟩
    rintro ⟨q, hq⟩
    exact hfalse ⟨q, by simpa [Attach] using hq⟩
  · have hp : p = (false, false) := by
      by_contra hp
      simp [step, direction, chosen, hp] at hz
    subst p
    cases hbi : b i
    · left
      refine ⟨rfl, ?_⟩
      rintro ⟨q, hq⟩
      apply hfalse
      exact ⟨q, by
        rcases q with ⟨q, t⟩
        simpa [Attach, hbi] using hq⟩
    · by_cases hj : j = label (some 2)
      · right
        exact ⟨i, hbi, by rw [hj]⟩
      · left
        refine ⟨rfl, ?_⟩
        rintro ⟨⟨q, t⟩, hq⟩
        simp only [Attach] at hq
        obtain ⟨hqi, hjt, hcompat⟩ := hq
        subst q
        fin_cases t
        · apply hfalse
          exact ⟨(i, none), by simp only [Attach]; exact ⟨trivial, hjt, trivial⟩⟩
        · simp [compatible, bit] at hcompat
        · simp [compatible, bit] at hcompat
        · exact hj (hjt.trans (by rfl))

private theorem left_clause_support (P : Ports n) (b : Eqn n → Bool)
    (w : Cell n) (q : Clause n)
    (hz : step P (fun _ => false) (fun _ => false) (left w) = clause q)
    (hfalse : Attach P (fun _ => false) w q) : Attach P b w q := by
  rcases w with ⟨v | ⟨i, p⟩, j⟩
  · simpa [Attach] using hfalse
  · have hp : p = (false, false) := by
      by_contra hp
      simp [step, direction, chosen, hp] at hz
    subst p
    rcases q with ⟨q, t⟩
    fin_cases t <;> simp [Attach, compatible, bit] at hfalse ⊢
    all_goals assumption

private theorem clause_right_support (P : Ports n) (b : Eqn n → Bool)
    (q : Clause n) (w : Cell n)
    (hz : step P (fun _ => false) (fun _ => false) (clause q) = right w)
    (_hfalse : Attach P (fun _ => false) w q) : Attach P b w q := by
  rcases q with ⟨i, t⟩
  fin_cases t <;>
    simp [step, place, chosen, direction, bit] at hz <;>
    subst w <;> simp [Attach, compatible, bit]

theorem zero_step_support [NeZero n]
    (P : Ports n) (b : Eqn n → Bool) (u : Node n) :
    Arc P b u (step P (fun _ => false) (fun _ => false) u) ∨
      ∃ i, b i = true ∧
        (u, step P (fun _ => false) (fun _ => false) u) =
          (left (.inr (i, (false, false)), label (some 2)),
            right (.inr (i, (false, false)), label (some 2))) := by
  obtain ⟨i, hi⟩ := step_allowed P (fun _ => false) u
  have hparity : parity P (fun _ => false) i = false := by simp [parity]
  have hfalse := hi (fun _ => false) hparity
  generalize hz : step P (fun _ => false) (fun _ => false) u = z at hfalse ⊢
  cases u <;> cases z <;> simp only [Arc] at hfalse ⊢
  all_goals try { exact Or.inl hfalse }
  · exact left_right_support P b _ _ hz hfalse
  · exact Or.inl (left_clause_support P b _ _ hz hfalse)
  · exact Or.inl (clause_right_support P b _ _ hz hfalse)

/-- The all-false order gives a tour supported by unit edges and the stated bypasses. -/
theorem exists_zero_tour [NeZero n] (P : Ports n) (b : Eqn n → Bool)
    (a : City (Node n)) :
    ∃ l : List (City (Node n)), TSPRealTours.IsTour a l ∧
      (∀ u v, (u, v) ∈ SelectedCutTours.arcs a l a ↔
        OrderedCycle.next (OrderedCycle.tripleKey (key P (fun _ => false) (fun _ => false))) u v) ∧
      ∀ u v, (u, v) ∈ SelectedCutTours.arcs a l a →
        unit (Arc P b) u v ∨ ∃ i, b i = true ∧ (u, v) = bypass i := by
  letI : LinearOrder (City (Node n)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let f : Unit → City (Node n) → ℕ := fun _ =>
    OrderedCycle.tripleKey (key P (fun _ => false) (fun _ => false))
  have hf : Function.Injective (f ()) :=
    OrderedCycle.tripleKey_injective (key_inj P (fun _ => false) (fun _ => false))
  obtain ⟨l, htour, harcs⟩ := OrderedCycle.exists_tour (ω := ())
    (city_size.trans' (by decide)) f hf a
  refine ⟨l, htour, harcs, ?_⟩
  intro u v huv
  have hn : OrderedCycle.next (f ()) u v := (harcs u v).mp huv
  rcases (OrderedCycle.triple_next_iff (show 2 ≤ Fintype.card (Node n) by
      exact node_size.trans' (by decide))
      (key P (fun _ => false) (fun _ => false))
      (key_inj P (fun _ => false) (fun _ => false)) u v).mp hn with hinternal | hbase
  · left
    exact .inl ⟨hinternal.1, by
      have hu := u.2.isLt
      have hv := v.2.isLt
      omega⟩
  · obtain ⟨hu, hv, hnext⟩ := hbase
    have hstep : v.1 = step P (fun _ => false) (fun _ => false) u.1 :=
      (next_iff P (fun _ => false) (fun _ => false) u.1 v.1).mp hnext
    rcases zero_step_support P b u.1 with harc | ⟨i, hbi, hbypass⟩
    · left
      exact .inr (.inl ⟨hu, hv, hstep ▸ harc⟩)
    · right
      refine ⟨i, hbi, ?_⟩
      apply @Prod.ext (City (Node n)) (City (Node n)) (u, v) (bypass i)
      · change u = (left (.inr (i, (false, false)), label (some 2)), 2)
        exact @Prod.ext (Node n) (Fin 3) u
          (left (.inr (i, (false, false)), label (some 2)), 2)
          (congrArg (fun z : Node n × Node n => z.1) hbypass) hu
      · change v = (right (.inr (i, (false, false)), label (some 2)), 0)
        exact @Prod.ext (Node n) (Fin 3) v
          (right (.inr (i, (false, false)), label (some 2)), 0)
          (hstep.trans (congrArg (fun z : Node n × Node n => z.2) hbypass)) hv

#print axioms exists_zero_tour

end

end XorTour
