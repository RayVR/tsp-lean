import JointRankLaw
import ParityTour

/-!
# Joint edge budgets for even subgraphs

A state pays for one copy of each edge in the state.
It pays for two copies of each edge in a completion.
-/

namespace RailBridge

open Finset TSPRealTours

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {b : E → ℝ}

/-- A parity state may have any number of components. -/
def EvenState (g : E → V × V) (s : Finset E) : Prop :=
  ∀ f : V → ZMod 2, (∑ e ∈ s, (f (g e).1 + f (g e).2)) = 0

/-- The label map can be different in each state. The edge set `P` is common. -/
def ParityBounds (g : E → V × V) (S : I → Finset E) (p : I → ℝ) (b : E → ℝ) : Prop :=
  ∀ (P : Finset E) (h : I → V → V),
    (∀ i e, e ∈ S i ∨ e ∉ P → h i (g e).1 = h i (g e).2) →
    (∑ i, p i * (((S i ∩ P).card : ℝ) +
      2 * (((univ.image (h i)).card - 1 : ℕ) : ℝ))) ≤ ∑ e ∈ P, b e

omit [Fintype E] in
theorem parity_bounds_iff : ParityBounds g S p b ↔
    PartitionBounds (fun _ => g) S p (fun e => (b e - Use p S e) / 2) := by
  have hsum (P : Finset E) (h : I → V → V) :
      (∑ i, p i * (((S i ∩ P).card : ℝ) +
        2 * (((univ.image (h i)).card - 1 : ℕ) : ℝ))) =
      (∑ e ∈ P, Use p S e) + 2 * ∑ i, p i * (((univ.image (h i)).card - 1 : ℕ) : ℝ) := by
    rw [use_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  constructor
  · intro hb P h hh
    have hr := hb P h hh
    rw [hsum] at hr
    rw [← sum_div, sum_sub_distrib]
    linarith
  · intro hb P h hh
    have hr := hb P h hh
    rw [← sum_div, sum_sub_distrib] at hr
    rw [hsum]
    linarith

theorem parity_bounds_completion [Nonempty V] (hall : Connected g univ)
    (hp : ∀ i, 0 ≤ p i) : ParityBounds g S p b ↔
    ∃ (J : Type) (_ : Fintype J) (z : J → ℝ) (F : J → I → Finset E),
      (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      (∀ j i, Connected g (S i ∪ F j i)) ∧
      ∀ e, Use p S e + 2 * (∑ j, z j * Use p (F j) e) ≤ b e := by
  rw [parity_bounds_iff, joint_rank_iff (fun _ => hall) hp]
  constructor <;> rintro ⟨J, hJ, z, F, hz, hz1, hc, hb⟩ <;>
    refine ⟨J, hJ, z, F, hz, hz1, hc, fun e => ?_⟩ <;> linarith [hb e]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Keep the edge identity when a repair requires two copies. -/
theorem parity_walk {s F : Finset E} (he : EvenState g s) (hc : Connected g (s ∪ F)) :
    ∃ (D : Type) (_ : Fintype D) (p : D → E), Connected (g ∘ p) univ ∧
      (∀ f : V → ZMod 2, (∑ i, (f (g (p i)).1 + f (g (p i)).2)) = 0) ∧
      ∀ w : E → ℝ, (∑ i, w (p i)) = (∑ e ∈ s, w e) + 2 * ∑ e ∈ F, w e := by
  let D := ↥s ⊕ (Bool × ↥F)
  let p : D → E := Sum.elim (fun e : ↥s => e.val) (fun a : Bool × ↥F => a.2.val)
  have total {W : Type} [AddCommMonoid W] (w : E → W) :
      (∑ i, w (p i)) = (∑ e ∈ s, w e) + ((∑ e ∈ F, w e) + ∑ e ∈ F, w e) := by
    simp only [D, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rw [sum_coe_sort s w, sum_coe_sort F w]
  refine ⟨D, inferInstance, p, ?_, ?_, fun w => by rw [total w, two_mul]⟩
  · intro f hf
    apply hc f
    intro e he
    rcases mem_union.mp he with he|he
    · exact hf (.inl ⟨e, he⟩) (mem_univ _)
    · exact hf (.inr (false, ⟨e, he⟩)) (mem_univ _)
  · intro f
    have two : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [total (fun e => f (g e).1 + f (g e).2), he f, two, add_zero]

variable [Nontrivial V]

omit [Fintype E] in
theorem parity_completion_tour (r : V) {s F : Finset E}
    (he : EvenState g s) (hc : Connected g (s ∪ F)) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c r l r ≤ (∑ e ∈ s, c (g e).1 (g e).2) +
        2 * ∑ e ∈ F, c (g e).1 (g e).2 := by
  classical
  obtain ⟨D, hD, p, hconn, hpar, hw⟩ := parity_walk he hc
  obtain ⟨l, hl, ht⟩ := parity_tour r (g ∘ p) hpar (fun f hf => hconn f (fun i _ => hf i))
  refine ⟨l, hl, fun c hs hd htri => ?_⟩
  exact (ht c hs hd htri).trans_eq (hw fun e => c (g e).1 (g e).2)

#print axioms parity_bounds_completion
#print axioms parity_completion_tour

end
end RailBridge
