import FourComplements
import RootCutLevels

/-!
# Even correction in a free edge set

The edge sets `R` and `T` are disjoint.
Each cut with no edge in `T` has an even number of edges in `R`.
Then there is an even edge set `Y` with `R ⊆ Y` and `Y ⊆ R ∪ T`.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma free_correction_zmod (T R : Finset E) (hd : Disjoint R T)
    (h : ∀ f : V → ZMod 2, (∀ e ∈ T, f (g e).1 = f (g e).2) →
      (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0) :
    ∃ Y : Finset E, R ⊆ Y ∧ Y ⊆ R ∪ T ∧ EvenState g Y := by
  induction T using Finset.induction_on generalizing R with
  | empty =>
    exact ⟨R, Subset.rfl, subset_union_left, fun f => h f (by simp)⟩
  | @insert a T' ha ih =>
    have haR : a ∉ R := disjoint_right.mp hd (mem_insert_self a T')
    have hd' : Disjoint R T' := hd.mono_right (subset_insert a T')
    by_cases h' : ∀ f : V → ZMod 2, (∀ e ∈ T', f (g e).1 = f (g e).2) →
        (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0
    · obtain ⟨Y, hRY, hYT', hYe⟩ := ih R hd' h'
      exact ⟨Y, hRY, hYT'.trans (union_subset_union_right (subset_insert a T')), hYe⟩
    · push_neg at h'
      obtain ⟨f₀, hf₀, hsum₀⟩ := h'
      have hne_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      have hsum_eq : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
      have hne_add : ∀ x y : ZMod 2, x ≠ y → x + y = 1 := by decide
      have hsum₀1 : (∑ e ∈ R, (f₀ (g e).1 + f₀ (g e).2)) = 1 := hne_one _ hsum₀
      have hfa₀ : f₀ (g a).1 ≠ f₀ (g a).2 := fun heq =>
        hsum₀ (h f₀ fun e he => by
          rcases mem_insert.mp he with rfl | he'
          · exact heq
          · exact hf₀ e he')
      have hd_ins : Disjoint (insert a R) T' := disjoint_insert_left.mpr ⟨ha, hd'⟩
      have h_ins : ∀ f : V → ZMod 2, (∀ e ∈ T', f (g e).1 = f (g e).2) →
          (∑ e ∈ insert a R, (f (g e).1 + f (g e).2)) = 0 := by
        intro f hf
        rw [sum_insert haR]
        by_cases hfa : f (g a).1 = f (g a).2
        · have hR0 : (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0 :=
            h f fun e he => by
              rcases mem_insert.mp he with rfl | he'
              · exact hfa
              · exact hf e he'
          rw [hR0, add_zero, (hsum_eq _ _).mpr hfa]
        · have hff₀ : ∀ e ∈ insert a T', (f + f₀) (g e).1 = (f + f₀) (g e).2 := by
            intro e he
            rcases mem_insert.mp he with rfl | he'
            · apply (hsum_eq _ _).mp
              have h1 : f (g e).1 + f (g e).2 = 1 := hne_add _ _ hfa
              have h2 : f₀ (g e).1 + f₀ (g e).2 = 1 := hne_add _ _ hfa₀
              calc
                (f + f₀) (g e).1 + (f + f₀) (g e).2
                    = (f (g e).1 + f (g e).2) + (f₀ (g e).1 + f₀ (g e).2) := by
                        simp only [Pi.add_apply]; ring
                _ = 1 + 1 := by rw [h1, h2]
                _ = 0 := by decide
            · simp only [Pi.add_apply, hf e he', hf₀ e he']
          have hadd := h (f + f₀) hff₀
          have hsplit :
              (∑ e ∈ R, ((f + f₀) (g e).1 + (f + f₀) (g e).2)) =
                (∑ e ∈ R, (f (g e).1 + f (g e).2)) + (∑ e ∈ R, (f₀ (g e).1 + f₀ (g e).2)) := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun e _ => by simp only [Pi.add_apply]; ring
          rw [hsplit, hsum₀1] at hadd
          have hR1 : (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 1 := (hsum_eq _ _).mp hadd
          rw [hne_add _ _ hfa, hR1]
          decide
      obtain ⟨Y, hRY, hYT', hYe⟩ := ih (insert a R) hd_ins h_ins
      refine ⟨Y, (subset_insert a R).trans hRY, ?_, hYe⟩
      rwa [insert_union, ← union_insert] at hYT'

/-- Add edges from `T` to `R` to make an even edge set.
Each cut with no edge in `T` must have an even number of edges in `R`. -/
theorem free_correction (R T : Finset E) (hd : Disjoint R T)
    (h : ∀ U : Finset V, T ∩ border g U = ∅ → Even (R ∩ border g U).card) :
    ∃ Y : Finset E, R ⊆ Y ∧ Y ⊆ R ∪ T ∧ EvenState g Y := by
  refine free_correction_zmod T R hd fun f hf => ?_
  let U : Finset V := univ.filter fun v => f v = 1
  have hTU : T ∩ border g U = ∅ := by
    ext e
    simp only [mem_inter, mem_border, not_mem_empty, iff_false, not_and, not_not]
    intro heT
    simp [U, hf e heT]
  have hcard0 : ((R ∩ border g U).card : ZMod 2) = 0 :=
    (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (even_iff_two_dvd.mp (h U hTU))
  have hfilt : R ∩ border g U = R.filter fun e => ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) := by
    ext e
    simp [mem_border]
  rw [hfilt, ← sum_boole] at hcard0
  rw [← hcard0]
  refine sum_congr rfl fun e _ => ?_
  have hbit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hbit (f (g e).1) with h1 | h1 <;> rcases hbit (f (g e).2) with h2 | h2 <;>
    simp [U, h1, h2]
  decide

#print axioms free_correction

end RailBridge.Uniform

/-!
## Even cuts from connected odd vertices

The edge set `T` connects all vertices of odd degree in `R`.
If a cut has no edge in `T`, one side of that cut contains no odd vertex of `R`.
The sum of the single-vertex cuts on that side gives an even cut in `R`.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private lemma card_inter_border_zmod (R : Finset E) (S : Finset V) :
    ((R ∩ border g S).card : ZMod 2) =
      ∑ e ∈ R, ((if (g e).1 ∈ S then (1 : ZMod 2) else 0) +
        (if (g e).2 ∈ S then (1 : ZMod 2) else 0)) := by
  have hfilt : R ∩ border g S = R.filter fun e => ¬ ((g e).1 ∈ S ↔ (g e).2 ∈ S) := by
    ext e
    simp [mem_border]
  rw [hfilt, ← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : (g e).1 ∈ S <;> by_cases h2 : (g e).2 ∈ S <;> simp [h1, h2]
  decide

omit [Fintype V] in
private lemma card_inter_border_sum_zmod (R : Finset E) (S : Finset V) :
    ((R ∩ border g S).card : ZMod 2) =
      ∑ v ∈ S, ((R ∩ border g {v}).card : ZMod 2) := by
  rw [card_inter_border_zmod (g := g) R S]
  simp_rw [card_inter_border_zmod (g := g) R ({_} : Finset V)]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mem_singleton, sum_add_distrib, sum_ite_eq]

/-- Show that a cut with no edge in `T` has an even number of edges in `R`.
All vertices of odd degree in `R` stay in one component of `T`. -/
theorem odd_connection (R T : Finset E)
    (hc : ∀ f : V → Bool, (∀ e ∈ T, f (g e).1 = f (g e).2) →
      ∀ u v, Odd (R ∩ border g {u}).card → Odd (R ∩ border g {v}).card → f u = f v)
    (U : Finset V) (hu : T ∩ border g U = ∅) :
    Even (R ∩ border g U).card := by
  have hside : ∀ S : Finset V, (∀ v ∈ S, Even (R ∩ border g {v}).card) →
      Even (R ∩ border g S).card := by
    intro S hS
    have h0 : ((R ∩ border g S).card : ZMod 2) = 0 := by
      rw [card_inter_border_sum_zmod]
      exact sum_eq_zero fun v hv =>
        (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (even_iff_two_dvd.mp (hS v hv))
    exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  by_cases hU : ∀ v ∈ U, Even (R ∩ border g {v}).card
  · exact hside U hU
  · push_neg at hU
    obtain ⟨u, huU, huOdd⟩ := hU
    rw [Nat.not_even_iff_odd] at huOdd
    have hf : ∀ e ∈ T, decide ((g e).1 ∈ U) = decide ((g e).2 ∈ U) := by
      intro e he
      have hb : e ∉ border g U := fun hb => by
        have : e ∈ T ∩ border g U := mem_inter.mpr ⟨he, hb⟩
        simp [hu] at this
      simpa [mem_border] using hb
    rw [← border_compl g U]
    refine hside Uᶜ fun v hv => ?_
    rw [← Nat.not_odd_iff_even]
    intro hvOdd
    have heq := hc (fun w => decide (w ∈ U)) hf u v huOdd hvOdd
    simp [huU, mem_compl.mp hv] at heq

#print axioms odd_connection

end RailBridge.Uniform
