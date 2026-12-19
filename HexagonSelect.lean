import HexagonEdges
import HexagonBits
import HexagonMeans

/-!
# Bit selection for one walk

Each vertex has two single edges in this walk.
The mean loads on the unit and heavy edges are at most 5/4 and 3/4.
Each light edge has half the mean load of its edge on the cubic graph.
-/

namespace Hexagon

open Finset
open scoped Classical

/-- Some choice of bits attains the cost bound. -/
theorem Walk.select {V E : Type} [Fintype V] [Fintype E] {w : Wiring V E} {m : E → ℕ}
    (hm : Walk w m) (hp : ∀ v, pair (m ∘ w.edge v) ≠ none)
    (c : Label V E → ℝ) (hc : ∀ a, 0 ≤ c a) :
    ∃ r : E → Bool, (∑ a, (w.count m (fun _ => none) r a : ℝ) * c a) ≤
      5/4 * (∑ t, c (.inl t)) + 3/4 * (∑ t, c (.inr (.inl t))) +
      1/2 * ∑ e, (m e : ℝ) * ∑ b, c (.inr (.inr (e,b))) := by
  let B : ℝ :=
    5/4 * (∑ t, c (.inl t)) + 3/4 * (∑ t, c (.inr (.inl t))) +
    1/2 * ∑ e, (m e : ℝ) * ∑ b, c (.inr (.inr (e,b)))
  let wt : Label V E → ℝ
    | .inl _ => 5/4
    | .inr (.inl _) => 3/4
    | .inr (.inr (e, _)) => 1/2 * (m e : ℝ)
  have hwt_sum : (∑ a : Label V E, wt a * c a) = B := by
    simp only [B, Fintype.sum_sum_type, Fintype.sum_prod_type, wt, mul_sum, mul_assoc, add_assoc]
  have hlabel : ∀ a : Label V E,
      (∑ r : E → Bool, (w.count m (fun _ => none) r a : ℝ)) ≤
        (Fintype.card (E → Bool) : ℝ) * wt a := by
    rintro (⟨v, i⟩ | ⟨v, i⟩ | ⟨e, b⟩)
    · have h8 : 8 * (∑ r : E → Bool, w.count m (fun _ => none) r (.inl (v, i))) =
          Fintype.card (E → Bool) * 10 := by
        calc
          8 * (∑ r : E → Bool, w.count m (fun _ => none) r (.inl (v, i)))
              = 8 * (∑ r : E → Bool,
                  unitCount (pair (m ∘ w.edge v)) none (w.view v r) i) := rfl
          _ = Fintype.card (E → Bool) *
                ∑ t : Slot → Bool, unitCount (pair (m ∘ w.edge v)) none t i :=
              w.view_sum v (fun t => unitCount (pair (m ∘ w.edge v)) none t i)
          _ = Fintype.card (E → Bool) * 10 := by
              rw [unit_sum, if_neg (hp v)]
      have h8r : (8 : ℝ) *
          (∑ r : E → Bool, (w.count m (fun _ => none) r (.inl (v, i)) : ℝ)) =
          (Fintype.card (E → Bool) : ℝ) * 10 := by
        exact_mod_cast h8
      dsimp only [wt]
      linarith
    · have h8 : 8 * (∑ r : E → Bool, w.count m (fun _ => none) r (.inr (.inl (v, i)))) ≤
          Fintype.card (E → Bool) * 6 := by
        calc
          8 * (∑ r : E → Bool, w.count m (fun _ => none) r (.inr (.inl (v, i))))
              = 8 * (∑ r : E → Bool,
                  heavyCount (m ∘ w.edge v) none (w.view v r) i) := rfl
          _ = Fintype.card (E → Bool) *
                ∑ t : Slot → Bool, heavyCount (m ∘ w.edge v) none t i :=
              w.view_sum v (fun t => heavyCount (m ∘ w.edge v) none t i)
          _ ≤ Fintype.card (E → Bool) * 6 := by
              refine Nat.mul_le_mul_left _ ?_
              have hleg : Legal (m ∘ w.edge v) none := fun _ hj => Option.noConfusion hj
              have hhs := heavy_sum (m ∘ w.edge v) none hleg i
              simpa [hp v] using hhs
      have h8r : (8 : ℝ) *
          (∑ r : E → Bool, (w.count m (fun _ => none) r (.inr (.inl (v, i))) : ℝ)) ≤
          (Fintype.card (E → Bool) : ℝ) * 6 := by
        exact_mod_cast h8
      dsimp only [wt]
      linarith
    · have h2 : 2 * (∑ r : E → Bool, w.count m (fun _ => none) r (.inr (.inr (e, b)))) =
          Fintype.card (E → Bool) * m e := by
        simpa [Wiring.count] using light_sum e (m e) (hm.bound e) b
      have h2r : (2 : ℝ) *
          (∑ r : E → Bool, (w.count m (fun _ => none) r (.inr (.inr (e, b))) : ℝ)) =
          (Fintype.card (E → Bool) : ℝ) * (m e : ℝ) := by
        exact_mod_cast h2
      dsimp only [wt]
      linarith
  have hsum :
      (∑ r : E → Bool, ∑ a, (w.count m (fun _ => none) r a : ℝ) * c a) ≤
        ∑ _r : E → Bool, B := by
    calc
      (∑ r : E → Bool, ∑ a, (w.count m (fun _ => none) r a : ℝ) * c a)
          = ∑ a, ∑ r : E → Bool, (w.count m (fun _ => none) r a : ℝ) * c a := sum_comm
      _ = ∑ a, (∑ r : E → Bool, (w.count m (fun _ => none) r a : ℝ)) * c a :=
            sum_congr rfl fun a _ => (sum_mul _ _ _).symm
      _ ≤ ∑ a, ((Fintype.card (E → Bool) : ℝ) * wt a) * c a :=
            sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hlabel a) (hc a)
      _ = (Fintype.card (E → Bool) : ℝ) * ∑ a, wt a * c a := by
            simp only [mul_sum, mul_assoc]
      _ = (Fintype.card (E → Bool) : ℝ) * B := by rw [hwt_sum]
      _ = ∑ _r : E → Bool, B := by rw [sum_const, card_univ, nsmul_eq_mul]
  exact Classical.byContradiction fun h => by
    have hlt' : ∀ r : E → Bool,
        B < ∑ a, (w.count m (fun _ => none) r a : ℝ) * c a := by
      intro r
      exact lt_of_not_ge fun hle => h ⟨r, hle⟩
    have hne : (univ : Finset (E → Bool)).Nonempty := ⟨fun _ => false, mem_univ _⟩
    have hlt : (∑ _r : E → Bool, B) <
        ∑ r : E → Bool, ∑ a, (w.count m (fun _ => none) r a : ℝ) * c a :=
      sum_lt_sum_of_nonempty hne fun r _ => hlt' r
    exact not_lt_of_ge hsum hlt

#print axioms Walk.select

end Hexagon
