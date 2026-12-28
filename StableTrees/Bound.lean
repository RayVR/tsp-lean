import StableTrees.Conflicts
import RepairLaw

/-!
# A conflict-free connection

A pair of neighbors lies in the union of their two open neighborhoods.
Thus the sum of their degrees bounds the loss at the pivot.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

variable {E V : Type} [Fintype E] [DecidableEq E] {T U : Finset E}
    {R : E → E → Prop} {a b : E} {k : ℕ} {g : E → V × V} {A : Finset E}

def neighbors (R : E → E → Prop) (T : Finset E) (a : E) := by
  classical
  exact T.filter (R a)

omit [Fintype E] [DecidableEq E] in
@[simp] theorem mem_neighbors : b ∈ neighbors R T a ↔ b ∈ T ∧ R a b := by
  classical
  exact mem_filter

omit [Fintype E] in
theorem removal (h : Symmetric R) (hab : R a b) (T : Finset E) :
    T.card ≤ (away R (away R T a) b).card + (neighbors R T a).card + (neighbors R T b).card := by
  have hsub : T ⊆ away R (away R T a) b ∪ neighbors R T a ∪ neighbors R T b := by
    intro x hx
    by_cases ha : R a x
    · exact mem_union_left _ (mem_union_right _ (mem_neighbors.mpr ⟨hx,ha⟩))
    by_cases hb : R b x
    · exact mem_union_right _ (mem_neighbors.mpr ⟨hx,hb⟩)
    exact mem_union_left _ (mem_union_left _ (mem_away.mpr
      ⟨mem_away.mpr ⟨hx,by rintro rfl; exact hb (h hab),ha⟩,by rintro rfl; exact ha hab,hb⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- Every subset has a pivot with a bounded sum of degrees at each incident edge. -/
theorem enough (h : Symmetric R) (h0 : ∀ x, ¬R x x) (hk : 0 < k)
    (hp : ∀ T : Finset E, T.Nonempty → ∃ a ∈ T, ∀ b ∈ T, R a b →
      (neighbors R T a).card + (neighbors R T b).card ≤ k) (T : Finset E) :
    Depth (Stable R) T ((T.card + (k-1)) / k) := by
  apply depth h h0 (fun U => (U.card + (k-1)) / k)
  · exact fun _ _ hu => Nat.div_le_div_right (Nat.add_le_add_right (card_le_card hu) _)
  · exact Nat.div_eq_of_lt (by simp; omega)
  intro U hu
  obtain ⟨a,ha,hp⟩ := hp U hu
  refine ⟨a,ha,fun b hb hab => ?_⟩
  rw [← Nat.add_div_right _ hk]
  have := hp b hb hab
  have := removal h hab U
  exact Nat.div_le_div_right (by omega)

/-- A partition deficit can use the ceiling of the number of available edges divided by the degree sum. -/
theorem connection (hall : Connected g univ)
    (h : Symmetric R) (h0 : ∀ x, ¬R x x) (hk : 0 < k)
    (hp : ∀ T : Finset E, T.Nonempty → ∃ a ∈ T, ∀ b ∈ T, R a b →
      (neighbors R T a).card + (neighbors R T b).card ≤ k)
    (hc : ∀ T, repairRank g A T * k ≤ T.card + (k-1)) :
    ∃ S : Finset E, Stable R S ∧ Connected g (A ∪ S) := by
  have hz : repairRank g A ∅ = 0 :=
    (repairRank_eq_zero_iff hall _ _).mpr (connected_mono hall (by simp))
  obtain ⟨S,hs,hS⟩ := meet (r := repairRank g A) (P := Stable R)
    (fun _ _ ht => repairRank_mono hall A ht) (repairRank_supermodular hall A)
    hz (by simp [Stable]) (fun T => Fills.mono (enough h h0 hk hp T)
      ((Nat.le_div_iff_mul_le hk).mpr (hc T)))
  exact ⟨S,hs,by simpa using (repairRank_eq_zero_iff hall _ _).mp hS⟩

#print axioms connection


end
end RailBridge.StableTrees
