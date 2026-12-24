import BoundaryPrices.Repair

/-!
# Interior choices for each cut assignment
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V}
  {d : Row E} {R : Finset (Row E)}

omit [Fintype V] in
/-- Every color must have a cut edge after removal of the root. -/
theorem Valid.active_ports {r : Row E} (hv : Valid g u r)
    (hu : u ∉ S) (hn : S.Nonempty) (ho : ∃ v, v ∉ S ∧ v ≠ u) (b : Bool) :
    (active g u S (r.edges b)).Nonempty := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,hju⟩ := ho
  by_contra hempty
  let f := fun v => decide (v ∈ S)
  have hf : ∀ e ∈ r.edges b, (g e).1 ≠ u → (g e).2 ≠ u → f (g e).1 = f (g e).2 := by
    intro e he h1 h2
    by_contra hne
    have hb : e ∈ border g S := mem_border.mpr
      (fun h => hne (decide_eq_decide.mpr h))
    exact hempty ⟨e,mem_active.mpr ⟨⟨he,hb⟩,h1,h2⟩⟩
  exact hj ((decide_eq_decide.mp (hv.2 b f hf i j (fun h => hu (h ▸ hi)) hju)).mp hi)

/-- No crossing repair and no cut edge at the root. -/
def CleanSix (g : E → V × V) (u : V) (S : Finset V) (d : Row E) : Prop :=
  (border g S).card = 6 ∧ Disjoint d.H (border g S) ∧
    ∀ e ∈ border g S, (g e).1 ≠ u ∧ (g e).2 ≠ u

open scoped Classical in
/-- The bound counts interiors for one assignment of colors and repairs to the cut. -/
def limit (g : E → V × V) (u : V) (S : Finset V) (d : Row E) : ℕ :=
  if CleanSix g u S d then 3
  else if ∀ b, (active g u S (d.edges b)).Nonempty then
    2 ^ (width (active g u S (d.edges false)) (color d.x false ∩ border g S) +
      width (active g u S (d.edges true)) (color d.x true ∩ border g S))
  else 0

/-- A single rule covers arbitrary cut sizes and all repair patterns. -/
theorem local_table (hg : Quartic g) (hu : u ∉ S)
    (hn : S.Nonempty) (ho : ∃ v, v ∉ S ∧ v ≠ u)
    (hl : ∀ r ∈ R, Local g u S r ∧ Same g S r d)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (hc : ∀ v, StarPrice (star g v) (C v)) :
    ∃ K ⊆ R, K.card ≤ limit g u S d ∧ Represents g u S d w C R (fun _ => K) := by
  classical
  have no : (¬ ∃ s, Same g S s d ∧ Valid g u s) →
      Represents g u S d w C R (fun _ => ∅) := by
    intro hemp s hs r _ hv
    exact (hemp ⟨_,glue_same.trans hs,hv⟩).elim
  unfold limit
  split
  · rename_i hclean
    obtain ⟨h6,hh,hs⟩ := hclean
    by_cases h4 : ∃ b, (color d.x b ∩ border g S).card = 4
    · obtain ⟨b,hb⟩ := h4
      obtain ⟨K,_,L,hL,hsub,_,hsize,hr⟩ := six_representatives
        hg hu hs h6 hh b hb hl w C hc
      refine ⟨L,hL,hsize,?_⟩
      intro s hsd r hir hv
      obtain ⟨j,hj,hgood,hbill⟩ := hr s hsd r hir hv
      refine ⟨j,?_,hgood,hbill⟩
      dsimp only at hj
      split at hj
      · exact hj
      · exact hsub hj
    · refine ⟨∅,empty_subset _,by simp,no ?_⟩
      rintro ⟨s,hsd,hv⟩
      have hh' : Disjoint s.H (border g S) := disjoint_left.mpr fun e he h =>
        disjoint_left.mp hh ((hsd _ h).2.mp he) h
      obtain ⟨b,hb,_⟩ := six_counts hg hs h6 hh' hv
      exact h4 ⟨b,by rwa [← hsd.own b]⟩
  · split
    · rename_i hp
      exact repaired_representatives hu (fun _ => rfl) hp hl w C hc
    · rename_i hp
      refine ⟨∅,empty_subset _,by simp,no ?_⟩
      rintro ⟨s,hs,hv⟩
      exact hp fun b => by rw [← hs.active b]; exact hv.active_ports hu hn ho b

#print axioms local_table

end
end RailBridge.ShorePrice
