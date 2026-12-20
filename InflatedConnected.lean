import InflatedEdges

/-!
# Connected sets on doubled paths

A connected set on the path labels gives a connected set on the vertices.
Each path segment has one copy in the color or in the repair.
-/

namespace RailBridge

open Finset RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] {r : V} {L : I → List V}
  {R : Equiv.Perm (I × Bool)} {D : Finset I} {S H : Finset (I × Bool)}

/-- Each color with the repair connects all vertices if the port edges connect all paths. -/
theorem inflated_join (r : V) (hL : ∀ i, 2 ≤ (L i).length) (hc : ∀ v, ∃ i, v ∈ L i)
    (c : RailEdge L → Bool)
    (hA : Connected (fun p : I × Bool => (p.1, (R p).1)) (S ∪ H))
    (hB : Connected (fun p : I × Bool => (p.1, (R p).1)) (Sᶜ ∪ H)) :
    Connected (inflated r L R) (pathColor L D S ∪ pathRepair L D H c) ∧
    Connected (inflated r L R) ((pathColor L D S)ᶜ ∪ pathRepair L D H c) := by
  have join {P : Finset (I × Bool)} {X : Finset ((I × Bool) ⊕ (RailEdge L × Bool))}
      (hP : Connected (fun p : I × Bool => (p.1, (R p).1)) P)
      (hport : ∀ p ∈ P, Sum.inl p ∈ X)
      (hrail : ∀ e : RailEdge L, ∃ b : Bool, Sum.inr (e, b) ∈ X) :
      Connected (inflated r L R) X := by
    intro f hf u v
    have hhead : ∀ i w, w ∈ L i → f w = f ((L i).headD r) :=
      eq_head_of_eq_railEnds L f r fun e => by
        obtain ⟨b, hb⟩ := hrail e
        exact hf (.inr (e, b)) hb
    have hconst : ∀ i j, f ((L i).headD r) = f ((L j).headD r) := by
      apply hP (fun i => f ((L i).headD r))
      intro p hp
      have he := hf (.inl p) (hport p hp)
      exact (hhead p.1 _ (portCity_mem r L hL p)).symm.trans
        (he.trans (hhead (R p).1 _ (portCity_mem r L hL (R p))))
    obtain ⟨i, hi⟩ := hc u
    obtain ⟨j, hj⟩ := hc v
    exact (hhead i u hi).trans ((hconst i j).trans (hhead j v hj).symm)
  refine ⟨join hA ?_ ?_, join hB ?_ ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hpS | hpH
    · exact mem_union_left _ (by simp [pathColor, hpS])
    · exact mem_union_right _ (by simp [pathRepair, hpH])
  · intro e
    by_cases hD : e.1 ∈ D
    · exact ⟨c e, mem_union_right _ (by simp [pathRepair, hD])⟩
    · exact ⟨false, mem_union_left _ (by simp [pathColor, hD])⟩
  · intro p hp
    rcases mem_union.mp hp with hpS | hpH
    · exact mem_union_left _ (by simp [pathColor, mem_compl.mp hpS])
    · exact mem_union_right _ (by simp [pathRepair, hpH])
  · intro e
    exact ⟨true, mem_union_left _ (by simp [pathColor])⟩

#print axioms inflated_join

end
end RailBridge
