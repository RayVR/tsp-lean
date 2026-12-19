import DegreeObstruction

/-!
# Location of an obstruction

In a graph of minimum cut four, failure on a tight shore implies failure on one concrete quotient.
The quotient has no proper tight cut. Each child has a certificate in the given graph.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}
    {P : Finpartition S}

theorem first_failure (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hv : ∀ v, (rim g {v}).card = 4)
    (hc : ∀ T : Finset V, T ⊆ S → T.Nonempty → 4 ≤ (rim g T).card)
    (hs : (rim g S).card = 4) (hn : ¬ OrderedShore g S) :
    ∃ T ⊆ S, (rim g T).card = 4 ∧
      ∃ P : Finpartition T, TightParts g P ∧
        ∃ (r : Fin 4 ≃ ↥(rim g T)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)),
          (∀ i : P.parts, Shore (core g i) (near g i ∘ d i)) ∧
            Obstruction (parentEnd r d) (partLink d) := by
  classical
  let bad := S.powerset.filter (fun T => (rim g T).card = 4 ∧ ¬ OrderedShore g T)
  have hb : S ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs,hn⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image bad Finset.card ⟨S,hb⟩
  obtain ⟨ht,he,hf⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp ht
  refine ⟨T,hsub,he,obstruction_of_minimal hl hv
    (fun A ha => hc A (ha.trans hsub)) he hf ?_⟩
  intro A ha hx
  by_contra hn'
  have hb' : A ∈ bad := mem_filter.mpr
    ⟨mem_powerset.mpr (ha.subset.trans hsub),hx,hn'⟩
  exact (not_le_of_gt (card_lt_card ha)) (hmin A hb')

#print axioms first_failure

end
end CutParityLaw
