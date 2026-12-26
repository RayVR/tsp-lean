import BoundaryPrices.Internal
import FirstTour

/-!
# Two triples of ports on a quartic atom
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S X Y : Finset V} {T U : Finset E}
    [Fintype V] {u : V}

omit [Fintype V] in
private theorem single (hg : Quartic g) (hp : Set.InjOn (port g S) (border g S))
    (hx : X ⊆ S) (h1 : X.card = 1) : 3 ≤ (across g S X).card := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp h1
  have hcard : (border g S ∩ border g {v}).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he d hd
    obtain ⟨he,hv⟩ := mem_inter.mp he
    obtain ⟨hd,hv'⟩ := mem_inter.mp hd
    exact hp he hd ((mem_singleton.mp ((port_side he hx).mpr hv)).trans
      (mem_singleton.mp ((port_side hd hx).mpr hv')).symm)
  have hs : border g {v} = star g v := by ext; simp [Paired.star,ne_eq]
  have h := hg.degree v
  rw [← hs,border_decomp hx] at h
  omega

/-- In a quartic atom, six distinct port vertices give the required internal cut bound. -/
theorem atom_inside (hg : Quartic g) (hc : SixCuts g)
    (h6 : (border g S).card = 6) (hp : Set.InjOn (port g S) (border g S))
    (hu : u ∉ S) : ThreeInside g S := by
  intro A ha hn hb
  have hnot : ∀ X ⊆ S, (S \ X).Nonempty → 2 ≤ Xᶜ.card := by
    intro X hx h
    obtain ⟨v,hv⟩ := h
    have hv' := mem_sdiff.mp hv
    have hne : v ≠ u := fun e => hu (e ▸ hv'.1)
    have hsub : ({v,u} : Finset V) ⊆ Xᶜ :=
      insert_subset (mem_compl.mpr hv'.2)
        (singleton_subset_iff.mpr (mem_compl.mpr fun h => hu (hx h)))
    exact (card_pair hne).symm.le.trans (card_le_card hsub)
  have hpos := card_pos.mpr hn
  have hpos' := card_pos.mpr hb
  by_cases h1 : A.card = 1
  · exact single hg hp ha h1
  by_cases h2 : (S \ A).card = 1
  · simpa only [across_flip] using single hg hp sdiff_subset h2
  have hlarge (X : Finset V) (hx : X ⊆ S) (hc' : 2 ≤ X.card) (h : (S \ X).Nonempty) :
      6 ≤ (border g X).card := by
    rw [card_border_eq_boundary]
    exact hc X hc' (hnot X hx h)
  have h := hlarge A ha (by omega) hb
  have h' := hlarge (S \ A) sdiff_subset (by omega)
    (hn.mono fun i h => mem_sdiff.mpr ⟨ha h,fun t => (mem_sdiff.mp t).2 h⟩)
  rw [border_decomp ha] at h
  rw [border_decomp (sdiff_subset : S \ A ⊆ S),across_flip,ports_compl ha] at h'
  have hle : (border g S ∩ border g A).card ≤ 6 := (card_le_card inter_subset_left).trans h6.le
  omega

/-- The two triples depend only on the graph and the shore. -/
theorem atom_triples (hg : Quartic g) (hc : SixCuts g)
    (h6 : (border g S).card = 6) (hp : Set.InjOn (port g S) (border g S))
    (hu : u ∉ S) : ∃ T U, Triples g S T U := by
  have hz : Parity g (fun _ => false) := by intro v; simp
  have he : EvenState g univ := by simpa [color] using even_color hz hg false
  exact (atom_inside hg hc h6 hp hu).triples he h6

#print axioms atom_inside
#print axioms atom_triples

end
end RailBridge.ShorePrice
