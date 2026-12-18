import SwitchBound

/-!
# A permutation and one color of a second permutation

Assign one color to each cycle of the second permutation.
For a specified color, use one copy of each rail and each edge of the first permutation.
Add one copy of each rail and each edge of the specified color.
All degrees are even. Connectivity suffices for a tour.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : I → List X) (hcover : ∀ x, ∃ i, x ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)

private theorem color_fits (m a : Equiv.Perm I) (g : I → Fin 3)
    (hg : ∀ i, g (a i) = g i) (t : Fin 3) :
    let G := univ.filter fun i => g i = t
    Fits m a (fun _ => false) (fun _ => true) (fun _ => false) (fun _ => true)
      Gᶜ univ G := by
  intro G f h
  have ha : (∑ i ∈ G, h (a i)) = ∑ i ∈ G, h i := by
    simp only [G, sum_filter]
    simpa only [hg] using Equiv.sum_comp a (fun i => if g i = t then h i else 0)
  simp only [sideSum, terminal, Bool.false_eq_true, if_false, if_true,
    sum_add_distrib, Equiv.sum_comp m h, ha]
  rw [← sum_add_sum_compl G f, ← sum_add_sum_compl G h]
  have hzero : ∀ z : ZMod 2, z + z = 0 := by decide
  calc
    _ = ((∑ i ∈ Gᶜ, f i) + ∑ i ∈ Gᶜ, h i) + (((∑ i ∈ G, f i) + ∑ i ∈ G, h i) +
        ((∑ i ∈ G, f i) + ∑ i ∈ G, h i)) := by ac_rfl
    _ = _ := by rw [hzero,add_zero]

include hcover hL in
theorem color_walk (m a : Equiv.Perm I) (g : I → Fin 3)
    (hg : ∀ i, g (a i) = g i) (t : Fin 3)
    (hc : ∀ f : I → Bool, (∀ i, f i = f (m i)) →
      (∀ i, g i = t → f i = f (a i)) → ∀ i j, f i = f j) :
    let G := univ.filter fun i => g i = t
    ∃ l, IsTour r l ∧ ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c r l r ≤
        (∑ i, line c (L i)) + (∑ i ∈ G, line c (L i)) +
          (∑ i, c (H r L i) (D r L (m i))) +
            ∑ i ∈ G, c (H r L i) (D r L (a i)) := by
  intro G
  have hconn : Connected (capEnds m a) (capSet false univ ∪ capSet true G ∪ ∅) := by
    rw [union_empty]
    intro f hf
    apply hc f
    · exact fun i => hf (false,i) (mem_union_left _ (mem_capSet.mpr ⟨rfl,mem_univ _⟩))
    · exact fun i hi =>
        hf (true,i) (mem_union_right _ (mem_capSet.mpr ⟨rfl,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))
  obtain ⟨l,hl,hcost⟩ := fixed_walk r L hcover hL (capEnds m a) _
    (ports_mem r L hL m a (fun _ => false) (fun _ => true) (fun _ => false) (fun _ => true))
    Gᶜ _ ∅ (fits_ports r L (color_fits m a g hg t)) hconn
  refine ⟨l,hl,fun c hs hz ht => ?_⟩
  have h := hcost c hs hz ht
  rw [sum_union (capSet_false_true_disjoint univ G), sum_capSet, sum_capSet] at h
  simpa [ports, tip, add_assoc] using h

#print axioms color_walk

end
end RailBridge
