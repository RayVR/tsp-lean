import TwoExits
import RailPoint

/-!
# Four edges across each cut of the rail labels

If no edge of the second pairing crosses the cut, count the squares
with distinct colors on their outgoing arcs. Each gives two edges across the cut.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))

variable (h2 : TwoExits (fun i => (a.symm i).1)) (hl : ∀ i, (a i).1 ≠ i.1)

omit [DecidableEq V] in
include hb h2 hl in
theorem two_mixed (g : V × Bool → Bool) (hg : PathSubtour.Nonconstant g)
    (hf : ∀ i, g i = g (b i)) :
    ∃ u v, u ≠ v ∧ g (u,false) ≠ g (u,true) ∧ g (v,false) ≠ g (v,true) := by
  let S := univ.filter fun v => ∀ j : Bool, g (v,j) = true
  have mix (i : V × Bool) (hi : g i = true) (hs : i.1 ∉ S) :
      g (i.1,false) ≠ g (i.1,true) := by
    intro hh
    apply hs
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j
    have h : ∀ a b, g (i.1,a) = g (i.1,b) := by
      intro a b
      cases a <;> cases b <;> first | rfl | exact hh | exact hh.symm
    exact (h j i.2).trans hi
  have hq (v j) : g (a (v,j)) = g (v,!j) := by simpa [hb] using (hf (v,!j)).symm
  by_cases hne : S.Nonempty
  · have hpr : S ≠ univ := by
      intro h
      have hh (i : V × Bool) : g i = true :=
        (mem_filter.mp (h.symm ▸ mem_univ i.1 : i.1 ∈ S)).2 i.2
      obtain ⟨u,v,hne⟩ := hg
      exact hne ((hh u).trans (hh v).symm)
    obtain ⟨u,hu⟩ := hne
    obtain ⟨i,hi,hx,_⟩ := h2 S ⟨u,hu⟩ hpr (u,false)
    obtain ⟨j,hj,hy,hji⟩ := h2 S ⟨u,hu⟩ hpr i
    have hp (k : V × Bool) (hk : k.1 ∈ S) :
        g ((a.symm k).1, !(a.symm k).2) = true := by
      rw [← hq]
      simpa using (mem_filter.mp hk).2 k.2
    have hm := mix _ (hp i hi) hx
    have hn := mix _ (hp j hj) hy
    refine ⟨_,_,?_,hm,hn⟩
    intro he
    apply hji
    apply a.symm.injective
    refine Prod.ext he.symm ?_
    have h' := hp j hj
    rw [← he] at h'
    have h'' := hp i hi
    refine Classical.byContradiction fun hne => ?_
    apply hm
    cases hx' : (a.symm i).2 <;> cases hy' : (a.symm j).2 <;>
      simp [hx',hy'] at hne h' h'' ⊢ <;> simp [h',h'']
  obtain ⟨i,hi⟩ : ∃ i, g i = true := by
    obtain ⟨u,v,hne⟩ := hg
    by_cases hu : g u = true
    · exact ⟨u,hu⟩
    exact ⟨v, by cases hx : g v <;> cases hy : g u <;> simp [hx,hy] at hne hu ⊢⟩
  have hb' : (b i).1 ≠ i.1 := by rw [hb i.1 i.2]; exact hl _
  exact ⟨i.1,(b i).1,hb'.symm,mix i hi (fun h => hne ⟨_,h⟩),
    mix (b i) ((hf i).symm.trans hi) (fun h => hne ⟨_,h⟩)⟩

include hb h2 hl in
theorem square_boundary [Nonempty V] (ha : ∀ g : V × Bool → Bool, PathSubtour.Nonconstant g →
    ∃ i, g i = true ∧ g (a i) = false)
    (g : V × Bool → Bool) (hg : PathSubtour.Nonconstant g) :
    4 ≤ (∑ i, if g i ≠ g (a i) then (1 : ℝ) else 0) +
      ∑ i, if g i ≠ g (b i) then (1 : ℝ) else 0 := by
  obtain ⟨i,hi,hi'⟩ := ha g hg
  have h := transition_two a g ⟨i, by simp [hi,hi']⟩
  by_cases hdiff : ∃ i, g i ≠ g (b i)
  · linarith only [h, transition_two b g hdiff]
  push_neg at hdiff
  obtain ⟨u,v,hne,hu,hv⟩ := two_mixed a b hb h2 hl g hg hdiff
  have hx (v j) : g (a (v,j)) = g (v,!j) := by simpa [hb] using (hdiff (v,!j)).symm
  have hz : (∑ i, if g i ≠ g (b i) then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun i _ => if_neg (not_not.mpr (hdiff i))
  rw [hz, add_zero, Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ({u,v} : Finset V))
    (fun _ _ _ => sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl))
  norm_num [hne,Fintype.sum_bool,hx,hu,hv,hu.symm,hv.symm]

#print axioms square_boundary

end
end RailBridge
