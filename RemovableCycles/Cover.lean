import RemovableCycles.Balance
import RemovableCycles.Parallel
import MarkedIsolation

/-!
# A cover by removable cycles with simultaneous bounds for all pairs

The induction removes any vertex. Each admissible split gives a cover
with the correct bounds outside that star. A mixture restores all six local bounds.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

/-- On four edges, the four row sums force equality of opposite joint weights. -/
private theorem opposite (h : Law g m) (hg : Quartic g) {d : E}
    (he : e ∈ star g v) (hf : f ∈ star g v) (hd : d ∈ star g v)
    (hef : e ≠ f) (hed : e ≠ d) (hfd : f ≠ d) :
    ∃ r ∈ (star g v).erase e, joint m f d = joint m e r := by
  have he' : e ∉ ({f,d} : Finset E) := by simp [hef,hed]
  have hlt : ({e,f,d} : Finset E).card < (star g v).card := by
    rw [card_insert_of_not_mem he',card_pair hfd,hg.degree]
    decide
  obtain ⟨r,hr,hn⟩ := exists_mem_not_mem_of_card_lt_card hlt
  have hT : star g v = {r,e,f,d} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hr,he,hf,hd]
    rw [hg.degree,card_insert_of_not_mem hn,card_insert_of_not_mem he',card_pair hfd]
  refine ⟨r,mem_erase.mpr ⟨fun h => hn (h.symm ▸ mem_insert_self _ _),hr⟩,?_⟩
  have H := h.star_sum hg he
  have F := h.star_sum hg hf
  have D := h.star_sum hg hd
  have R := h.star_sum hg hr
  simp only [hT,sum_insert hn,sum_insert he',sum_pair hfd,h.unit] at H F D R
  linarith only [H,F,D,R,joint_comm m r e,joint_comm m r f,joint_comm m r d,
    joint_comm m f e,joint_comm m d e,joint_comm m d f]

theorem AwayLaw.complete (h : AwayLaw g v m) (hg : Quartic g) (he : e ∈ star g v)
    (hpair : ∀ f ∈ (star g v).erase e, joint m e f ≤ 1/3) : Cover g m := by
  refine ⟨h.toLaw,fun f d hfd => ?_⟩
  by_cases hf : f ∈ star g v
  · by_cases hd : d ∈ star g v
    · by_cases hef : e = f
      · subst f
        exact hpair d (mem_erase.mpr ⟨hfd.symm,hd⟩)
      by_cases hed : e = d
      · subst d
        rw [joint_comm]
        exact hpair f (mem_erase.mpr ⟨hfd,hf⟩)
      obtain ⟨r,hr,hj⟩ := opposite h.toLaw hg he hf hd hef hed hfd
      rw [hj]
      exact hpair r hr
    rw [joint_comm]
    exact h.outside _ _ hd hfd.symm
  exact h.outside _ _ hf hfd

/-- Every finite loopless quartic multigraph of minimum cut four has one
fractional cover by removable cycles. Each pair of distinct edges has joint
weight at most one third. The two edges can be arbitrarily far apart. -/
theorem exists_cover {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∃ m, Cover g m := by
  cases isEmpty_or_nonempty V with
  | inl hv =>
    exact ⟨fun _ => 0,⟨⟨fun _ => le_rfl,fun _ h => (h rfl).elim,
      fun e => (hv.false (g e).1).elim⟩,fun e => (hv.false (g e).1).elim⟩⟩
  | inr hv =>
    obtain ⟨v⟩ := hv
    rcases subsingleton_or_nontrivial (Rest v) with hsmall|hlarge
    · exact parallel hg hl v
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star g v).card by rw [hg.degree]; decide)
    suffices ∃ m, AwayLaw g v m ∧ ∀ f ∈ (star g v).erase e, joint m e f ≤ 1/3 by
      obtain ⟨m,hm,h⟩ := this
      exact ⟨m,hm.complete hg he h⟩
    apply balance_star hg he
    intro f hf hb
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    obtain ⟨p,hp,hs,h0,h1⟩ := order_marks _ (hg.degree v) he hf hne.symm
    choose a ha using fun i => other_end_of_star
      (show p i ∈ star g v from hs ▸ mem_image_of_mem p (mem_univ i))
    have h : Incidences g v p a := ⟨hp,hs,ha⟩
    obtain ⟨hq,hn⟩ := split_valid h hl hg (by rwa [h0,h1])
    obtain ⟨z,hz⟩ := exists_cover hq hn
    simpa only [h0,h1] using lift_weights h hl hg hz
termination_by Fintype.card V
decreasing_by exact Fintype.card_subtype_lt (x := v) (by simp)

#print axioms exists_cover
#print axioms Cover.tight

end
end RailBridge.RemovableCycles
