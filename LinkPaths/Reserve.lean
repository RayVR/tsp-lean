import LinkPaths.PairCounts
import LinkPaths.Repeats

/-!
# Free edges for requests on the classes

Minimum cut at least 2k allows k arbitrary edges in reserve.
A vertex pays one charge for each reserved end.
-/

namespace RailBridge.Precolor
open Finset Uniform
noncomputable section

variable {V E I J : Type} [Fintype E] [DecidableEq E] [DecidableEq I] [Fintype I]
    {g : E → V × V} {p : E → I} {D : Finset E}

variable [DecidableEq V] [Fintype V] [Nonempty I]

theorem reserve (R : Finset E)
    (hk : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      2 * Fintype.card I ≤ (border g S).card)
    (hR : R.card ≤ Fintype.card I) :
    ∃ p : E → I, ∀ i, Connected g (Rᶜ.filter fun e => p e = i) := by
  let h (e : E) := if e ∈ R then ((g e).1,(g e).1) else g e
  let c : E → I := fun _ => Classical.choice inferInstance
  have hw (S : Finset V) (hs : S.Nonempty) (ht : S ≠ univ) :
      2 * Fintype.card I ≤ width h ∅ c S + ∑ v ∈ S, ends g R v := by
    have hh : border h S = border g S \ R := by
      ext e
      by_cases he : e ∈ R <;> simp [h,mem_border,he]
    simp only [width,seen,sdiff_empty,inter_empty,image_empty,card_empty,add_zero,hh]
    have hp : (border g S ∩ R).card ≤ ∑ v ∈ S, ends g R v := by
      rw [inter_comm]
      exact pays g R S
    have := card_sdiff_add_card_inter (border g S) R
    have := hk S hs ht
    omega
  obtain ⟨p,_,hc⟩ := extend (ends g R) (by rw [ends_sum]; omega) hw
  refine ⟨p,fun i f hf => hc i f ?_⟩
  intro e he
  by_cases hm : e ∈ R
  · simp [h,hm]
  simp only [h,if_neg hm]
  exact hf e (mem_filter.mpr ⟨mem_compl.mpr hm,(mem_filter.mp he).2⟩)

#print axioms reserve

end
end RailBridge.Precolor
