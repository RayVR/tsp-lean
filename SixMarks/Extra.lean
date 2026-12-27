import SixMarks.Omissions
import LinkPaths.Reserve

/-!
# Three further marks at minimum cut six

Each graph can have a separate set of edges in reserve.
The edges outside the reserve must contain three disjoint
spanning trees. Only six marks need to stay outside.
-/

namespace RailBridge.SixMarks
open Finset

open Uniform Precolor

variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : E → Fin 3} {M R : Finset E}

theorem with_reserve (hp : ∀ i, Connected g (Rᶜ.filter fun e => p e = i))
    (hm : (M \ R).card ≤ 6) : SlotRule (Omit g M) := by
  let h (e : E) := if e ∈ R then ((g e).1,(g e).1) else g e
  have hh (i) : Connected h (univ.filter fun e => p e = i) := by
    intro f hf
    apply hp i f
    intro e he
    obtain ⟨hu,hc⟩ := mem_filter.mp he
    simpa [h,mem_compl.mp hu] using hf e (mem_filter.mpr ⟨mem_univ _,hc⟩)
  refine (six hh hm).mono ?_
  intro z hz r
  obtain ⟨q,hq,hc,hd⟩ := hz r
  let v (e) := if e ∈ R then z e else q e
  refine ⟨v,?_,?_,?_⟩
  · intro i f hf
    apply hq i f
    intro e he
    by_cases he' : e ∈ R
    · simp [h,he']
    simp only [h,if_neg he']
    exact hf e (mem_filter.mpr ⟨mem_univ _,by simpa [v,he'] using (mem_filter.mp he).2⟩)
  · intro e he hn
    by_cases he' : e ∈ R
    · simp [v,he']
    exact (if_neg he').trans (hc e (mem_sdiff.mpr ⟨he,he'⟩) hn)
  refine le_trans (card_le_card ?_) hd
  intro e he
  obtain ⟨hu,hn⟩ := mem_filter.mp he
  have hv : e ∉ R := fun h => hn (if_pos h)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,hv⟩,by simpa [v,hv] using hn⟩

variable [Fintype V] [DecidableEq V]

theorem nine (hk : ∀ S : Finset V, S.Nonempty → S ≠ univ → 6 ≤ (border g S).card)
    (hm : M.card ≤ 9) : SlotRule (Omit g M) := by
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq (Nat.sub_le M.card 6)
  obtain ⟨p,hp⟩ := reserve (I := Fin 3) R (by simpa using hk)
    (by rw [Fintype.card_fin]; omega)
  apply with_reserve hp
  rw [card_sdiff hr]
  omega

#print axioms nine

end RailBridge.SixMarks
