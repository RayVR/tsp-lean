import PortStars.Response

/-!
# Four prescribed links

On a four-edge shore, any single city can serve as the entire reserve.
Three different choices suffice for the internal price on a separated shore.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A B Z U : Finset V} {x y : E → Bool} {z : V → Bool}
    {v : V} {e : E}

omit [DecidableEq E] in
/-- On a four-edge shore any one city meets the cut requirements. -/
theorem single_reserve (hg : Quartic g) (hb : (border g B).card = 4) (hv : v ∈ B) :
    PortReserve g B {v} := by
  refine ⟨singleton_subset_iff.mpr hv,by simp [hb],fun A ha hn => ?_⟩
  obtain ⟨a,ha'⟩ := hn
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (border g B).card by omega)
  have hout : ∃ w, w ∉ B := by
    by_contra! h
    exact mem_border.mp he (iff_of_true (h _) (h _))
  obtain ⟨b,hb'⟩ := hout
  have hne : b ∉ A := fun h => hb' (ha h)
  have hc := hg.cuts (fun w => decide (w ∈ A)) ⟨a,b,by simp [ha',hne]⟩
  rw [← card_border_boundary] at hc
  have hh : (A ∩ {v}).card ≤ 1 := (card_le_card inter_subset_right).trans_eq (card_singleton _)
  omega

/-- A prescribed city can absorb the entire discrepancy for any even colors
at four ports. No internal cut hypothesis beyond the original quartic cuts is necessary. -/
theorem extend_four (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hb : (border g B).card = 4) (hv : v ∈ B)
    (hx : Even (color x true ∩ border g B).card) :
    ∃ (y : E → Bool) (c : Bool), (∀ e ∈ border g B, y e = x e) ∧ Fits g B y v c := by
  obtain ⟨y,hy,hd⟩ := (single_reserve hg hb hv).extend (fun w _ => hg.degree w) hl
    (x := x) (by rw [← count_true];exact hx)
  refine ⟨y,decide ((star g v ∩ color y true).card = 0),hy,fun w hw b => ?_⟩
  have he := (hd _ hw).1
  have he' := complement_degree hg y w true
  rw [Bool.not_true] at he'
  have h := (hd _ hw).2
  rw [Nat.even_iff] at he
  rw [Nat.even_iff]
  by_cases hne : w = v
  · subst w
    cases b <;> simp only [true_and, true_eq_decide_iff, false_eq_decide_iff] <;> omega
  rw [unforced_degree hg (h (by simp [hne])) b]
  exact ⟨rfl,by omega⟩

/-- The four port colors can differ across the three pairs. -/
theorem Separated.four_responds (hs : Separated g B)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : (border g B).card = 4)
    (hn : 6 ≤ B.card) : Responds g B := by
  intro x hx
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := ↥B) (by
    rw [Fintype.card_fin,Fintype.card_coe]
    omega)
  let u (j : Fin 3) := (a j).val
  have hu (j) : u j ∈ B := (a j).property
  have hi : Function.Injective u := fun _ _ h => a.injective (Subtype.ext h)
  choose p c hp hf using fun j => extend_four hg hl hb (hu j) (hx j)
  refine ⟨p,hp,fun j v hv => ?_,?_⟩
  · rw [inter_comm]
    exact (hf j v hv true).1
  intro Y _ P f h
  exact internal_price hg hs hn hi (fun j => ⟨hu j,hf j⟩) P f h

#print axioms extend_four
#print axioms Separated.four_responds

end
end RailBridge.SixBlock
