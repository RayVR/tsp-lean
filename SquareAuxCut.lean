import SquareAuxParity

/-!
# Odd cuts have six or more edge copies

A smaller odd cut must split one square and no other pair.
This gives a cut of size one in the row graph. The minimum size is two.
-/

namespace SquareAxes

open Finset RailBridge

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)

private def splits {T : Type} [Fintype T] (g : T → Bool → Bool) : ℕ :=
  ∑ t, jump (g t false) (g t true)

private def changes (f : Aux v → Bool) : ℕ :=
  ∑ e : UnitArc x, jump (f (auxEnds h hn a (.inl e)).1) (f (auxEnds h hn a (.inl e)).2)

private theorem expand_aux_cut (f : Aux v → Bool) :
    RailBridge.boundary (auxEnds h hn a) f = changes h hn a f +
      2 * splits (fun i s => f (.inl i,s)) + 4 * splits (fun u s => f (.inr u,s)) := by
  unfold RailBridge.boundary
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change changes h hn a f + _ = _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_four,
    splits,auxEnds,sum_add_distrib]
  ring

private theorem unsplit {T : Type} [Fintype T] {g : T → Bool → Bool} (hg : splits g = 0)
    (i : T) : g i false = g i true := by
  have h := sum_eq_zero_iff.mp hg i (mem_univ i)
  simpa [jump] using h

private theorem split_square (f : Aux v → Bool) (hf : Odd (∑ u, bit (f u)))
    (ho : ∀ u, f (.inr u,false) = f (.inr u,true)) :
    ∃ i, f (.inl i,false) ≠ f (.inl i,true) := by
  by_contra! hn
  have hp (p : AuxBase v) : f (p,false) = f (p,true) := by
    cases p
    · exact hn _
    exact ho _
  apply (Nat.not_even_iff_odd.mpr hf)
  rw [Fintype.sum_prod_type]
  apply even_sum
  intro i _
  rw [Fintype.sum_bool,hp]
  exact ⟨_,rfl⟩

private def citySide (v : I × Bool × Bool → V) (a : I → Bool) (f : Aux v → Bool) (u : V) : Bool :=
  if hu : u ∈ Set.range v then
    f (.inl (squareIndex v u hu).1,axis (a (squareIndex v u hu).1) (squareIndex v u hu).2)
  else f (.inr ⟨u,hu⟩,false)

include h in
private theorem side_view (f : Aux v → Bool) (i : I) (p : Bool × Bool) :
    view v (citySide v a f) i p = f (.inl i,axis (a i) p) := by
  rw [view,citySide,dif_pos (Set.mem_range_self (i,p))]
  rw [h.injective (squareIndex_spec v _ (Set.mem_range_self (i,p)))]

private theorem side_slot (f : Aux v → Bool) (ho : ∀ u, f (.inr u,false) = f (.inr u,true))
    (u w : V) (hw : 1 ≤ x u w) :
    f (auxSlot h hn a u w hw) = citySide v a f u := by
  by_cases hu : u ∈ Set.range v
  · rw [citySide,dif_pos hu,auxSlot,dif_pos hu]
  rw [citySide,dif_neg hu,auxSlot,dif_neg hu]
  generalize outsideEquiv h hn _ _ = b
  cases b
  · rfl
  exact (ho _).symm

private theorem city_rows (f : Aux v → Bool)
    (ho : ∀ u, f (.inr u,false) = f (.inr u,true)) (hu : changes h hn a f = 0) :
    Rows v x a (citySide v a f) := by
  constructor
  · intro u w hw
    let e : UnitArc x := ⟨u,⟨w,by simp [unitEnds,hw]⟩⟩
    have he := sum_eq_zero_iff.mp hu e (mem_univ e)
    have hr : 1 ≤ x w u := by rwa [h.feasible.symm]
    change jump (f (auxSlot h hn a u w hw)) (f (auxSlot h hn a w u hr)) = 0 at he
    simpa [jump,side_slot h hn a f ho] using he
  intro i p q he
  rw [side_view h,side_view h,he]

theorem six_of_odd (f : Aux v → Bool) (hf : Odd (∑ u, bit (f u))) :
    6 ≤ RailBridge.boundary (auxEnds h hn a) f := by
  by_contra! hsmall
  have hb := aux_boundary_small h hn a f hf hsmall
  rw [expand_aux_cut] at hb
  have ho : ∀ u, f (.inr u,false) = f (.inr u,true) :=
    unsplit (g := fun u s => f (.inr u,s)) (by omega)
  obtain ⟨i,hi⟩ := split_square f hf ho
  have hs : 0 < splits (fun i s => f (.inl i,s)) := by
    by_contra! hz
    exact hi (unsplit (g := fun i s => f (.inl i,s)) (by omega) i)
  have hu : changes h hn a f = 0 := by omega
  have hc : PathSubtour.Nonconstant (citySide v a f) := by
    refine ⟨v (i,false,false),v (i,true,true),?_⟩
    change view v (citySide v a f) i (false,false) ≠ view v (citySide v a f) i (true,true)
    simpa [side_view h,axis] using hi
  have hm := h.min_row_cut (city_rows h hn a f ho hu) hc
  have he :
      (univ.filter fun k => view v (citySide v a f) k (false,false) ≠
        view v (citySide v a f) k (true,true)).card = splits (fun k s => f (.inl k,s)) := by
    rw [card_filter,splits]
    refine sum_congr rfl fun k _ => ?_
    simp [side_view h,axis,jump]
  rw [he] at hm
  omega

#print axioms six_of_odd

end
end SquareAxes
