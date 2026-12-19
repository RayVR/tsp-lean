import SquareAuxParity

/-!
# Odd cuts have six or more edge copies

A smaller odd cut must split one square or cross one unit edge.
The induced cut on the initial cities has weight one.
-/

namespace SquareAxes

open Finset RailBridge FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool)

private def splits {T : Type} [Fintype T] (g : T → Bool → Bool) : ℕ :=
  ∑ t, jump (g t false) (g t true)

private def changes (f : Aux v t → Bool) : ℕ :=
  ∑ e : UnitArc x, jump (f (auxEnds h hn a (.inl e)).1) (f (auxEnds h hn a (.inl e)).2)

private theorem expand_aux_cut (f : Aux v t → Bool) :
    RailBridge.boundary (auxEnds h hn a) f = changes h hn a f +
      2 * splits (fun i s => f (.inl (.inl i,s))) + 4 * splits (fun u s => f (.inl (.inr u,s))) := by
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

private def citySide (v : I × Bool × Bool → V) (t : T × Fin 3 → V)
    (a : I → Bool) (f : Aux v t → Bool) (u : V) : Bool :=
  if hu : u ∈ Set.range v then
    let p := Classical.choose hu
    f (.inl (.inl p.1,axis (a p.1) p.2))
  else if ht : u ∈ Set.range t then
    f (.inr (Classical.choose ht).1)
  else f (.inl (.inr ⟨u,not_or_intro hu ht⟩,false))

include h in
private theorem side_view (f : Aux v t → Bool) (i : I) (p : Bool × Bool) :
    view v (citySide v t a f) i p = f (.inl (.inl i,axis (a i) p)) := by
  have hu : v (i,p) ∈ Set.range v := Set.mem_range_self _
  rw [view,citySide,dif_pos hu,h.injective (Classical.choose_spec hu)]

include h in
private theorem side_tri (f : Aux v t → Bool) (j : T) (p : Fin 3) :
    citySide v t a f (t (j,p)) = f (.inr j) := by
  have hu : t (j,p) ∉ Set.range v := by
    rintro ⟨q,hq⟩
    exact h.apart q (j,p) hq
  have ht : t (j,p) ∈ Set.range t := Set.mem_range_self _
  rw [citySide,dif_neg hu,dif_pos ht,h.unique (Classical.choose_spec ht)]

private theorem side_slot (f : Aux v t → Bool)
    (ho : ∀ u, f (.inl (.inr u,false)) = f (.inl (.inr u,true)))
    (u w : V) (hw : 1 ≤ x u w) :
    f (auxSlot h hn a u w hw) = citySide v t a f u := by
  by_cases hu : u ∈ Set.range v
  · rw [citySide,dif_pos hu,auxSlot,dif_pos hu]
  rw [citySide,dif_neg hu,auxSlot,dif_neg hu]
  by_cases ht : u ∈ Set.range t
  · rw [dif_pos ht,dif_pos ht]
  rw [dif_neg ht,dif_neg ht]
  dsimp only
  generalize outsideEquiv h hn _ _ = b
  cases b
  · rfl
  exact (ho _).symm

private theorem changes_sum (f : Aux v t → Bool)
    (ho : ∀ u, f (.inl (.inr u,false)) = f (.inl (.inr u,true))) :
    changes h hn a f =
      ∑ u, ∑ w, if 1 ≤ x u w then jump (citySide v t a f u) (citySide v t a f w) else 0 := by
  rw [changes,Fintype.sum_sigma]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter]
  have he := Finset.sum_subtype (F := unitEndFintype x u) (p := fun w => w ∈ unitEnds x u) (unitEnds x u)
    (fun w => Iff.rfl) (fun w => jump (citySide v t a f u) (citySide v t a f w))
  change _ = ∑ w ∈ unitEnds x u, _
  rw [he]
  refine sum_congr rfl fun w _ => ?_
  simp only [auxEnds,side_slot h hn a f ho]

private theorem unit_cut (f : Aux v t → Bool)
    (ho : ∀ u, f (.inl (.inr u,false)) = f (.inl (.inr u,true)))
    (hs : splits (fun i s => f (.inl (.inl i,s))) = 0) :
    changes h hn a f ≠ 2 := by
  let g := citySide v t a f
  have he (u w : V) (hp : 0 < x u w) (hl : x u w < 1) : g u = g w := by
    have hc (i : I) (p q : Bool × Bool) : g (v (i,p)) = g (v (i,q)) := by
      change view v (citySide v t a f) i p = view v (citySide v t a f) i q
      rw [side_view h,side_view h]
      have hu := unsplit (g := fun i s => f (.inl (.inl i,s))) hs i
      cases axis (a i) p <;> cases axis (a i) q <;> first | rfl | exact hu | exact hu.symm
    rcases h.support u w hp hl with ⟨i,p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨j,p,q,_,rfl,rfl⟩
    · exact hc i _ _
    · exact hc i _ _
    exact (side_tri h a f j p).trans (side_tri h a f j q).symm
  have hw (u w : V) : (if g u ≠ g w then (1:ℝ) else 0) * x u w =
      ((if 1 ≤ x u w then jump (g u) (g w) else 0 : ℕ) : ℝ) := by
    by_cases hu : 1 ≤ x u w
    · rw [if_pos hu,h.unit_value hn hu]
      simp [jump]
    rw [if_neg hu]
    rcases (h.feasible.nonneg u w).eq_or_lt with hz | hp
    · simp [← hz]
    simp [he u w hp (lt_of_not_ge hu)]
  intro hh
  have hp : price x g = 1 := by
    rw [changes_sum h hn a f ho] at hh
    have hj := congrArg (fun n : ℕ => (n : ℝ)) hh
    simp only [Nat.cast_sum,Nat.cast_ofNat] at hj
    unfold price objective
    simp_rw [hw]
    rw [show g = citySide v t a f from rfl,hj]
    norm_num
  have hnc : PathSubtour.Nonconstant g := by
    by_contra hnc
    have hsame (u w : V) : g u = g w := by
      by_contra hx
      exact hnc ⟨u,w,hx⟩
    have hz : price x g = 0 := by
      simp [price,objective,fun u w => eq_true (hsame u w)]
    linarith
  linarith [h.price_ge hnc]

private theorem city_rows (f : Aux v t → Bool)
    (ho : ∀ u, f (.inl (.inr u,false)) = f (.inl (.inr u,true)))
    (hu : changes h hn a f = 0) : Rows v x a (citySide v t a f) := by
  constructor
  · intro u w hlink
    by_cases hw : 1 ≤ x u w
    · let e : UnitArc x := ⟨u,⟨w,by simp [unitEnds,hw]⟩⟩
      have he := sum_eq_zero_iff.mp hu e (mem_univ e)
      have hr : 1 ≤ x w u := by rwa [h.feasible.symm]
      change jump (f (auxSlot h hn a u w hw)) (f (auxSlot h hn a w u hr)) = 0 at he
      simpa [jump,side_slot h hn a f ho] using he
    obtain ⟨hp,hq⟩ := h.other hlink
    rcases h.support _ _ hp (lt_of_not_ge hw) with ⟨i,p,hh | hh⟩ | ⟨j,p,q,_,rfl,rfl⟩
    · exact (hq i p (.inl hh)).elim
    · exact (hq i p (.inr ⟨hh.2,hh.1⟩)).elim
    rw [side_tri h,side_tri h]
  intro i p q he
  rw [side_view h,side_view h,he]

theorem six_of_odd (f : Aux v t → Bool) (hf : Odd (∑ u, bit (f u))) :
    6 ≤ RailBridge.boundary (auxEnds h hn a) f := by
  by_contra! hsmall
  have hb := aux_boundary_small h hn a f hf hsmall
  rw [expand_aux_cut] at hb
  have ho : ∀ u, f (.inl (.inr u,false)) = f (.inl (.inr u,true)) :=
    unsplit (g := fun u s => f (.inl (.inr u,s))) (by omega)
  have hs : 0 < splits (fun i s => f (.inl (.inl i,s))) := by
    by_contra! hz
    exact unit_cut h hn a f ho (by omega) (by omega)
  obtain ⟨i,hi⟩ : ∃ i, f (.inl (.inl i,false)) ≠ f (.inl (.inl i,true)) := by
    by_contra! hz
    simp [splits,hz,jump] at hs
  have hu : changes h hn a f = 0 := by omega
  have hc : PathSubtour.Nonconstant (citySide v t a f) := by
    refine ⟨v (i,false,false),v (i,true,true),?_⟩
    change view v (citySide v t a f) i (false,false) ≠ view v (citySide v t a f) i (true,true)
    simpa [side_view h,axis] using hi
  have hm := h.min_row_cut (city_rows h hn a f ho hu) hc
  have he :
      (univ.filter fun k => view v (citySide v t a f) k (false,false) ≠
        view v (citySide v t a f) k (true,true)).card = splits (fun k s => f (.inl (.inl k,s))) := by
    rw [card_filter,splits]
    refine sum_congr rfl fun k _ => ?_
    simp [side_view h,axis,jump]
  rw [he] at hm
  omega

#print axioms six_of_odd

end
end SquareAxes
