import LinkPaths.Orders

/-!
# Supply both bits on a six-port piece

Use one connected class to attain the requested parity. Keep the
other two connected classes on their prescribed sides.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {t : Hub → V} {A B M : Finset E} {p c : E → Fin 3}

private theorem fill_parity {R T : Finset E} (ht : Connected g T) (hd : Disjoint R T)
    {x : Hub → Bool} (hx : Even (color x true).card) (t : Hub → V) :
    ∃ K ⊆ T, ∀ v, incidences g t (fun e => decide (e ∈ R ∪ K)) x true v % 2 = 0 := by
  let L (f : V → ZMod 2) := (∑ e ∈ R, (f (g e).1 + f (g e).2)) +
    ∑ w ∈ color x true, f (t w)
  have ha : ∀ f h, L (f + h) = L f + L h := by
    intro f h
    simp only [L,Pi.add_apply,sum_add_distrib]
    abel
  have ho : L (fun _ => 1) = 0 := by
    have h := (ZMod.natCast_zmod_eq_zero_iff_dvd (color x true).card 2).mpr
      (even_iff_two_dvd.mp hx)
    simp [L,zmod_two_double,h]
  obtain ⟨Y,hy⟩ := subset_parity_exists (fun e : T => g e)
    (fun f hf => ht f fun e he => hf ⟨e,he⟩) L ha ho
  let K := Y.map ⟨Subtype.val,Subtype.val_injective⟩
  have hs : K ⊆ T := by
    intro e he
    obtain ⟨u,_,rfl⟩ := mem_map.mp he
    exact u.property
  refine ⟨K,hs,fun v => ?_⟩
  have hv (f : V → ZMod 2) :
      (∑ e ∈ R ∪ K, (f (g e).1 + f (g e).2)) +
      ∑ w ∈ color x true, f (t w) = 0 := by
    rw [sum_union (hd.mono_right hs),add_right_comm]
    change L f + (∑ e ∈ K, (f (g e).1 + f (g e).2)) = 0
    simpa [K,hy] using zmod_two_double (L f)
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
  have hm : color (fun e => decide (e ∈ R ∪ K)) true = R ∪ K := by ext; simp [color]
  unfold incidences
  rw [hm]
  push_cast
  exact hv (fun z => if z = v then 1 else 0)

omit [Fintype V] [DecidableEq E] in
private theorem comp_parity (y : E → Bool) (x : Hub → Bool)
    (hr : ∀ v, incidences g t (fun _ => true) (fun _ => true) true v = 6)
    (he : ∀ v, incidences g t y x true v % 2 = 0) (v : V) :
    incidences g t y x false v % 2 = 0 := by
  have hsum : incidences g t y x false v + incidences g t y x true v = 6 := by
    have add {I : Type} [Fintype I] (p : I → Bool) (f : I → ℕ) :
        (∑ e ∈ color p false, f e) + (∑ e ∈ color p true, f e) =
          ∑ e ∈ color (fun _ => true) true, f e := by
      rw [show color (fun _ : I => true) true = univ by simp [color]]
      simpa [color] using sum_filter_add_sum_filter_not (s := univ) (fun i => p i = false) f
    rw [← hr v]
    unfold incidences
    rw [add_add_add_comm,add,add]
  have := he v
  omega

/-- Only the two prescribed labels need simultaneous extensions.
The partition of the other edges can change with the order. -/
theorem response_of_omissions
    (hr : ∀ v, incidences g t (fun _ => true) (fun _ => true) true v = 6)
    (hp : ∀ r : Fin 3, ∃ q : E → Fin 3,
      (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
        ∀ e ∈ M, c e ≠ r → q e = c e) : Response g t M c := by
  intro r x hx
  obtain ⟨q,hq,h⟩ := hp r
  let R i := univ.filter fun e => q e = i
  have ne : r + 1 ≠ r := (by decide : ∀ r : Fin 3, r + 1 ≠ r) _
  have hdis : Disjoint (R (r+1)) (R r) := by
    refine disjoint_left.mpr fun e he hr => ne ?_
    exact (mem_filter.mp he).2.symm.trans (mem_filter.mp hr).2
  obtain ⟨K,hK,hv⟩ := fill_parity (hq r) hdis (hx true) t
  let y (e : E) := decide (e ∈ R (r+1) ∪ K)
  have he (e) (hne : q e ≠ r) : y e = decide (q e = r + 1) := by
    have hn : e ∉ K := fun h => hne (mem_filter.mp (hK h)).2
    simp [y,R,hn]
  refine ⟨y,?_,?_⟩
  · rintro (_|_)
    · refine ⟨connected_mono (hq (r+2)) ?_,comp_parity y x hr hv⟩
      intro e hu
      have h₂ := (mem_filter.mp hu).2
      have h₃ : q e ≠ r ∧ q e ≠ r + 1 := by
        rw [h₂]
        exact (by decide : ∀ r : Fin 3, r + 2 ≠ r ∧ r + 2 ≠ r + 1) _
      simp [color,he _ h₃.1,h₃.2]
    refine ⟨connected_mono (hq (r+1)) ?_,hv⟩
    intro e hu
    exact mem_filter.mpr ⟨mem_univ _,decide_eq_true (mem_union_left _ hu)⟩
  intro e hm hn
  have hh := h e hm hn
  rw [he _ (hh.trans_ne hn),hh]

#print axioms response_of_omissions

end
end RailBridge.SixBlock
