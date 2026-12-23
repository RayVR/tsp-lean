import FourMixed
import PairChanges

/-!
# Three local samples with two specified root states

Two even sets and their symmetric difference suffice for the local test
on a triangle-free atom with vertex connectivity four.
The rank inequality on the components remains open.
-/

namespace RailBridge.Paired

open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

theorem mark_width {k : ℕ} (hp : Orders g p) (hr : Ports g r)
    (hw : ∀ z, Parity g z → PathSubtour.Nonconstant z →
      k ≤ (univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d).card)
    (z : E → Bool) (hn : PathSubtour.Nonconstant z)
    (hz : ∀ v, z (p v 0) = z (p v 1) ∧ z (p v 2) = z (p v 3)) :
    k ≤ (univ.filter fun v => z (p v 0) ≠ z (p v 2)).card +
      (((star g none).erase (r 0)).filter fun e => z e = true).card := by
  let t : E → ZMod 2 := fun e => if z e then 1 else 0
  have ht : FixedPairs p t := fun v => by simp [t,(hz v).1,(hz v).2]
  have he : paintBit t = z := by ext e; simp [paintBit,t]
  have hpe : Parity g z := he ▸ (ht.legal hp hr).paintBit
  let D := univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d
  let B := univ.filter fun v => z (p v 0) ≠ z (p v 2)
  let R := ((star g none).erase (r 0)).filter fun e => z e = true
  have charge (d : E) (hd : d ∈ star g none) (hz : z d = true) : R.Nonempty := by
    let T := (star g none).filter fun e => z e = true
    have he : Even T.card := by
      unfold T
      rw [card_filter]
      convert hpe none using 1
      exact sum_congr rfl fun e _ => by cases h : z e <;> simp [h]
    have hl : 1 < T.card := by
      have ht : 0 < T.card := card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,hz⟩⟩
      obtain ⟨m,hm⟩ := he
      omega
    obtain ⟨e,he,hne⟩ := exists_ne_of_one_lt_card hl (r 0)
    exact ⟨e,mem_filter.mpr ⟨mem_erase.mpr ⟨hne,(mem_filter.mp he).1⟩,(mem_filter.mp he).2⟩⟩
  have hb (v) (hv : some v ∈ D) : v ∈ B := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro h
    have heq : ∀ j : Fin 4, z (p v j) = z (p v 0) := by
      intro j
      fin_cases j
      · rfl
      · exact (hz v).1.symm
      · exact h.symm
      · exact (hz v).2.symm.trans h.symm
    obtain ⟨e,he,d,hd,hed⟩ := (mem_filter.mp hv).2
    rw [← (hp v).2] at he hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    exact hed ((heq i).trans (heq j).symm)
  have hd : D ⊆ B.image some ∪ R.image (fun _ => none) := by
    rintro (_|v) hv
    · obtain ⟨e,he,d,hd,hed⟩ := (mem_filter.mp hv).2
      apply mem_union_right
      cases h : z e
      · have h' : z d = true := by cases hx : z d <;> simp_all only [ne_eq,not_true_eq_false]
        obtain ⟨a,ha⟩ := charge d hd h'
        exact mem_image.mpr ⟨a,ha,rfl⟩
      obtain ⟨a,ha⟩ := charge e he h
      exact mem_image.mpr ⟨a,ha,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (hb v hv))
  exact (hw z hpe hn).trans ((card_le_card hd).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))

private theorem realize_root (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1) (hc : SixCuts g)
    {A B : V → E} (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hr : Ports g r) (a : Fin 4) :
    ∃ x, Parity g x ∧ cutState (x ∘ r) = a := by
  obtain ⟨b,hb⟩ := exists_ne a
  obtain ⟨I,_,w,x,_,_,_,he,_,_,hm,_⟩ := local_response hg hl hs hc h hr b
  by_contra! hf
  have ht := hm a
  have h0 (i : I) : (if cutState (x i ∘ r) = a then w i else 0) = 0 :=
    if_neg (hf (x i) (he i))
  simp only [h0,sum_const_zero,omitState,if_neg hb] at ht
  norm_num at ht

/-- Select the states at the root for the first two rows.
The conclusion has no rank hypothesis or rank conclusion. -/
theorem three_local (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1) (h6 : SixCuts g)
    (ht : ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
      (star g u ∩ star g v).Nonempty → (star g u ∩ star g w).Nonempty →
      Disjoint (star g v) (star g w))
    (hc : ∀ A B : Finset (Option V), A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, Disjoint (star g a) (star g b)) → 4 ≤ (A ∪ B)ᶜ.card)
    {A B : V → E} (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (hr : Ports g r) (a b : Fin 4) :
    ∃ x : Fin 3 → E → Bool, (∀ i, Parity g (x i)) ∧ (∀ e, x 2 e = (x 0 e ^^ x 1 e)) ∧
      cutState (x 0 ∘ r) = a ∧ cutState (x 1 ∘ r) = b ∧
      (∀ v, sep (fun _ => 1/3) x (A v) (B v) = 2/3) ∧
      ∀ d e, sep (fun _ => 1/3) x d e ≤ 2/3 := by
  choose p hi he ha hb using fun v =>
    order_marks _ (hg.degree (some v)) (h v).1 (h v).2.1 (h v).2.2
  have hp : Orders g p := fun v => ⟨hi v,he v⟩
  let s : Bool → Fin 4 := fun i => if i then b else a
  choose x hx ht' using fun i => realize_root hg hl hs h6 h hr (s i)
  obtain ⟨y,hy,hr',hm⟩ := separate_marks hg hp hr
    (fun z hn hz => (mark_width hp hr (fun _ => four_mixed hg hl hs ht hc) z hn hz).trans
      (Nat.add_le_add_left (card_le_card (filter_subset_filter _ (erase_subset _ _))) _)) x hx
  let X := ![y false,y true,fun e => y false e ^^ y true e]
  have hd (d) : X 2 d = (X 0 d ^^ X 1 d) := rfl
  have hstate (i) : cutState (y i ∘ r) = s i := by
    have heq : y i ∘ r = x i ∘ r := funext (hr' i)
    rw [heq,ht']
  refine ⟨X,parity_three (hy false) (hy true) hd,hd,hstate false,hstate true,?_,?_⟩
  · intro v
    rw [three_sep hd,if_neg]
    rintro ⟨h₀,h₁⟩
    obtain ⟨i,hi⟩ := hm v
    rw [ha,hb] at hi
    cases i
    · exact hi h₀
    · exact hi h₁
  intro d e
  rw [three_sep hd]
  split <;> norm_num

#print axioms three_local

end
end RailBridge.Paired
