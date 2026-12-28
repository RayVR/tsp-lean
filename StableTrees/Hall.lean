import StableTrees.Trace

/-!
# A Hall criterion for a family of finite sets

At each set of labels, fill the sum of the chains for its facets.
The parity count gives a face that meets all labels.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

variable {E I : Type} [DecidableEq E] [Fintype E] [DecidableEq I]
    {p : E → I} {P : Finset E → Prop}

def over (P : Finset E → Prop) (p : E → I) (T : Finset I) (S : Finset E) :=
  P S ∧ S.image p ⊆ T

private def sides (f : Finset I → Chains E) (T : Finset I) :=
  ∑ i ∈ T, f (T.erase i)

omit [DecidableEq E] [Fintype E] in
private theorem sides_sides (f : Finset I → Chains E) (T : Finset I) :
    sides (sides f) T = 0 := by
  unfold sides
  have h (i : I) :
      (∑ j ∈ T.erase i, f ((T.erase i).erase j)) =
        ∑ j ∈ T, if j = i then 0 else f ((T.erase i).erase j) := by
    rw [show T.erase i = T.filter (· ≠ i) by ext; simp [and_comm], sum_filter]
    simp
  simp_rw [h]
  rw [← sum_product']
  refine sum_involution (fun x _ => x.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ _
    by_cases h : i = j
    · simp [h]
    funext S
    simp [h,Ne.symm h,erase_right_comm,CharTwo.add_self_eq_zero]
  · rintro ⟨i,j⟩ _ hn he
    have hij : j = i := congrArg Prod.fst he
    simp [hij] at hn
  · exact fun x hx => mem_product.mpr (mem_product.mp hx).symm

private def Valid (P : Finset E → Prop) (p : E → I) (f : Finset I → Chains E)
    (T : Finset I) :=
  Supported (over P p T) T.card (f T) ∧ bd (f T) = sides f T ∧ tally p T (f T) = 1

private lemma sides_supported {f : Finset I → Chains E} {T : Finset I}
    (hf : ∀ i ∈ T, Valid P p f (T.erase i)) :
    Supported (over P p T) (T.card-1) (sides f T) := by
  intro S h
  unfold sides at h
  rw [sum_apply] at h
  obtain ⟨i,hi,hf'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨hp,hs⟩,hn⟩ := (hf i hi).1 S hf'
  exact ⟨⟨hp,hs.trans (erase_subset _ _)⟩,hn.trans (card_erase_of_mem hi)⟩

private lemma sides_tally {f : Finset I → Chains E} {T : Finset I} {i : I} (hi : i ∈ T)
    (hf : ∀ j ∈ T, Valid P p f (T.erase j)) :
    tally p (T.erase i) (sides f T) = 1 := by
  rw [← (hf i hi).2.2]
  unfold tally sides
  refine sum_congr rfl fun S _ => ?_
  by_cases he : S.image p = T.erase i
  · rw [if_pos he,if_pos he,sum_apply,sum_eq_single_of_mem i hi]
    intro j hj hji
    apply Classical.byContradiction
    intro hn
    have hh := ((hf _ hj).1 _ hn).1.2
    exact not_mem_erase _ _ (hh (he.symm ▸ mem_erase.mpr ⟨hji,hj⟩ : j ∈ S.image p))
  simp [he]

private theorem extend (h : ∀ T, Fills (over P p T) T.card) (n : ℕ)
    {f : Finset I → Chains E} (hf : ∀ T : Finset I, T.card ≤ n → Valid P p f T)
    (T : Finset I) (hT : T.card = n+1) :
    ∃ c, Supported (over P p T) T.card c ∧ bd c = sides f T ∧ tally p T c = 1 := by
  have hs (i : I) (hi : i ∈ T) : Valid P p f (T.erase i) :=
    hf _ (by rw [card_erase_of_mem hi,hT]; omega)
  have hz : bd (sides f T) = 0 := by
    rw [← sides_sides f T]
    unfold sides
    rw [bd_sum]
    exact sum_congr rfl fun i hi => (hs i hi).2.1
  obtain ⟨c,hc,hbd⟩ := h T _ (by omega : T.card-1 < T.card) _ (sides_supported hs) hz
  rw [show T.card-1+1 = T.card by omega] at hc
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < T.card)
  refine ⟨c,hc,hbd,?_⟩
  rw [← tally_bd hi (hc.mono fun _ a => a.2),hbd]
  exact sides_tally hi hs

private theorem chains (he : P ∅) (h : ∀ T, Fills (over P p T) T.card) (n : ℕ) :
    ∃ f : Finset I → Chains E, ∀ T : Finset I, T.card ≤ n → Valid P p f T := by
  induction n with
  | zero =>
    let e : Chains E := fun S => if S = ∅ then 1 else 0
    refine ⟨fun _ => e, fun T hT => ?_⟩
    obtain rfl : T = ∅ := card_eq_zero.mp (by omega)
    refine ⟨?_,?_,?_⟩
    · intro S hs
      obtain rfl : S = ∅ := by simpa [e] using hs
      exact ⟨⟨he,by simp⟩,rfl⟩
    · funext S
      simp [sides,bd_apply,e]
    · unfold tally
      rw [sum_eq_single_of_mem ∅ (mem_univ _)]
      · simp [e]
      · intro S _ hn
        simp [e,hn]
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    have hext (T : Finset I) : ∃ c, (T.card ≤ n → c = f T) ∧ (T.card = n+1 →
        Supported (over P p T) T.card c ∧ bd c = sides f T ∧ tally p T c = 1) := by
      by_cases hT : T.card = n+1
      · obtain ⟨c,hc⟩ := extend h n hf T hT
        exact ⟨c,fun _ => by omega,fun _ => hc⟩
      exact ⟨f T,fun _ => rfl,fun he => (hT he).elim⟩
    choose g hg using hext
    refine ⟨g,fun T hT => ?_⟩
    have hside : sides g T = sides f T := sum_congr rfl fun i hi =>
      (hg _).1 (by rw [card_erase_of_mem hi]; omega)
    unfold Valid
    rw [hside]
    rcases eq_or_lt_of_le hT with ht|ht
    · exact (hg T).2 ht
    rw [(hg T).1 (by omega)]
    exact hf T (by omega)

/-- A binary chain criterion for a set of representatives. -/
theorem hall [Fintype I] (he : P ∅) (h : ∀ T, Fills (over P p T) T.card) :
    ∃ S : Finset E, P S ∧ S.image p = univ ∧ S.card = Fintype.card I := by
  obtain ⟨f,hf⟩ := chains he h (Fintype.card I)
  obtain ⟨hs,_,ht⟩ := hf univ (by simp)
  have hn : tally p univ (f univ) ≠ 0 := by rw [ht]; exact one_ne_zero
  obtain ⟨S,_,hS⟩ := exists_ne_zero_of_sum_ne_zero hn
  split_ifs at hS with heq
  · exact ⟨S,(hs S hS).1.1,heq,by simpa using (hs S hS).2⟩
  exact (hS rfl).elim


end
end RailBridge.StableTrees
