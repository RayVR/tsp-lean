import MatchingCuts.Quotas

/-!
# Simultaneous reservations for two boundary tests

Reserve a slot for each of four classes unless two classes share
four ports. In that case select a common four-set different from
the direct ports and use the quota on it.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

variable {U D R P Q Z : Finset E}

omit [Fintype E] in
private theorem flip (h : P ⊆ U) (hs : P.card = 5) (hc : U.card = 10)
    (ha : R = P ∨ R = U \ P) :
    R.card = 5 ∧ (U \ R = P ∨ U \ R = U \ P) := by
  rcases ha with rfl|rfl
  · exact ⟨hs,.inr rfl⟩
  exact ⟨by rw [card_sdiff h,hc,hs],.inl (relative_twice h)⟩

private def countSides (U P Z : Finset E) :=
  (if P ⊆ Z then 1 else 0 : ℕ) + if U \ P ⊆ Z then 1 else 0

omit [Fintype E] in
private theorem sides (h : ¬ U ⊆ Z) (P : Finset E) :
    countSides U P Z = 0 ∨
    (countSides U P Z = 1 ∧ ∃ R ⊆ Z, R = P ∨ R = U \ P) := by
  unfold countSides
  by_cases hp : P ⊆ Z
  · have hn : ¬ U \ P ⊆ Z := by
      intro hs
      apply h
      intro e he
      by_cases h' : e ∈ P
      · exact hp h'
      exact hs (mem_sdiff.mpr ⟨he,h'⟩)
    rw [if_pos hp,if_neg hn]
    exact .inr ⟨rfl,_,hp,.inl rfl⟩
  by_cases hs : U \ P ⊆ Z
  · rw [if_neg hp,if_pos hs]
    exact .inr ⟨rfl,_,hs,.inr rfl⟩
  simp [hp,hs]

omit [Fintype E] in
private theorem small_overlap (hc : U.card = 10)
    (hp : P ⊆ U) (hp' : P.card = 5) (hq : Q ⊆ U) (hq' : Q.card = 5)
    (hn : ¬ ∃ R, R ⊆ U ∧ R.card = 4 ∧ R ≠ D ∧
      (R ⊆ P ∨ R ⊆ U \ P) ∧ (R ⊆ Q ∨ R ⊆ U \ Q))
    (hz : Z ⊆ U) (ha : ∃ R ⊆ Z, R = P ∨ R = U \ P)
    (hb : ∃ R ⊆ Z, R = Q ∨ R = U \ Q) : 7 ≤ Z.card := by
  obtain ⟨A,ha,ha'⟩ := ha
  obtain ⟨B,hb,hb'⟩ := hb
  obtain ⟨ha₁,ha₂⟩ := flip hp hp' hc ha'
  obtain ⟨hb₁,hb₂⟩ := flip hq hq' hc hb'
  by_contra! hsmall
  have := card_union_add_card_inter A B
  have := card_le_card (union_subset ha hb)
  obtain ⟨I,hi,hi'⟩ := exists_subset_card_eq (show 4 ≤ (A ∩ B).card by omega)
  obtain ⟨J,hj,hj'⟩ := exists_subset_card_eq
    (show 4 ≤ (U \ Z).card by rw [card_sdiff hz]; omega)
  have hside {R S K : Finset E} (hs : S = K ∨ S = U \ K) (h : R ⊆ S) :
      R ⊆ K ∨ R ⊆ U \ K := by
    rcases hs with rfl|rfl
    · exact .inl h
    exact .inr h
  have hi₁ := hi.trans inter_subset_left
  have hi₂ := hi.trans inter_subset_right
  by_cases hid : I ≠ D
  · exact hn ⟨I,hi₁.trans (ha.trans hz),hi',hid,hside ha' hi₁,hside hb' hi₂⟩
  have hjd : J ≠ D := by
    intro hD
    have he := (not_not.mp hid).trans hD.symm
    obtain ⟨e,he'⟩ := card_pos.mp (show 0 < I.card by omega)
    exact (mem_sdiff.mp (hj (he ▸ he'))).2 (ha (hi₁ he'))
  exact hn ⟨J,hj.trans sdiff_subset,hj',hjd,
    hside ha₂ (hj.trans (sdiff_subset_sdiff Subset.rfl ha)),
    hside hb₂ (hj.trans (sdiff_subset_sdiff Subset.rfl hb))⟩

omit [Fintype E] in
private theorem need_one {q : ℕ → Finset E}
    (hf : Fits U T q) (j : ℕ) (hj : j < 4) (hp : q j ⊆ U) :
    ¬ Disjoint T (q j) := by
  intro h
  have := hf _ hp
  rw [disjoint_iff_inter_eq_empty.mp h,card_empty] at this
  have : 0 < blocked q (q j) := card_pos.mpr
    ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,Subset.rfl⟩⟩
  omega

omit [Fintype E] in
private theorem two_slots {q : ℕ → Finset E} {a b : ℕ}
    (hf : Fits U T q) (hp : P ⊆ U)
    (ha : a < 4) (hb : b < 4) (he : q a = P) (he' : q b = U \ P) : separates U P T := by
  have h₁ := need_one hf a ha (by rw [he]; exact hp)
  have h₂ := need_one hf b hb (by rw [he']; exact sdiff_subset)
  rw [he] at h₁
  rw [he'] at h₂
  have hd : Disjoint P (U \ P) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  exact ⟨fun h => h₂ (h ▸ hd),fun h => h₁ (h ▸ hd.symm)⟩

omit [Fintype E] in
theorem reserve_two (hc : U.card = 10) (D : Finset E)
    (hp : P ⊆ U) (hp' : P.card = 5) (hq : Q ⊆ U) (hq' : Q.card = 5) :
    ∃ q, Room U D q ∧ ∀ T : Finset E, T.card = 5 → Fits U T q →
      separates U P T ∧ separates U Q T := by
  by_cases h : ∃ R, R ⊆ U ∧ R.card = 4 ∧ R ≠ D ∧
      (R ⊆ P ∨ R ⊆ U \ P) ∧ (R ⊆ Q ∨ R ⊆ U \ Q)
  · obtain ⟨R,hs,hr,hd,ha,hb⟩ := h
    obtain ⟨q,hu,ht⟩ := four_quota hc hs hr hd
    exact ⟨q,hu,fun T hT hf => ⟨ht T hT hf _ ha,ht T hT hf _ hb⟩⟩
  let q (j : ℕ) := match j with
    | 0 => P
    | 1 => U \ P
    | 2 => Q
    | _ => U \ Q
  have he (Z) : blocked q Z = countSides U P Z + countSides U Q Z := by
    rw [blocked_count,add_assoc]
    rfl
  have hs (j) : q j ⊆ U := by
    unfold q
    split
    · exact hp
    · exact sdiff_subset
    · exact hq
    exact sdiff_subset
  refine ⟨q,⟨hs,?_⟩,fun T _ hf => ⟨two_slots (a := 0) (b := 1) hf hp
    (by decide) (by decide) rfl rfl,two_slots (a := 2) (b := 3) hf hq
    (by decide) (by decide) rfl rfl⟩⟩
  intro Z hz hpos
  by_cases hu : U ⊆ Z
  · have hh : blocked q Z ≤ 4 :=
      (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have h₁ := (congrArg Finset.card (Subset.antisymm hz hu)).trans hc
    exact ⟨by omega,fun _ => .inl h₁⟩
  suffices hh : 2 * blocked q Z + 3 ≤ Z.card by exact ⟨by omega,fun h' => by omega⟩
  have hb := he Z
  rcases sides hu P with h₁|⟨h₁,h₁'⟩ <;> rcases sides hu Q with h₂|⟨h₂,h₂'⟩
  · omega
  · obtain ⟨A,ha,ha'⟩ := h₂'
    have := (flip hq hq' hc ha').1
    have := card_le_card ha
    omega
  · obtain ⟨A,ha,ha'⟩ := h₁'
    have := (flip hp hp' hc ha').1
    have := card_le_card ha
    omega
  have := small_overlap hc hp hp' hq hq' h hz h₁' h₂'
  omega

theorem direct_reservation (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g X) (z : V → Bool) (C : Finset V) :
    ∃ q, Room (border g X) (traceOn g C X) q ∧
      ∀ T : Finset E, T ⊆ border g X → T.card = 5 → Fits (border g X) T q →
        Protected g z X T := by
  obtain ⟨P,Q,hp,hp',hq,hq',hb⟩ := two_partitions hl hw hm hc z
  obtain ⟨q,hr,h⟩ := reserve_two hc.2.2 (traceOn g C X) hp hp' hq hq'
  refine ⟨q,hr,fun T ht ht' hf => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h T ht' hf
  exact hb _ ht ht' h₁ h₂ h₃ h₄

#print axioms direct_reservation

end
end RailBridge.Paired.Ten
