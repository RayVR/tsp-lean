import PathCounts

/-!
# The exact threshold for one third of the initial trees

A cut of size six entirely on the path limits its initial frequency
to one quarter. If no cut of size four or six is entirely on the path,
the frequency can reach one third with all repair guarantees.
-/

namespace CutParityLaw.Six

open Finset RailBridge
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {p : Pattern}

private theorem forest_count {H : E → ℕ}
    (h : Connected g (univ.filter fun e => 0 < H e))
    (ht : (∑ e, H e) + 1 = Fintype.card V)
    (z : V → Bool) (hz : ∃ v, z v = true) :
    (∑ e, if z (g e).1 ∧ z (g e).2 then H e else 0) + 1 ≤
      (univ.filter fun v => z v).card := by
  obtain ⟨v,hv⟩ := hz
  let f (u) := if z u then v else u
  let S := univ.filter fun u => z u
  have hsub : insert v Sᶜ ⊆ univ.image f := by
    intro u hu
    refine mem_image.mpr ⟨u,mem_univ _,?_⟩
    rcases mem_insert.mp hu with rfl | hu
    · simp [f,hv]
    simp [f,show z u ≠ true from fun hx => mem_compl.mp hu (mem_filter.mpr ⟨mem_univ _,hx⟩)]
  have hbound := card_le_card hsub
  have hv' : v ∈ S := by simp [S,hv]
  rw [card_insert_of_not_mem (by simpa using hv'),card_compl] at hbound
  let T := univ.filter fun e => 0 < H e
  let P := univ.filter fun e => ¬ (z (g e).1 ∧ z (g e).2)
  have hr := connected_rank_on (ends := g) (S := ∅) (F := T) (P := P)
    (by simpa using h) f (by
      intro e he
      simp [P] at he
      simp [f,he])
  have hw : (T ∩ P).card + (∑ e, if z (g e).1 ∧ z (g e).2 then H e else 0) ≤ ∑ e, H e := by
    rw [show (T ∩ P).card = ∑ e, if e ∈ T ∩ P then 1 else 0 by
          rw [sum_boole,Nat.cast_id]; congr 1; ext; simp,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    simp only [T,P,mem_inter,mem_filter,mem_univ,true_and]
    by_cases hq : z (g e).1 ∧ z (g e).2
    · simp [hq]
    simp only [hq,not_false_eq_true,and_true,if_false,add_zero]
    split <;> omega
  change _ ≤ S.card
  omega

/-- Any list with half marginals obeys the same cut bound. The proof
uses only the initial trees on the vertices other than the root. -/
theorem frequency_cut (hr : RegularShore g a) {M : E → ℕ} (h : Fills g a p M) (hp : p.1 < 3)
    {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} (hn : Fintype.card I = 2 * m)
    (H : I → E → ℕ) (hs : ∀ e, (∑ i, H i e) = m)
    (hc : ∀ i, Connected g (univ.filter fun e => 0 < H i e))
    (K : Finset I) (hk : K.Nonempty) (he : ∀ i ∈ K, H i = M)
    (z : V → Bool) (hz : ∃ v, z v = true) :
    K.card * (crossing g M z + pins p (z ∘ a)) + 4 * m ≤
      2 * K.card + m * outlet g a z := by
  have hsize := hr.close_properties.2.1 (fun _ => 1)
  simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,
    smul_eq_mul,mul_one] at hsize
  have ht := tree_size (by omega) hn hs hc
  let s := (univ.filter fun v => z v).card
  let inside (W : E → ℕ) := ∑ e, if z (g e).1 ∧ z (g e).2 then W e else 0
  have hsum : (∑ i, inside (H i)) = m * inside (fun _ => 1) := by
    unfold inside
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    split <;> simp [hs]
  have hsub : (∑ i ∈ K, inside (H i)) = K.card * inside M := by
    rw [sum_congr (rfl : K = K) (fun i hi => congrArg inside (he i hi)),sum_const,smul_eq_mul]
  have hrest : (∑ i ∈ Kᶜ, inside (H i)) + Kᶜ.card ≤ Kᶜ.card * s := by
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,Nat.cast_id,mul_one] using
      (sum_le_sum (s := Kᶜ) (f := fun i => inside (H i) + 1) (g := fun _ => s)
        fun i _ => forest_count (hc i) (ht i) z hz)
  rw [← sum_add_sum_compl K,hsub] at hsum
  obtain ⟨i,hi⟩ := hk
  have hm := ht i
  rw [he i hi] at hm
  have hl : 2 * s = crossing g M z + pins p (z ∘ a) + 2 * inside M :=
    path_counts hr.loopless h hp hm z
  have hg : 4 * s = outlet g a z + 2 * inside (fun _ => 1) := regular_counts hr z
  have hn' : K.card + Kᶜ.card = 2 * m := (card_add_card_compl K).trans hn
  nlinarith only [hrest,hsum,hn',congrArg (· * s) hn',congrArg (K.card * ·) hl,congrArg (m * ·) hg]

#print axioms frequency_cut

variable {L : Finset E}

/-- Even before repairs, a frequency of at least one third requires
two unused edges at each cut of size four or six. -/
theorem third_cuts (hr : RegularShore g a) (hp : p.1 < 3)
    (h : Fills g a p (fun e => (decide (e ∈ L)).toNat))
    {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} (hm : 0 < m) (hn : Fintype.card I = 2 * m)
    (H : I → E → ℕ) (hs : ∀ e, (∑ i, H i e) = m)
    (hc : ∀ i, Connected g (univ.filter fun e => 0 < H i e))
    (K : Finset I) (hk : 2 * m ≤ 3 * K.card)
    (he : ∀ i ∈ K, H i = (fun e => (decide (e ∈ L)).toNat)) :
    LeavesTwo g a L p 8 := by
  intro z hz
  have hf := frequency_cut hr h hp hn H hs hc K (card_pos.mp (by omega)) he z hz
  have hl := row_cut h hp z hz
  have heven := h.even z
  have hg := regular_counts hr z
  have hcut := hr.cut z hz
  let t := crossing g (fun e => (decide (e ∈ L)).toNat) z + pins p (z ∘ a)
  change K.card * t + _ ≤ _ at hf
  change 2 ≤ t at hl
  change Even t at heven
  have hbound : 2 * t + 8 ≤ 3 * outlet g a z := by
    apply Nat.le_of_mul_le_mul_left _ hm
    obtain ⟨l,hl'⟩ := Nat.exists_eq_add_of_le hl
    rw [hl'] at hf ⊢
    linarith only [hf,Nat.mul_le_mul_right l hk]
  change _ ∨ t + 2 ≤ _
  obtain ⟨d,hd⟩ := heven
  omega

/-- The one-third frequency test is exact. Whenever the cut test holds,
uniform pairs and the full repair law can be imposed at the same time. -/
theorem rooted_list_iff (hr : RegularShore g a) (hp : p.1 < 3)
    (h : Fills g a p (fun e => (decide (e ∈ L)).toNat)) :
    RootedList g a (fun e => (decide (e ∈ L)).toNat) ↔ LeavesTwo g a L p 8 := by
  refine ⟨?_,fun hc => hc.rooted_list hr hp h⟩
  rintro ⟨k,hk,H,J,_,hs,hc,_,hfix,_⟩
  refine third_cuts hr hp h (show 0 < 3 * k by omega) (by simp; ring)
    (fun i e => H i (.inl e)) (fun e => (hs _).1) hc
    (univ ×ˢ ({0} : Finset (Fin 3))) (by simp; omega) ?_
  rintro ⟨i,j⟩ hij
  obtain rfl : j = 0 := (mem_singleton.mp (mem_product.mp hij).2)
  exact funext fun e => (hfix i e).1

#print axioms third_cuts
#print axioms rooted_list_iff

end
end CutParityLaw.Six
