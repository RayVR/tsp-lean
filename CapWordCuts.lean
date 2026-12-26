import CapWordSpanning

/-!
# Cut structure of two short cyclic words

Each proper set has two exits. If only one word visits a label, it
has two exits from that label and two from its complement.
-/

namespace RailBridge.CapWord

open Finset

noncomputable section

variable {V I J : Type} [DecidableEq V] [Fintype I] [Fintype J]
    {U : Word I V} {W : Word J V}

/-- Count directed exits in the given order of positions. -/
def exits (U : Word I V) (S : Finset V) : ℕ :=
  ∑ i, if U.pos i ∈ S ∧ U.pos (U.next i) ∉ S then 1 else 0

def Cuts (U : Word I V) (W : Word J V) : Prop :=
  ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S) → 2 ≤ exits U S + exits W S

theorem Cuts.swap (h : Cuts U W) : Cuts W U := by
  intro S hs hv
  rw [Nat.add_comm]
  exact h S hs hv

theorem exits_le (U : Word I V) (S : Finset V) :
    exits U S ≤ (univ.filter fun i => U.pos i ∈ S).card := by
  rw [card_filter]
  exact sum_le_sum fun i _ => by split_ifs <;> first | decide | tauto

def visits (U : Word I V) (v : V) : ℕ := (univ.filter fun i => U.pos i = v).card

theorem visits_pos {v : V} : 0 < visits U v ↔ ∃ i, U.pos i = v := by
  simp [visits,card_pos,Finset.Nonempty]

theorem unique_of_one {v : V} (h : visits U v = 1) :
    ∃ i, U.pos i = v ∧ ∀ j, U.pos j = v → j = i := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have he (j : I) : U.pos j = v ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun k => U.pos k = v) ↔ j ∈ ({i} : Finset I) by rw [hi])
  exact ⟨i,(he i).mpr rfl, fun j hj => (he j).mp hj⟩

theorem visits_sum (U : Word I V) (S : Finset V) :
    ∑ v ∈ S, visits U v = (univ.filter fun i => U.pos i ∈ S).card :=
  sum_card_fiberwise_eq_card_filter _ _ _

theorem visits_le (U : Word I V) (S : Finset V) :
    ∑ v ∈ S, visits U v ≤ Fintype.card I := by
  rw [visits_sum]
  exact card_le_univ _

theorem visits_two [Nontrivial V] (h : Cuts U W) {v : V} (hv : ∀ j, W.pos j ≠ v) :
    2 ≤ visits U v := by
  obtain ⟨w,hw⟩ := exists_ne v
  have hh := h {v} (singleton_nonempty _) ⟨w,by simpa⟩
  have hw' : exits W {v} = 0 := by simp [exits,hv]
  rw [hw',Nat.add_zero] at hh
  simpa [visits] using hh.trans (exits_le U {v})

/-- One word can omit at most one label. -/
theorem only_missing [Nonempty J] [Nontrivial V] (h : Cuts U W)
    (hs : Fintype.card I ≤ 5) {v : V} (hv : ∀ j, W.pos j ≠ v) :
    ∀ w, w ≠ v → ∃ j, W.pos j = w := by
  intro w hw
  by_contra! hn
  let S : Finset V := {v,w}
  have ho (j) : W.pos j ∉ S := by simp [S,hv j,hn j]
  obtain ⟨j⟩ := ‹Nonempty J›
  have he := h S (by simp [S]) ⟨_,ho j⟩
  have hz : exits W S = 0 := by simp [exits,ho]
  have hv' := visits_two h hv
  have hw' := visits_two h hn
  have hcount : visits U v + visits U w + exits U S ≤ Fintype.card I := by
    have h₁ : visits U v + visits U w = ∑ i, if U.pos i ∈ S then 1 else 0 := by
      rw [← card_filter,← visits_sum]
      simp [S,Ne.symm hw]
    rw [h₁,← Equiv.sum_comp U.next (fun i => if U.pos i ∈ S then 1 else 0)]
    unfold exits
    rw [← sum_add_distrib]
    exact (sum_le_sum (g := fun _ => (1 : ℕ)) (fun i _ => by split_ifs <;> first | decide | tauto)).trans (by simp)
  omega

variable [Fintype V]

/-- A missing label has a visit between two other labels. -/
theorem access_of_missing [Nonempty J] [Nontrivial V] (h : Cuts U W)
    (hs : Fintype.card I ≤ 5) {v : V} (hv : ∀ j, W.pos j ≠ v) :
    ∃ i, U.pos i = v ∧ Access U W i := by
  have hn := only_missing h hs hv
  obtain ⟨w,hw⟩ := exists_ne v
  let S := ({v} : Finset V)ᶜ
  have he := h {v} (singleton_nonempty _) ⟨w,by simpa⟩
  have hf := h S ⟨w,by simpa [S]⟩ ⟨v,by simp [S]⟩
  have hz : exits W {v} = 0 := by simp [exits,hv]
  have hw' : exits W S = 0 := by simp [exits,S,hv]
  have hu : 2 ≤ (univ.filter fun i => U.pos i ∈ S).card :=
    le_trans (by omega) (exits_le U S)
  suffices hp : ∃ i, U.pos i = v ∧ U.pos (U.next i) ≠ v ∧ U.pos (U.next.symm i) ≠ v by
    obtain ⟨i,hi,hn₁,hn₂⟩ := hp
    exact ⟨i,hi,by rw [hi]; exact hn,hn _ hn₁,hn _ hn₂⟩
  by_contra! ha
  have hl : exits U {v} + exits U S + (univ.filter fun i => U.pos i ∈ S).card ≤
      Fintype.card I := by
    unfold exits
    rw [← Equiv.sum_comp U.next.symm (fun i => if U.pos i ∈ S ∧ U.pos (U.next i) ∉ S
      then 1 else 0), card_filter, ← sum_add_distrib, ← sum_add_distrib]
    simp only [Equiv.apply_symm_apply, S, mem_compl, mem_singleton, not_not]
    refine (sum_le_sum (g := fun _ => (1 : ℕ)) ?_).trans (by simp)
    intro i _
    specialize ha i
    split_ifs <;> first | decide | tauto
  omega

theorem access [Nonempty J] [Nontrivial V] (h : Cuts U W)
    (hs : Fintype.card I ≤ 5) (hU : Function.Surjective U.pos) :
    ∃ i, Access U W i := by
  by_cases hW : Function.Surjective W.pos
  · obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨i,_⟩ := hU v
    exact ⟨i,fun w _ => hW w,hW _,hW _⟩
  unfold Function.Surjective at hW
  push_neg at hW
  obtain ⟨v,hv⟩ := hW
  obtain ⟨i,_,hi⟩ := access_of_missing h hs hv
  exact ⟨i,hi⟩

theorem unique_position (hU : Function.Surjective U.pos) (hs : Fintype.card I ≤ 5)
    (ht : 3 ≤ Fintype.card V) : ∃ i, ∀ j, U.pos j = U.pos i → j = i := by
  suffices ∃ v, visits U v = 1 by
    obtain ⟨v,hv⟩ := this
    obtain ⟨i,rfl,hi⟩ := unique_of_one hv
    exact ⟨i,hi⟩
  by_contra! hn
  have hc : ∑ _ : V, 2 ≤ ∑ v : V, visits U v := by
    apply sum_le_sum
    intro v _
    have := visits_pos.mpr (hU v)
    have := hn v
    omega
  simp only [sum_const,smul_eq_mul,card_univ] at hc
  have := visits_le U univ
  omega

end
end RailBridge.CapWord
