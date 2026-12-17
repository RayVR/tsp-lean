import RankOneIdentity

namespace HalfCuts

open Finset

private def leftPart {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (S : Finset (A ⊕ B)) : Finset A :=
  univ.filter fun a => Sum.inl a ∈ S

private def rightPart {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B]
    (S : Finset (A ⊕ B)) : Finset B :=
  univ.filter fun b => Sum.inr b ∉ S

private theorem exists_orientation
    {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (S : Finset (A ⊕ B)) (hne : S.Nonempty) (hp : S ≠ univ) :
    ∃ T : Finset (A ⊕ B),
      (T = S ∨ T = Sᶜ) ∧
      (∃ a, Sum.inl a ∈ T) ∧ ∃ b, Sum.inr b ∉ T := by
  classical
  by_cases ha : ∃ a, Sum.inl a ∈ S
  · by_cases hb : ∃ b, Sum.inr b ∉ S
    · exact ⟨S, Or.inl rfl, ha, hb⟩
    · have hall : ∀ b, Sum.inr b ∈ S := by
        intro b
        simpa using not_exists.mp hb b
      have hmiss : ∃ x : A ⊕ B, x ∉ S := by
        by_contra hnone
        apply hp
        apply eq_univ_of_forall
        intro x
        by_contra hx
        exact hnone ⟨x, hx⟩
      rcases hmiss with ⟨x, hx⟩
      cases x with
      | inl a =>
          let b : B := Classical.choice inferInstance
          exact ⟨Sᶜ, Or.inr rfl, ⟨a, by simp [hx]⟩,
            ⟨b, by simp [hall b]⟩⟩
      | inr b => exact (hx (hall b)).elim
  · have hleft : ∀ a, Sum.inl a ∉ S := by
      intro a
      simpa using not_exists.mp ha a
    rcases hne with ⟨x, hx⟩
    cases x with
    | inl a => exact (hleft a hx).elim
    | inr b =>
        let a : A := Classical.choice inferInstance
        exact ⟨Sᶜ, Or.inr rfl, ⟨a, by simp [hleft a]⟩,
          ⟨b, by simp [hx]⟩⟩

private theorem across_leftPart
    {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (S : Finset (A ⊕ B)) (a d : A) :
    across S (.inl a) (.inl d) = across (leftPart S) a d := by
  simp only [across, leftPart, mem_filter, mem_univ, true_and]

private theorem across_rightPart
    {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B]
    (S : Finset (A ⊕ B)) (b d : B) :
    across S (.inr b) (.inr d) = across (rightPart S) b d := by
  simp only [across, rightPart, mem_filter, mem_univ, true_and]
  by_cases hb : Sum.inr b ∈ S <;> by_cases hd : Sum.inr d ∈ S <;> simp [hb, hd]

private theorem cross_row
    {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (S : Finset (A ⊕ B)) (a : A) (b : B) :
    (if a ∈ leftPart S then 1 else 0) +
        (if b ∈ rightPart S then 1 else 0) ≤
      across S (.inl a) (.inr b) + 1 ∧
    ((if a ∈ leftPart S then 1 else 0) +
        (if b ∈ rightPart S then 1 else 0)) % 2 =
      (across S (.inl a) (.inr b) + 1) % 2 := by
  by_cases ha : Sum.inl a ∈ S <;> by_cases hb : Sum.inr b ∈ S <;>
    simp [leftPart, rightPart, across, ha, hb]

theorem splice_splits
    {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (M : Multiset (Finset (A ⊕ B)))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) :
    ∃ (L : Multiset (Finset A)) (R : Multiset (Finset B)),
      (∀ S ∈ L, S.Nonempty) ∧
      (∀ S ∈ R, S.Nonempty) ∧
      L.card = M.card ∧ R.card = M.card ∧
      (∀ a d, lengthSum M (.inl a) (.inl d) = lengthSum L a d) ∧
      (∀ b d, lengthSum M (.inr b) (.inr d) = lengthSum R b d) ∧
      (∀ a b, depth L a + depth R b ≤
        lengthSum M (.inl a) (.inr b) + M.card) ∧
      ∀ a b, (depth L a + depth R b) % 2 =
        (lengthSum M (.inl a) (.inr b) + M.card) % 2 := by
  induction M using Multiset.induction_on with
  | empty =>
      exact ⟨0, 0, by simp [lengthSum, depth]⟩
  | cons S M ih =>
      have hS := hm S (Multiset.mem_cons_self S M)
      have hM : ∀ T ∈ M, T.Nonempty ∧ T ≠ univ := by
        intro T hT
        exact hm T (Multiset.mem_cons_of_mem hT)
      rcases ih hM with ⟨L, R, hLn, hRn, hLc, hRc, hL, hR, hle, hpar⟩
      rcases exists_orientation S hS.1 hS.2 with ⟨T, hTS, hTa, hTb⟩
      let P := leftPart T
      let Q := rightPart T
      have hPn : P.Nonempty := by
        rcases hTa with ⟨a, ha⟩
        exact ⟨a, by simp [P, leftPart, ha]⟩
      have hQn : Q.Nonempty := by
        rcases hTb with ⟨b, hb⟩
        exact ⟨b, by simp [Q, rightPart, hb]⟩
      have hacross (u v : A ⊕ B) : across S u v = across T u v := by
        rcases hTS with rfl | rfl
        · rfl
        · exact (across_compl S u v).symm
      refine ⟨P ::ₘ L, Q ::ₘ R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro U hU
        rcases Multiset.mem_cons.mp hU with rfl | hU
        · exact hPn
        · exact hLn U hU
      · intro U hU
        rcases Multiset.mem_cons.mp hU with rfl | hU
        · exact hQn
        · exact hRn U hU
      · simp only [Multiset.card_cons]
        omega
      · simp only [Multiset.card_cons]
        omega
      · intro a d
        rw [lengthSum_cons, lengthSum_cons, hL]
        rw [hacross, across_leftPart]
      · intro b d
        rw [lengthSum_cons, lengthSum_cons, hR]
        rw [hacross, across_rightPart]
      · intro a b
        have hr := cross_row T a b
        have hi := hle a b
        have hda : depth (P ::ₘ L) a =
            (if a ∈ P then 1 else 0) + depth L a := by
          simp [depth]
        have hdb : depth (Q ::ₘ R) b =
            (if b ∈ Q then 1 else 0) + depth R b := by
          simp [depth]
        rw [hda, hdb, lengthSum_cons, hacross, Multiset.card_cons]
        change (if a ∈ leftPart T then 1 else 0) + depth L a +
            ((if b ∈ rightPart T then 1 else 0) + depth R b) ≤ _
        omega
      · intro a b
        have hr := (cross_row T a b).2
        have hi := hpar a b
        have hda : depth (P ::ₘ L) a =
            (if a ∈ P then 1 else 0) + depth L a := by
          simp [depth]
        have hdb : depth (Q ::ₘ R) b =
            (if b ∈ Q then 1 else 0) + depth R b := by
          simp [depth]
        rw [hda, hdb, lengthSum_cons, hacross, Multiset.card_cons]
        change (((if a ∈ leftPart T then 1 else 0) + depth L a) +
            ((if b ∈ rightPart T then 1 else 0) + depth R b)) % 2 = _
        omega

#print axioms splice_splits

end HalfCuts
