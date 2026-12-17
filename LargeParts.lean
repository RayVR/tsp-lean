import PartitionClosure
import HalfRounding

open Finset CutObjectives FractionalCuts

namespace HalfCuts

private lemma two_away {K : Type} [Fintype K] [DecidableEq K]
    (hk : 3 ≤ Fintype.card K) (a : K) :
    ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  have hcard : 1 < (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hcard
  exact ⟨b, c, (Finset.mem_erase.mp hb).1, (Finset.mem_erase.mp hc).1, hbc⟩

private lemma mem_part_of_label_eq {V : Type} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (v : V) (a : {S // S ∈ P.parts})
    (h : label P v = a) : v ∈ (a : Finset V) := by
  have hv := Finpartition.mem_part P (Finset.mem_univ v)
  have hp : P.part v = (a : Finset V) := congrArg Subtype.val h
  rwa [hp] at hv

private lemma large_part_of_compatible {V : Type} [Fintype V] [DecidableEq V]
    (P Q : Finpartition (univ : Finset V))
    (hP : 3 ≤ P.parts.card) (hQ : 3 ≤ Q.parts.card)
    (hc : Compatible P Q) : ∃ S ∈ P.parts, large S := by
  obtain ⟨a, q, hc⟩ := hc
  refine ⟨a, a.property, ?_⟩
  constructor
  · obtain ⟨b, c, hb, hcq, hbc⟩ :=
      two_away (K := {S // S ∈ Q.parts}) (by simpa using hQ) q
    obtain ⟨u, hu⟩ := label_surjective Q b
    obtain ⟨v, hv⟩ := label_surjective Q c
    have hPu : label P u = a := by
      rcases hc u with h | h
      · exact h
      · exact (hb (hu.symm.trans h)).elim
    have hPv : label P v = a := by
      rcases hc v with h | h
      · exact h
      · exact (hcq (hv.symm.trans h)).elim
    rw [show 2 ≤ (a : Finset V).card ↔ 1 < (a : Finset V).card by omega]
    apply Finset.one_lt_card.mpr
    refine ⟨u, mem_part_of_label_eq P u a hPu,
      v, mem_part_of_label_eq P v a hPv, ?_⟩
    intro huv
    subst v
    exact hbc (hu.symm.trans hv)
  · obtain ⟨b, c, hb, hcP, hbc⟩ :=
      two_away (K := {S // S ∈ P.parts}) (by simpa using hP) a
    obtain ⟨u, hu⟩ := label_surjective P b
    obtain ⟨v, hv⟩ := label_surjective P c
    have huna : u ∉ (a : Finset V) := by
      intro hua
      have hpa : label P u = a := by
        apply Subtype.ext
        exact Finpartition.part_eq_of_mem P a.property hua
      exact hb (hu.symm.trans hpa)
    have hvna : v ∉ (a : Finset V) := by
      intro hva
      have hpa : label P v = a := by
        apply Subtype.ext
        exact Finpartition.part_eq_of_mem P a.property hva
      exact hcP (hv.symm.trans hpa)
    rw [show 2 ≤ (a : Finset V)ᶜ.card ↔ 1 < (a : Finset V)ᶜ.card by omega]
    apply Finset.one_lt_card.mpr
    refine ⟨u, Finset.mem_compl.mpr huna, v, Finset.mem_compl.mpr hvna, ?_⟩
    intro huv
    subst v
    exact hbc (hu.symm.trans hv)

private lemma part_proper {V : Type} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (hP : 3 ≤ P.parts.card)
    {S : Finset V} (hS : S ∈ P.parts) : S.Nonempty ∧ S ≠ univ := by
  constructor
  · exact Finpartition.nonempty_of_mem_parts P hS
  · intro hSu
    have hcard : 0 < (P.parts.erase S).card := by
      rw [Finset.card_erase_of_mem hS]
      omega
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hcard
    have hTparts := (Finset.mem_erase.mp hT).2
    have hTS := (Finset.mem_erase.mp hT).1
    have hd : Disjoint S T := P.disjoint hS hTparts hTS.symm
    obtain ⟨v, hv⟩ := Finpartition.nonempty_of_mem_parts P hTparts
    exact (Finset.disjoint_left.mp hd) (hSu.symm ▸ Finset.mem_univ v) hv

private lemma partition_gain {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hl : ∀ S : Finset V, large S → 8 / 3 ≤ cutWeight x S)
    (P : Finpartition (univ : Finset V)) (hP : 3 ≤ P.parts.card)
    (hex : ∃ S ∈ P.parts, large S) :
    2 * (P.parts.card : ℝ) + 2 / 3 ≤ ∑ S ∈ P.parts, cutWeight x S := by
  obtain ⟨S, hS, hlarge⟩ := hex
  have hbase : ∀ T ∈ P.parts, 2 ≤ cutWeight x T := by
    intro T hT
    have hp := part_proper P hP hT
    exact hx.subtour T hp.1 hp.2
  have herase : (P.parts.erase S).card = P.parts.card - 1 :=
    Finset.card_erase_of_mem hS
  have hrest :
      2 * ((P.parts.erase S).card : ℝ) ≤
        ∑ T ∈ P.parts.erase S, cutWeight x T := by
    calc
      2 * ((P.parts.erase S).card : ℝ) =
          ∑ T ∈ P.parts.erase S, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ T ∈ P.parts.erase S, cutWeight x T := by
        exact Finset.sum_le_sum fun T hT => hbase T (Finset.mem_of_mem_erase hT)
  have hsplit :
      (∑ T ∈ P.parts, cutWeight x T) =
        cutWeight x S + ∑ T ∈ P.parts.erase S, cutWeight x T := by
    rw [← Finset.add_sum_erase P.parts (fun T => cutWeight x T) hS]
  rw [hsplit]
  have hspecial := hl S hlarge
  have heraseR :
      ((P.parts.erase S).card : ℝ) = (P.parts.card : ℝ) - 1 := by
    rw [herase, Nat.cast_sub (by omega : 1 ≤ P.parts.card)]
    norm_num
  norm_num at hspecial ⊢
  linarith

private lemma objective_span {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (F : Finset (Finset V)) :
    objective (fun a b => (span F a b : ℝ)) x =
      ∑ S ∈ F, cutWeight x S := by
  have hf :
      (fun a b => (span F a b : ℝ)) =
        fun a b => ∑ S ∈ F, delta S a b := by
    funext a b
    unfold span
    push_cast
    apply Finset.sum_congr rfl
    intro S hS
    exact cast_across S a b
  rw [hf, CutObjectives.objective_sum]
  apply Finset.sum_congr rfl
  intro S hS
  exact CutObjectives.objective_delta hx.symm S

private lemma objective_step {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (P : Finpartition (univ : Finset V)) :
    objective (fun a b => (Domino.step (label P) a b : ℝ)) x =
      (1 / 2) * ∑ S ∈ P.parts, cutWeight x S := by
  have hf :
      (fun a b => (span P.parts a b : ℝ)) =
        fun a b => 2 * (Domino.step (label P) a b : ℝ) := by
    funext a b
    rw [span_parts]
    norm_num
  have hs := objective_span hx P.parts
  rw [hf, CutObjectives.objective_mul] at hs
  linarith

theorem large_parts {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hl : ∀ S : Finset V, large S → 8 / 3 ≤ cutWeight x S)
    (s : Finset (Finpartition (univ : Finset V))) (H : V → ℕ)
    (hn : ∀ P ∈ s, 3 ≤ P.parts.card)
    (hc : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Compatible P Q)
    (h3 : 3 ≤ s.card) :
    (cells s : ℝ) + 1 ≤ objective (rounded (changes s) H) x := by
  have hlarge (P : Finpartition (univ : Finset V)) (hP : P ∈ s) :
      ∃ S ∈ P.parts, large S := by
    have herase : 0 < (s.erase P).card := by
      rw [Finset.card_erase_of_mem hP]
      omega
    obtain ⟨Q, hQ⟩ := Finset.card_pos.mp herase
    have hQs := (Finset.mem_erase.mp hQ).2
    have hQP := (Finset.mem_erase.mp hQ).1
    exact large_part_of_compatible P Q (hn P hP) (hn Q hQs)
      (hc P hP Q hQs hQP.symm)
  have hstep (P : Finpartition (univ : Finset V)) (hP : P ∈ s) :
      (P.parts.card : ℝ) + 1 / 3 ≤
        objective (fun a b => (Domino.step (label P) a b : ℝ)) x := by
    have hgain := partition_gain hx hl P (hn P hP) (hlarge P hP)
    rw [objective_step hx P]
    norm_num at hgain ⊢
    linarith
  have hchanges :
      objective (fun a b => (changes s a b : ℝ)) x =
        ∑ P ∈ s, objective (fun a b => (Domino.step (label P) a b : ℝ)) x := by
    have hf :
        (fun a b => (changes s a b : ℝ)) =
          fun a b => ∑ P ∈ s, (Domino.step (label P) a b : ℝ) := by
      funext a b
      unfold changes
      push_cast
      rfl
    rw [hf, CutObjectives.objective_sum]
  have hsum :
      (cells s : ℝ) + (s.card : ℝ) / 3 ≤
        ∑ P ∈ s, objective (fun a b => (Domino.step (label P) a b : ℝ)) x := by
    calc
      (cells s : ℝ) + (s.card : ℝ) / 3 =
          ∑ P ∈ s, ((P.parts.card : ℝ) + 1 / 3) := by
        unfold cells
        push_cast
        simp [Finset.sum_add_distrib]
        ring
      _ ≤ ∑ P ∈ s,
          objective (fun a b => (Domino.step (label P) a b : ℝ)) x := by
        exact Finset.sum_le_sum fun P hP => hstep P hP
  have hmono :
      objective (fun a b => (changes s a b : ℝ)) x ≤
        objective (rounded (changes s) H) x := by
    unfold objective
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    apply mul_le_mul_of_nonneg_right _ (hx.nonneg a b)
    unfold rounded
    change (changes s a b : ℝ) ≤
      ((changes s a b + (changes s a b + H a + H b) % 2 : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right (changes s a b)
      ((changes s a b + H a + H b) % 2)
  rw [hchanges] at hmono
  have hs3 : (1 : ℝ) ≤ (s.card : ℝ) / 3 := by
    have hs3cast : (3 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast h3
    linarith
  linarith

end HalfCuts

#print axioms HalfCuts.large_parts
