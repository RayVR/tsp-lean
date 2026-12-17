import OddConditioning
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
This module gives the PSD theorem on an invariant subspace for a matching functional of order `d`.
-/

namespace MatchingInvariant

open Finset

section Helpers

variable {I : Type*} [DecidableEq I]

@[simp] private lemma covered_empty : OddConditioning.covered (∅ : Finset (I × I)) = ∅ := by
  simp [OddConditioning.covered]

private lemma covered_insert (u v : I) (S : Finset (I × I)) :
    OddConditioning.covered (insert (u, v) S) = insert u (insert v (OddConditioning.covered S)) := by
  ext x
  simp [OddConditioning.covered]
  tauto

private lemma covered_subset {S T : Finset (I × I)} (h : S ⊆ T) :
    OddConditioning.covered S ⊆ OddConditioning.covered T :=
  union_subset_union (image_subset_image h) (image_subset_image h)

private lemma mem_covered {u : I} {S : Finset (I × I)} :
    u ∈ OddConditioning.covered S ↔ ∃ w, (u, w) ∈ S ∨ (w, u) ∈ S := by
  simp only [OddConditioning.covered, mem_union, mem_image, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact ⟨b, Or.inl hab⟩
    · exact ⟨a, Or.inr hab⟩
  · rintro ⟨w, h | h⟩
    · exact Or.inl ⟨u, w, h, rfl⟩
    · exact Or.inr ⟨w, u, h, rfl⟩

private lemma covered_card_le (S : Finset (I × I)) :
    (OddConditioning.covered S).card ≤ 2 * S.card := by
  have h1 : (OddConditioning.covered S).card ≤
      (S.image Prod.fst).card + (S.image Prod.snd).card := card_union_le _ _
  have h2 : (S.image Prod.fst).card ≤ S.card := card_image_le
  have h3 : (S.image Prod.snd).card ≤ S.card := card_image_le
  omega

omit [DecidableEq I] in
private lemma isMatching_subset {S T : Finset (I × I)} (hST : S ⊆ T)
    (hT : OddConditioning.IsMatching T) : OddConditioning.IsMatching S :=
  ⟨fun p hp => hT.1 p (hST hp), fun p hp q hq => hT.2 p (hST hp) q (hST hq)⟩

private lemma isMatching_insert_diag (u : I) (S : Finset (I × I)) :
    ¬ OddConditioning.IsMatching (insert (u, u) S) := fun h =>
  h.1 (u, u) (mem_insert_self _ _) rfl

private lemma isMatching_insert_swap_imp (u v : I) (S : Finset (I × I))
    (h : OddConditioning.IsMatching (insert (u, v) S)) :
    OddConditioning.IsMatching (insert (v, u) S) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hpS
    · exact Ne.symm (h.1 (u, v) (mem_insert_self _ _))
    · exact h.1 p (mem_insert_of_mem hpS)
  · intro p hp q hq hsh
    rcases mem_insert.mp hp with rfl | hpS <;> rcases mem_insert.mp hq with rfl | hqS
    · exact Or.inl rfl
    · have hsh' : u = q.1 ∨ u = q.2 ∨ v = q.1 ∨ v = q.2 := by
        rcases hsh with h1 | h1 | h1 | h1 <;> [exact Or.inr (Or.inr (Or.inl h1));
          exact Or.inr (Or.inr (Or.inr h1)); exact Or.inl h1; exact Or.inr (Or.inl h1)]
      have hsame := h.2 (u, v) (mem_insert_self _ _) q (mem_insert_of_mem hqS) hsh'
      rcases q with ⟨a, b⟩
      rcases hsame with h1 | h1 <;> simp only [Prod.mk.injEq] at h1
      · exact Or.inr (by simp [h1.1, h1.2])
      · exact Or.inl (by simp [h1.1, h1.2])
    · have hsh' : p.1 = u ∨ p.1 = v ∨ p.2 = u ∨ p.2 = v := by
        rcases hsh with h1 | h1 | h1 | h1 <;> [exact Or.inr (Or.inl h1);
          exact Or.inl h1; exact Or.inr (Or.inr (Or.inr h1)); exact Or.inr (Or.inr (Or.inl h1))]
      have hsame := h.2 p (mem_insert_of_mem hpS) (u, v) (mem_insert_self _ _) hsh'
      rcases p with ⟨a, b⟩
      rcases hsame with h1 | h1 <;> simp only [Prod.mk.injEq] at h1
      · exact Or.inr (by simp [h1.1, h1.2])
      · exact Or.inl (by simp [h1.1, h1.2])
    · exact h.2 p (mem_insert_of_mem hpS) q (mem_insert_of_mem hqS) hsh

private lemma not_isMatching_insert_free_covered {S : Finset (I × I)}
    {u v : I} (hu : u ∉ OddConditioning.covered S) (hv : v ∈ OddConditioning.covered S) :
    ¬ OddConditioning.IsMatching (insert (u, v) S) := by
  intro hM
  obtain ⟨w, hw | hw⟩ := mem_covered.mp hv
  · have hsame := hM.2 (u, v) (mem_insert_self _ _) (v, w) (mem_insert_of_mem hw)
      (Or.inr (Or.inr (Or.inl rfl)))
    rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
    · exact hu (h.1 ▸ hv)
    · exact hu (h.1 ▸ mem_covered.mpr ⟨v, Or.inr hw⟩)
  · have hsame := hM.2 (u, v) (mem_insert_self _ _) (w, v) (mem_insert_of_mem hw)
      (Or.inr (Or.inr (Or.inr rfl)))
    rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
    · exact hu (h.1 ▸ mem_covered.mpr ⟨v, Or.inl hw⟩)
    · exact hu (h.1 ▸ hv)

private lemma mem_or_swap_of_isMatching_insert_left {Q : Finset (I × I)} {u v : I}
    (hM : OddConditioning.IsMatching (insert (u, v) Q))
    (hu : u ∈ OddConditioning.covered Q) :
    (u, v) ∈ Q ∨ (v, u) ∈ Q := by
  have huv : u ≠ v := hM.1 (u, v) (mem_insert_self _ _)
  obtain ⟨w, hw | hw⟩ := mem_covered.mp hu
  · have hsame := hM.2 (u, v) (mem_insert_self _ _) (u, w) (mem_insert_of_mem hw) (Or.inl rfl)
    rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
    · exact Or.inl (h.2 ▸ hw)
    · exact absurd h.2.symm huv
  · have hsame := hM.2 (u, v) (mem_insert_self _ _) (w, u) (mem_insert_of_mem hw)
      (Or.inr (Or.inl rfl))
    rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
    · exact absurd h.2.symm huv
    · exact Or.inr (h.2 ▸ hw)

private lemma mem_or_swap_of_isMatching_insert_covered {Q : Finset (I × I)} {u v : I}
    (hM : OddConditioning.IsMatching (insert (u, v) Q))
    (hcov : u ∈ OddConditioning.covered Q ∨ v ∈ OddConditioning.covered Q) :
    (u, v) ∈ Q ∨ (v, u) ∈ Q := by
  rcases hcov with hu | hv
  · exact mem_or_swap_of_isMatching_insert_left hM hu
  · rcases mem_or_swap_of_isMatching_insert_left (isMatching_insert_swap_imp u v Q hM) hv with
      h | h
    · exact Or.inr h
    · exact Or.inl h

private lemma image_prodCongr_eq_self (σ : Equiv.Perm I) (Q : Finset (I × I))
    (hfix : ∀ x ∈ OddConditioning.covered Q, σ x = x) :
    Q.image (σ.prodCongr σ) = Q := by
  ext ⟨a, b⟩
  simp only [mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hEq⟩
    have h1 : σ x = x := hfix x (mem_covered.mpr ⟨y, Or.inl hxy⟩)
    have h2 : σ y = y := hfix y (mem_covered.mpr ⟨x, Or.inr hxy⟩)
    simp only [Equiv.prodCongr_apply, Prod.map_apply, h1, h2] at hEq
    exact hEq ▸ hxy
  · intro hab
    have h1 : σ a = a := hfix a (mem_covered.mpr ⟨b, Or.inl hab⟩)
    have h2 : σ b = b := hfix b (mem_covered.mpr ⟨a, Or.inr hab⟩)
    exact ⟨(a, b), hab, by simp [Equiv.prodCongr_apply, Prod.map_apply, h1, h2]⟩

private lemma image_swap_insert_free (Q : Finset (I × I)) {u v w : I}
    (huv : u ≠ v) (huw : u ≠ w)
    (hv : v ∉ OddConditioning.covered Q) (hw : w ∉ OddConditioning.covered Q) :
    (insert (u, v) Q).image ((Equiv.swap v w).prodCongr (Equiv.swap v w)) =
      insert (u, w) Q := by
  have hfix : ∀ x ∈ OddConditioning.covered Q, Equiv.swap v w x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ hx)) (fun h => hw (h ▸ hx))
  rw [image_insert, image_prodCongr_eq_self (Equiv.swap v w) Q hfix]
  have hsu : Equiv.swap v w u = u := Equiv.swap_apply_of_ne_of_ne huv huw
  have hsv : Equiv.swap v w v = w := Equiv.swap_apply_left v w
  simp [Equiv.prodCongr_apply, Prod.map_apply, hsu, hsv]

end Helpers

section InvariantPSD

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma zero_union_of_zero
    {k : ℕ} {m : Finset (I × I) → ℝ}
    (hnon : ∀ P, 0 ≤ m P)
    (hrow : ∀ P, P.card < k → ∀ u, ∑ v : I, m (insert (u, v) P) = m P)
    {P W : Finset (I × I)}
    (hcardW : P.card + W.card ≤ k)
    (hmP : m P = 0) :
    m (P ∪ W) = 0 := by
  induction W using Finset.induction_on with
  | empty =>
    simpa using hmP
  | @insert e W₀ he ih =>
    have hlt : P.card + W₀.card < k := by
      rw [card_insert_of_not_mem he] at hcardW
      omega
    have hm0 : m (P ∪ W₀) = 0 := ih (le_of_lt hlt)
    rcases e with ⟨u, v⟩
    have hcardPW : (P ∪ W₀).card < k := lt_of_le_of_lt (card_union_le P W₀) hlt
    have hsum : ∑ w : I, m (insert (u, w) (P ∪ W₀)) = 0 := by
      rw [hrow (P ∪ W₀) hcardPW u, hm0]
    have hv : m (insert (u, v) (P ∪ W₀)) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun w _ => hnon _).mp hsum v (mem_univ v)
    simpa [union_insert] using hv

private lemma proportional_of_covered
    {k d : ℕ} (hcard : Fintype.card I = 2 * k + 1) (hdk : 4 * d ≤ k)
    {m : Finset (I × I) → ℝ}
    (hzero : ∀ P, ¬ OddConditioning.IsMatching P → m P = 0)
    (hsym : ∀ P u v, m (insert (u, v) P) = m (insert (v, u) P))
    (hrow : ∀ P, P.card < k → ∀ u, ∑ v : I, m (insert (u, v) P) = m P)
    (hperm : ∀ σ : Equiv.Perm I, ∀ P, m (P.image (σ.prodCongr σ)) = m P)
    {T : Type} [Fintype T] (S : T → Finset (I × I)) (y : T → ℝ)
    (hS : ∀ i, (S i).card ≤ d)
    {A : Finset I}
    (hinv : ∀ σ : Equiv.Perm I, (∀ a ∈ A, σ a = a) → ∀ U : Finset (I × I),
      (∑ i, y i * m (U.image (σ.prodCongr σ) ∪ S i)) = ∑ i, y i * m (U ∪ S i))
    {P : Finset (I × I)} (hP : P.card ≤ 2 * d) (hAP : A ⊆ OddConditioning.covered P) :
    ∀ U : Finset (I × I), U.card ≤ d →
      m P * (∑ i, y i * m ((P ∪ U) ∪ S i)) =
        (∑ i, y i * m (P ∪ S i)) * m (P ∪ U) := by
  let B : Finset (I × I) → ℝ := fun R => ∑ i, y i * m (R ∪ S i)
  have hB_zero : ∀ R : Finset (I × I), ¬ OddConditioning.IsMatching R → B R = 0 := by
    intro R hR
    refine sum_eq_zero fun i _ => ?_
    have hnot : ¬ OddConditioning.IsMatching (R ∪ S i) :=
      fun h => hR (isMatching_subset subset_union_left h)
    rw [hzero (R ∪ S i) hnot, mul_zero]
  have hB_sym : ∀ R u v, B (insert (u, v) R) = B (insert (v, u) R) := by
    intro R u v
    refine sum_congr rfl fun i _ => ?_
    rw [insert_union, insert_union, hsym (R ∪ S i) u v]
  have hB_row : ∀ R : Finset (I × I), R.card + d < k → ∀ u,
      ∑ w : I, B (insert (u, w) R) = B R := by
    intro R hR u
    calc
      ∑ w : I, B (insert (u, w) R)
          = ∑ w : I, ∑ i, y i * m (insert (u, w) (R ∪ S i)) := by
              refine sum_congr rfl fun w _ => sum_congr rfl fun i _ => ?_
              rw [insert_union]
      _ = ∑ i, ∑ w : I, y i * m (insert (u, w) (R ∪ S i)) := sum_comm
      _ = ∑ i, y i * ∑ w : I, m (insert (u, w) (R ∪ S i)) := by
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]
      _ = ∑ i, y i * m (R ∪ S i) := by
              refine sum_congr rfl fun i _ => ?_
              have hlt : (R ∪ S i).card < k := by
                have h1 := card_union_le R (S i)
                have h2 := hS i
                omega
              rw [hrow (R ∪ S i) hlt u]
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    simp only [union_empty]
    exact mul_comm _ _
  | @insert e U₀ he ih =>
    intro hU
    have hU₀ : U₀.card < d := by
      rw [card_insert_of_not_mem he] at hU
      omega
    have hIH : m P * B (P ∪ U₀) = B P * m (P ∪ U₀) := ih (le_of_lt hU₀)
    rcases e with ⟨u, v⟩
    set Q : Finset (I × I) := P ∪ U₀
    change m P * B (P ∪ insert (u, v) U₀) = B P * m (P ∪ insert (u, v) U₀)
    rw [union_insert]
    change m P * B (insert (u, v) Q) = B P * m (insert (u, v) Q)
    by_cases hM : OddConditioning.IsMatching (insert (u, v) Q)
    · by_cases hcov : u ∈ OddConditioning.covered Q ∨ v ∈ OddConditioning.covered Q
      · rcases mem_or_swap_of_isMatching_insert_covered hM hcov with hmem | hmem
        · rw [insert_eq_of_mem hmem]
          exact hIH
        · rw [hB_sym Q u v, hsym Q u v, insert_eq_of_mem hmem]
          exact hIH
      · push_neg at hcov
        rcases hcov with ⟨hu, hv⟩
        have huv : u ≠ v := hM.1 (u, v) (mem_insert_self _ _)
        have hQcard : Q.card + d < k := by
          have h1 : Q.card ≤ P.card + U₀.card := card_union_le P U₀
          omega
        have hQlt : Q.card < k := by omega
        have hAQ : A ⊆ OddConditioning.covered Q :=
          hAP.trans (covered_subset subset_union_left)
        let F : Finset I := (insert u (OddConditioning.covered Q))ᶜ
        have hF_card_pos : 0 < F.card := by
          rw [card_compl, card_insert_of_not_mem hu, hcard]
          have hcov_le := covered_card_le Q
          omega
        have hF_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hF_card_pos)
        have hnotF : ∀ w : I, w ∉ F → ¬ OddConditioning.IsMatching (insert (u, w) Q) := by
          intro w hw
          by_cases hwu : w = u
          · subst hwu
            exact isMatching_insert_diag w Q
          · have hw_cov : w ∈ OddConditioning.covered Q := by
              by_contra hnot
              exact hw (mem_compl.mpr (by simp [mem_insert, hwu, hnot]))
            exact not_isMatching_insert_free_covered hu hw_cov
        have hsym_m : ∀ w ∈ F, m (insert (u, w) Q) = m (insert (u, v) Q) := by
          intro w hw
          have hw' : w ≠ u ∧ w ∉ OddConditioning.covered Q := by
            simpa [F, mem_compl, mem_insert] using hw
          rw [← image_swap_insert_free Q huv (Ne.symm hw'.1) hv hw'.2]
          exact hperm (Equiv.swap v w) (insert (u, v) Q)
        have hsym_B : ∀ w ∈ F, B (insert (u, w) Q) = B (insert (u, v) Q) := by
          intro w hw
          have hw' : w ≠ u ∧ w ∉ OddConditioning.covered Q := by
            simpa [F, mem_compl, mem_insert] using hw
          have hfixA : ∀ a ∈ A, Equiv.swap v w a = a := fun a ha =>
            Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ hAQ ha)) (fun h => hw'.2 (h ▸ hAQ ha))
          dsimp only [B]
          rw [← image_swap_insert_free Q huv (Ne.symm hw'.1) hv hw'.2]
          exact hinv (Equiv.swap v w) hfixA (insert (u, v) Q)
        have hmQ : m Q = (F.card : ℝ) * m (insert (u, v) Q) := by
          rw [← hrow Q hQlt u]
          rw [← sum_subset (subset_univ F) (fun w _ hw => hzero _ (hnotF w hw))]
          rw [sum_congr rfl hsym_m, sum_const, nsmul_eq_mul]
        have hBQ : B Q = (F.card : ℝ) * B (insert (u, v) Q) := by
          rw [← hB_row Q hQcard u]
          rw [← sum_subset (subset_univ F) (fun w _ hw => hB_zero _ (hnotF w hw))]
          rw [sum_congr rfl hsym_B, sum_const, nsmul_eq_mul]
        apply mul_left_cancel₀ hF_ne
        calc
          (F.card : ℝ) * (m P * B (insert (u, v) Q))
              = m P * ((F.card : ℝ) * B (insert (u, v) Q)) := by ring
          _ = m P * B Q := by rw [← hBQ]
          _ = B P * m Q := hIH
          _ = B P * ((F.card : ℝ) * m (insert (u, v) Q)) := by rw [hmQ]
          _ = (F.card : ℝ) * (B P * m (insert (u, v) Q)) := by ring
    · rw [hB_zero _ hM, hzero _ hM, mul_zero, mul_zero]

private lemma quad_nonneg_of_covered
    {k d : ℕ} (hcard : Fintype.card I = 2 * k + 1) (hdk : 4 * d ≤ k)
    {m : Finset (I × I) → ℝ}
    (hnon : ∀ P, 0 ≤ m P)
    (hzero : ∀ P, ¬ OddConditioning.IsMatching P → m P = 0)
    (hsym : ∀ P u v, m (insert (u, v) P) = m (insert (v, u) P))
    (hrow : ∀ P, P.card < k → ∀ u, ∑ v : I, m (insert (u, v) P) = m P)
    (hperm : ∀ σ : Equiv.Perm I, ∀ P, m (P.image (σ.prodCongr σ)) = m P)
    {T : Type} [Fintype T] (S : T → Finset (I × I)) (y : T → ℝ)
    (hS : ∀ i, (S i).card ≤ d)
    {A : Finset I}
    (hinv : ∀ σ : Equiv.Perm I, (∀ a ∈ A, σ a = a) → ∀ U : Finset (I × I),
      (∑ i, y i * m (U.image (σ.prodCongr σ) ∪ S i)) = ∑ i, y i * m (U ∪ S i))
    {P : Finset (I × I)} (hP : P.card ≤ 2 * d) (hAP : A ⊆ OddConditioning.covered P) :
    0 ≤ ∑ i : T, ∑ j : T, y i * y j * m (P ∪ (S i ∪ S j)) := by
  by_cases hmP0 : m P = 0
  · have hterm : ∀ i j : T, y i * y j * m (P ∪ (S i ∪ S j)) = 0 := by
      intro i j
      have hcardW : P.card + (S i ∪ S j).card ≤ k := by
        have h1 := card_union_le (S i) (S j)
        have h2 := hS i
        have h3 := hS j
        omega
      rw [zero_union_of_zero hnon hrow hcardW hmP0, mul_zero]
    simp [hterm]
  · have hmP_pos : 0 < m P := lt_of_le_of_ne (hnon P) (Ne.symm hmP0)
    let B : Finset (I × I) → ℝ := fun R => ∑ i, y i * m (R ∪ S i)
    have hprop : ∀ i : T, m P * B (P ∪ S i) = B P * m (P ∪ S i) := fun i =>
      proportional_of_covered hcard hdk hzero hsym hrow hperm S y hS hinv hP hAP (S i) (hS i)
    have hprod :
        m P * (∑ i : T, ∑ j : T, y i * y j * m (P ∪ (S i ∪ S j))) = B P * B P := by
      calc
        m P * (∑ i : T, ∑ j : T, y i * y j * m (P ∪ (S i ∪ S j)))
            = ∑ i : T, m P * (∑ j : T, y i * y j * m (P ∪ (S i ∪ S j))) := mul_sum _ _ _
        _ = ∑ i : T, y i * (m P * B (P ∪ S i)) := by
              refine sum_congr rfl fun i _ => ?_
              have hinner :
                  (∑ j : T, y i * y j * m (P ∪ (S i ∪ S j))) = y i * B (P ∪ S i) := by
                rw [mul_sum]
                refine sum_congr rfl fun j _ => ?_
                rw [union_assoc, mul_assoc]
              rw [hinner]
              ring
        _ = ∑ i : T, y i * (B P * m (P ∪ S i)) := by
              refine sum_congr rfl fun i _ => ?_
              rw [hprop i]
        _ = B P * (∑ i : T, y i * m (P ∪ S i)) := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ => ?_
              ring
        _ = B P * B P := rfl
    have hnonneg_prod : 0 ≤ m P * (∑ i : T, ∑ j : T, y i * y j * m (P ∪ (S i ∪ S j))) := by
      rw [hprod]
      exact mul_self_nonneg (B P)
    exact nonneg_of_mul_nonneg_right hnonneg_prod hmP_pos

private lemma quad_nonneg_of_remaining
    {k d : ℕ} (hcard : Fintype.card I = 2 * k + 1) (hdk : 4 * d ≤ k)
    {m : Finset (I × I) → ℝ}
    (hnon : ∀ P, 0 ≤ m P)
    (hzero : ∀ P, ¬ OddConditioning.IsMatching P → m P = 0)
    (hsym : ∀ P u v, m (insert (u, v) P) = m (insert (v, u) P))
    (hrow : ∀ P, P.card < k → ∀ u, ∑ v : I, m (insert (u, v) P) = m P)
    (hperm : ∀ σ : Equiv.Perm I, ∀ P, m (P.image (σ.prodCongr σ)) = m P)
    {T : Type} [Fintype T] (S : T → Finset (I × I)) (y : T → ℝ)
    (hS : ∀ i, (S i).card ≤ d)
    {A : Finset I}
    (hinv : ∀ σ : Equiv.Perm I, (∀ a ∈ A, σ a = a) → ∀ U : Finset (I × I),
      (∑ i, y i * m (U.image (σ.prodCongr σ) ∪ S i)) = ∑ i, y i * m (U ∪ S i)) :
    ∀ n : ℕ, ∀ P : Finset (I × I),
      (A \ OddConditioning.covered P).card ≤ n →
      P.card + (A \ OddConditioning.covered P).card ≤ 2 * d →
      0 ≤ ∑ i : T, ∑ j : T, y i * y j * m (P ∪ (S i ∪ S j)) := by
  intro n
  induction n with
  | zero =>
    intro P hdiff hbound
    have hzero_diff : (A \ OddConditioning.covered P).card = 0 := Nat.eq_zero_of_le_zero hdiff
    have hAP : A ⊆ OddConditioning.covered P :=
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero_diff)
    exact quad_nonneg_of_covered hcard hdk hnon hzero hsym hrow hperm S y hS hinv
      (by omega) hAP
  | succ n ih =>
    intro P hdiff hbound
    by_cases hempty : (A \ OddConditioning.covered P).card = 0
    · exact ih P (by omega) hbound
    · have hpos : 0 < (A \ OddConditioning.covered P).card := Nat.pos_of_ne_zero hempty
      obtain ⟨a, ha⟩ := card_pos.mp hpos
      have hsplit :
          (∑ i : T, ∑ j : T, y i * y j * m (P ∪ (S i ∪ S j))) =
            ∑ v : I, ∑ i : T, ∑ j : T, y i * y j * m (insert (a, v) P ∪ (S i ∪ S j)) := by
        calc
          (∑ i : T, ∑ j : T, y i * y j * m (P ∪ (S i ∪ S j)))
              = ∑ i : T, ∑ j : T, y i * y j *
                  (∑ v : I, m (insert (a, v) (P ∪ (S i ∪ S j)))) := by
                    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
                    have hlt : (P ∪ (S i ∪ S j)).card < k := by
                      have h1 := card_union_le P (S i ∪ S j)
                      have h2 := card_union_le (S i) (S j)
                      have h3 := hS i
                      have h4 := hS j
                      omega
                    rw [hrow (P ∪ (S i ∪ S j)) hlt a]
          _ = ∑ i : T, ∑ j : T, ∑ v : I,
                y i * y j * m (insert (a, v) P ∪ (S i ∪ S j)) := by
                  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
                  rw [mul_sum]
                  refine sum_congr rfl fun v _ => ?_
                  rw [insert_union]
          _ = ∑ i : T, ∑ v : I, ∑ j : T,
                y i * y j * m (insert (a, v) P ∪ (S i ∪ S j)) := by
                  refine sum_congr rfl fun i _ => sum_comm
          _ = ∑ v : I, ∑ i : T, ∑ j : T,
                y i * y j * m (insert (a, v) P ∪ (S i ∪ S j)) := sum_comm
      rw [hsplit]
      refine sum_nonneg fun v _ => ?_
      have hsub : A \ OddConditioning.covered (insert (a, v) P) ⊆
          (A \ OddConditioning.covered P).erase a := by
        intro x hx
        rw [mem_sdiff] at hx
        refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨hx.1, fun h => hx.2 (covered_subset (subset_insert _ _) h)⟩⟩
        intro hxa
        subst hxa
        exact hx.2 (by rw [covered_insert]; exact mem_insert_self _ _)
      have hcard_next : (A \ OddConditioning.covered (insert (a, v) P)).card ≤
          (A \ OddConditioning.covered P).card - 1 := by
        calc
          (A \ OddConditioning.covered (insert (a, v) P)).card
              ≤ ((A \ OddConditioning.covered P).erase a).card := card_le_card hsub
          _ = (A \ OddConditioning.covered P).card - 1 := card_erase_of_mem ha
      have hcard_ins : (insert (a, v) P).card ≤ P.card + 1 := card_insert_le _ _
      exact ih (insert (a, v) P) (by omega) (by omega)

/-- A matching functional is PSD on each invariant vector for a vertex set of size at most `2 * d`. -/
theorem invariant_psd
    {k d : ℕ} (hcard : Fintype.card I = 2 * k + 1) (hdk : 4 * d ≤ k)
    {m : Finset (I × I) → ℝ}
    (hnon : ∀ P, 0 ≤ m P)
    (hzero : ∀ P, ¬ OddConditioning.IsMatching P → m P = 0)
    (hsym : ∀ P u v, m (insert (u, v) P) = m (insert (v, u) P))
    (hrow : ∀ P, P.card < k → ∀ u, ∑ v : I, m (insert (u, v) P) = m P)
    (hperm : ∀ σ : Equiv.Perm I, ∀ P, m (P.image (σ.prodCongr σ)) = m P) :
    ∀ (T : Type) [Fintype T] (S : T → Finset (I × I)) (y : T → ℝ),
      (∀ i, (S i).card ≤ d) →
      ∀ (A : Finset I), A.card ≤ 2 * d →
      (∀ σ : Equiv.Perm I, (∀ a ∈ A, σ a = a) → ∀ U : Finset (I × I),
        (∑ i, y i * m (U.image (σ.prodCongr σ) ∪ S i)) = ∑ i, y i * m (U ∪ S i)) →
      0 ≤ ∑ i, ∑ j, y i * y j * m (S i ∪ S j) := by
  intro T _ S y hS A hA hinv
  have h := quad_nonneg_of_remaining hcard hdk hnon hzero hsym hrow hperm S y hS hinv
    A.card ∅ (by simp) (by simpa using hA)
  simpa only [empty_union] using h

#print axioms invariant_psd

end InvariantPSD

end MatchingInvariant
