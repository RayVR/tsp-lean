import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Two-factors in 4-regular bipartite multigraphs

Each 4-regular bipartite multigraph with 4 or more edges in each cut has a
2-factor after the removal of one vertex from each side.
Hall's theorem gives a bijection from the vertex slots to the edges.
An edge goes into the 2-factor if a left slot gets that edge.
-/

namespace CutParityLaw

open Finset

noncomputable section

private theorem filter_mem_card {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]
    (f : E → A) (n : ℕ) (hf : ∀ a, (univ.filter fun e => f e = a).card = n) (S : Finset A) :
    (univ.filter fun e => f e ∈ S).card = S.card * n := by
  calc
    (univ.filter fun e => f e ∈ S).card
        = ∑ e : E, if f e ∈ S then 1 else 0 := card_filter _ _
    _ = ∑ e : E, ∑ a ∈ S, if f e = a then 1 else 0 := by
          apply sum_congr rfl
          intro e _
          simp [sum_ite_eq']
    _ = ∑ a ∈ S, ∑ e : E, if f e = a then 1 else 0 := sum_comm
    _ = ∑ a ∈ S, (univ.filter fun e => f e = a).card := by
          apply sum_congr rfl
          intro a _
          rw [card_filter]
    _ = ∑ _a ∈ S, n := sum_congr rfl fun a _ => hf a
    _ = S.card * n := by simp

/-- Each 4-regular bipartite multigraph with 4 or more edges in each cut has a
2-factor without `r` and `u`. -/
theorem exists_factor_two {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y]
    (ends : E → X × Y)
    (hX : ∀ x, (univ.filter fun e => (ends e).1 = x).card = 4)
    (hY : ∀ y, (univ.filter fun e => (ends e).2 = y).card = 4)
    (hcut : ∀ f : X ⊕ Y → Bool, (∃ v w, f v ≠ f w) →
      4 ≤ (univ.filter fun e => f (.inl (ends e).1) ≠ f (.inr (ends e).2)).card)
    (r : X) (u : Y) :
    ∃ S : Finset E,
      (∀ x, (S.filter fun e => (ends e).1 = x).card = if x = r then 0 else 2) ∧
      (∀ y, (S.filter fun e => (ends e).2 = y).card = if y = u then 0 else 2) := by
  classical
  let cap : X ⊕ Y → ℕ
    | .inl x => if x = r then 0 else 2
    | .inr y => if y = u then 4 else 2
  let Slot := Σ v : X ⊕ Y, Fin (cap v)
  let adj (v : X ⊕ Y) (e : E) : Prop :=
    match v with
    | .inl x => (ends e).1 = x
    | .inr y => (ends e).2 = y
  let N : Slot → Finset E := fun s => univ.filter fun e => adj s.1 e
  have hall (A : Finset Slot) : A.card ≤ (A.biUnion N).card := by
    by_cases hA : A.Nonempty
    · let X' : Finset X := univ.filter fun x => ∃ s ∈ A, s.1 = .inl x
      let Y' : Finset Y := univ.filter fun y => ∃ s ∈ A, s.1 = .inr y
      have hrNotMem : r ∉ X' := by
        intro hr
        obtain ⟨_, s, _, hs⟩ := mem_filter.mp hr
        have hcap : cap s.1 = 0 := by simp [hs, cap]
        exact (hcap ▸ s.2).elim0
      have hAsub : A ⊆ univ.filter fun s : Slot =>
          match s.1 with
          | .inl x => x ∈ X'
          | .inr y => y ∈ Y' := by
        intro s hs
        simp only [mem_filter, mem_univ, true_and]
        cases hv : s.1 with
        | inl x => exact mem_filter.mpr ⟨mem_univ _, s, hs, hv⟩
        | inr y => exact mem_filter.mpr ⟨mem_univ _, s, hs, hv⟩
      have hSlotCover :
          (univ.filter fun s : Slot =>
            match s.1 with
            | .inl x => x ∈ X'
            | .inr y => y ∈ Y').card =
          (∑ x ∈ X', cap (.inl x)) + ∑ y ∈ Y', cap (.inr y) := by
        rw [card_filter]
        change (∑ s : Slot, if match s.1 with | .inl x => x ∈ X' | .inr y => y ∈ Y'
          then 1 else 0) = _
        rw [Fintype.sum_sigma, Fintype.sum_sum_type]
        congr 1
        · rw [← univ_inter X', ← sum_ite_mem univ X' (fun x => cap (.inl x))]
          apply sum_congr rfl
          intro x _
          by_cases hx : x ∈ X' <;> simp [hx]
        · rw [← univ_inter Y', ← sum_ite_mem univ Y' (fun y => cap (.inr y))]
          apply sum_congr rfl
          intro y _
          by_cases hy : y ∈ Y' <;> simp [hy]
      have hXsum : (∑ x ∈ X', cap (.inl x)) = X'.card * 2 := by
        calc
          (∑ x ∈ X', cap (.inl x)) = ∑ _x ∈ X', 2 := by
            apply sum_congr rfl
            intro x hx
            have hne : x ≠ r := fun h => hrNotMem (h ▸ hx)
            simp [cap, hne]
          _ = X'.card * 2 := by simp
      have hYsum : (∑ y ∈ Y', cap (.inr y)) ≤ Y'.card * 2 + 2 := by
        have hsplit : (∑ y ∈ Y', cap (.inr y)) =
            (∑ _y ∈ Y', 2) + ∑ y ∈ Y', if y = u then 2 else 0 := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro y _
          by_cases hy : y = u <;> simp [cap, hy]
        rw [hsplit]
        simp [sum_ite_eq']
        split <;> omega
      have hAcard : A.card ≤ X'.card * 2 + Y'.card * 2 + 2 := by
        have hle := card_le_card hAsub
        rw [hSlotCover, hXsum] at hle
        omega
      have hbiUnion : A.biUnion N =
          univ.filter fun e => (ends e).1 ∈ X' ∨ (ends e).2 ∈ Y' := by
        ext e
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, N, X', Y']
        constructor
        · rintro ⟨s, hs, hadj⟩
          cases hv : s.1 with
          | inl x =>
            rw [hv] at hadj
            exact Or.inl ⟨s, hs, by simpa [adj, hadj] using hv⟩
          | inr y =>
            rw [hv] at hadj
            exact Or.inr ⟨s, hs, by simpa [adj, hadj] using hv⟩
        · rintro (⟨s, hs, hv⟩ | ⟨s, hs, hv⟩)
          · exact ⟨s, hs, by simp [adj, hv]⟩
          · exact ⟨s, hs, by simp [adj, hv]⟩
      let f : X ⊕ Y → Bool
        | .inl x => decide (x ∈ X')
        | .inr y => decide (y ∈ Y')
      have hfNonconst : ∃ v w, f v ≠ f w := by
        obtain ⟨s, hs⟩ := hA
        refine ⟨s.1, .inl r, ?_⟩
        have hfr : f (.inl r) = false := by simp [f, hrNotMem]
        have hfs : f s.1 = true := by
          cases hv : s.1 with
          | inl x =>
            simp only [f, decide_eq_true_eq, X', mem_filter, mem_univ, true_and]
            exact ⟨s, hs, hv⟩
          | inr y =>
            simp only [f, decide_eq_true_eq, Y', mem_filter, mem_univ, true_and]
            exact ⟨s, hs, hv⟩
        rw [hfs, hfr]
        decide
      have hcutBound :
          4 ≤ (univ.filter fun e => f (.inl (ends e).1) ≠ f (.inr (ends e).2)).card :=
        hcut f hfNonconst
      have hdouble :
          2 * (A.biUnion N).card =
            (univ.filter fun e => (ends e).1 ∈ X').card +
            (univ.filter fun e => (ends e).2 ∈ Y').card +
            (univ.filter fun e => f (.inl (ends e).1) ≠ f (.inr (ends e).2)).card := by
        rw [hbiUnion, card_filter, card_filter, card_filter, card_filter,
          Nat.two_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        by_cases hx : (ends e).1 ∈ X' <;> by_cases hy : (ends e).2 ∈ Y' <;>
          simp [f, hx, hy]
      have hXedges : (univ.filter fun e => (ends e).1 ∈ X').card = X'.card * 4 :=
        filter_mem_card (fun e => (ends e).1) 4 hX X'
      have hYedges : (univ.filter fun e => (ends e).2 ∈ Y').card = Y'.card * 4 :=
        filter_mem_card (fun e => (ends e).2) 4 hY Y'
      omega
    · rw [not_nonempty_iff_eq_empty.mp hA]
      simp
  obtain ⟨g, hgInj, hgMem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have hcard : Fintype.card Slot = Fintype.card E := by
    have hEX : Fintype.card E = Fintype.card X * 4 := by
      simpa using filter_mem_card (fun e => (ends e).1) 4 hX univ
    have hEY : Fintype.card E = Fintype.card Y * 4 := by
      simpa using filter_mem_card (fun e => (ends e).2) 4 hY univ
    have hSlotX : (∑ x : X, cap (.inl x)) + 2 = Fintype.card X * 2 := by
      have hsplit : (∑ x : X, cap (.inl x)) + (∑ x : X, if x = r then 2 else 0) =
          ∑ _x : X, 2 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        by_cases hx : x = r <;> simp [cap, hx]
      simpa using hsplit
    have hSlotY : (∑ y : Y, cap (.inr y)) = Fintype.card Y * 2 + 2 := by
      have hsplit : (∑ y : Y, cap (.inr y)) =
          (∑ _y : Y, 2) + ∑ y : Y, if y = u then 2 else 0 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        by_cases hy : y = u <;> simp [cap, hy]
      simpa using hsplit
    have hSlotTotal : Fintype.card Slot =
        (∑ x : X, cap (.inl x)) + ∑ y : Y, cap (.inr y) := by
      simp [Slot, Fintype.card_sigma, Fintype.sum_sum_type]
    omega
  have hgBij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hgInj, hcard⟩
  let S : Finset E := (univ.filter fun s : Slot => s.1.isLeft).image g
  refine ⟨S, ?_, ?_⟩
  · intro x
    have hbij : (univ : Finset (Fin (cap (.inl x)))).card =
        (S.filter fun e => (ends e).1 = x).card := by
      refine Finset.card_bij (fun i _ => g ⟨.inl x, i⟩) ?_ ?_ ?_
      · intro i _
        have hadj : (ends (g ⟨.inl x, i⟩)).1 = x := by
          simpa [N, adj] using hgMem ⟨.inl x, i⟩
        refine mem_filter.mpr ⟨?_, hadj⟩
        exact mem_image.mpr ⟨⟨.inl x, i⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      · intro i₁ _ i₂ _ h
        have hs : (⟨.inl x, i₁⟩ : Slot) = ⟨.inl x, i₂⟩ := hgInj h
        exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
      · intro e he
        obtain ⟨heS, hex⟩ := mem_filter.mp he
        obtain ⟨s, hsL, rfl⟩ := mem_image.mp heS
        rcases s with ⟨x' | y', i⟩
        · have hadj : (ends (g ⟨.inl x', i⟩)).1 = x' := by
            simpa [N, adj] using hgMem ⟨.inl x', i⟩
          have hx' : x' = x := hadj.symm.trans hex
          subst hx'
          exact ⟨i, mem_univ i, rfl⟩
        · simp at hsL
    simpa [cap] using hbij.symm
  · intro y
    have hsplit :=
      filter_card_add_filter_neg_card_eq_card
        (s := univ.filter fun e => (ends e).2 = y) (p := fun e => e ∈ S)
    have hleftEq :
        ((univ.filter fun e => (ends e).2 = y).filter fun e => e ∈ S) =
          S.filter fun e => (ends e).2 = y := by
      ext e
      simp [and_comm]
    have hrightCard : (univ : Finset (Fin (cap (.inr y)))).card =
        ((univ.filter fun e => (ends e).2 = y).filter fun e => e ∉ S).card := by
      refine Finset.card_bij (fun i _ => g ⟨.inr y, i⟩) ?_ ?_ ?_
      · intro i _
        have hadj : (ends (g ⟨.inr y, i⟩)).2 = y := by
          simpa [N, adj] using hgMem ⟨.inr y, i⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hadj⟩, ?_⟩
        intro hmem
        obtain ⟨s, hsL, hgs⟩ := mem_image.mp hmem
        have hs : s = ⟨.inr y, i⟩ := hgInj hgs
        rw [hs] at hsL
        simp at hsL
      · intro i₁ _ i₂ _ h
        have hs : (⟨.inr y, i₁⟩ : Slot) = ⟨.inr y, i₂⟩ := hgInj h
        exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
      · intro e he
        obtain ⟨hey, hnotS⟩ := mem_filter.mp he
        have hey' : (ends e).2 = y := (mem_filter.mp hey).2
        obtain ⟨s, rfl⟩ := hgBij.2 e
        rcases s with ⟨x' | y', i⟩
        · exfalso
          apply hnotS
          exact mem_image.mpr ⟨⟨.inl x', i⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        · have hadj : (ends (g ⟨.inr y', i⟩)).2 = y' := by
            simpa [N, adj] using hgMem ⟨.inr y', i⟩
          have hy' : y' = y := hadj.symm.trans hey'
          subst hy'
          exact ⟨i, mem_univ i, rfl⟩
    have hsum : (S.filter fun e => (ends e).2 = y).card + cap (.inr y) = 4 := by
      have h1 : (S.filter fun e => (ends e).2 = y).card +
          ((univ.filter fun e => (ends e).2 = y).filter fun e => e ∉ S).card = 4 := by
        simpa only [hleftEq, hY y] using hsplit
      rw [← hrightCard, card_univ, Fintype.card_fin] at h1
      exact h1
    by_cases hy : y = u
    · simp only [cap, hy, ↓reduceIte] at hsum ⊢
      omega
    · simp only [cap, hy, ↓reduceIte] at hsum ⊢
      omega

#print axioms exists_factor_two

end

end CutParityLaw
