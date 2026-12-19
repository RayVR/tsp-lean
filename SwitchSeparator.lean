import SwitchNetwork

/-!
# Three mixed sites from three-connectivity

In a simple rail network without loops, `ThreeConnected` gives `Protected`.
If the two colors each have a flat site, the two flat sets are disjoint and have no rail between them.
If one color has no flat site, a site with that color has two rails of that color.
Those two rails go to two different other sites.
Thus all three sites are not flat.
-/

namespace CircuitSwitch

open Finset
open scoped Classical

private lemma flat_eq {x : Fin 4 → Bool} (h : Flat x) (k : Fin 4) : x k = x 0 := by
  fin_cases k <;> simp [← h.1, ← h.2.1, ← h.2.2]

private lemma const_flat {x : Fin 4 → Bool} {c : Bool} (h : ∀ k, x k = c) : Flat x :=
  ⟨by simp [h], by simp [h], by simp [h]⟩

private lemma even_other {x : Fin 4 → Bool} (he : Even (ones x)) (k : Fin 4) :
    ∃ m, m ≠ k ∧ x m = x k := by
  by_contra h
  push_neg at h
  rw [ones, Fin.sum_univ_four] at he
  have h0' := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp [SquareAxes.bit, Nat.even_iff, h0, h1, h2, h3] at he <;>
    fin_cases k <;> simp_all

variable {I E : Type} [Fintype I] [DecidableEq I] {r : I → Fin 4 → E}

omit [Fintype I] [DecidableEq I] in
private lemma active_color {g : E → Bool} (ha : ActiveCut r g) (c : Bool) :
    ∃ i k, g (r i k) = c := by
  obtain ⟨i, j, k, l, hne⟩ := ha
  by_cases h : g (r i k) = c
  · exact ⟨i, k, h⟩
  · refine ⟨j, l, ?_⟩
    cases c <;> cases h1 : g (r i k) <;> cases h2 : g (r j l) <;> simp_all

private lemma three_of_no_flat
    (ho : ∀ i k, ∃ j l, i ≠ j ∧ r i k = r j l)
    (hs : ∀ i j, i ≠ j → ∀ k l m n, r i k = r j l → r i m = r j n → k = m)
    {g : E → Bool} (he : ∀ i, Even (ones (g ∘ r i)))
    {c : Bool} (hcol : ∃ i k, g (r i k) = c)
    (hno : ∀ i, ¬∀ k, g (r i k) = c) :
    3 ≤ (univ.filter fun i => ¬Flat (g ∘ r i)).card := by
  have hmix : ∀ i k, g (r i k) = c → i ∈ univ.filter fun j => ¬Flat (g ∘ r j) := by
    intro i k hgk
    refine mem_filter.mpr ⟨mem_univ i, fun hfl => hno i fun m => ?_⟩
    exact (flat_eq hfl m).trans ((flat_eq hfl k).symm.trans hgk)
  obtain ⟨i₀, k₀, hk0⟩ := hcol
  obtain ⟨k₁, hk10, hgk1⟩ := even_other (he i₀) k₀
  have hk1 : g (r i₀ k₁) = c := hgk1.trans hk0
  obtain ⟨i₁, l₀, h01, hr0⟩ := ho i₀ k₀
  obtain ⟨i₂, l₁, h02, hr1⟩ := ho i₀ k₁
  have h12 : i₁ ≠ i₂ := by
    rintro rfl
    exact hk10 (hs i₀ i₁ h01 k₀ l₀ k₁ l₁ hr0 hr1).symm
  have hsub : ({i₀, i₁, i₂} : Finset I) ⊆ univ.filter fun i => ¬Flat (g ∘ r i) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hmix _ k₀ hk0
    · exact hmix _ l₀ (hr0 ▸ hk0)
    · exact hmix _ l₁ (hr1 ▸ hk1)
  have hcard : ({i₀, i₁, i₂} : Finset I).card = 3 := by
    simp [h01, h02, h12]
  exact hcard ▸ card_le_card hsub

/-- In a simple graph with three-vertex connectivity each active even cut splits three or more sites. -/
theorem ThreeConnected.protected_rails (hc : ThreeConnected r)
    (ho : ∀ i k, ∃ j l, i ≠ j ∧ r i k = r j l)
    (hs : ∀ i j, i ≠ j → ∀ k l m n, r i k = r j l → r i m = r j n → k = m) : Protected r := by
  intro g ha he
  let S : Bool → Finset I := fun c => univ.filter fun i => ∀ k, g (r i k) = c
  by_cases hsf : (S false).Nonempty
  · by_cases hst : (S true).Nonempty
    · have hdisj : Disjoint (S false) (S true) := by
        rw [disjoint_left]
        intro i hif hit
        have h1 := (mem_filter.mp hif).2 0
        have h2 := (mem_filter.mp hit).2 0
        simp [h1] at h2
      have hno : ∀ i ∈ S false, ∀ j ∈ S true, ∀ k l, r i k ≠ r j l := by
        intro i hi j hj k l heq
        have h1 := (mem_filter.mp hi).2 k
        have h2 := (mem_filter.mp hj).2 l
        rw [heq] at h1
        simp [h1] at h2
      have hcompl : (S false ∪ S true)ᶜ = univ.filter fun i => ¬Flat (g ∘ r i) := by
        ext i
        simp only [S, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or]
        constructor
        · rintro ⟨hf, ht⟩ hfl
          cases h0 : g (r i 0)
          · exact hf fun k => (flat_eq hfl k).trans h0
          · exact ht fun k => (flat_eq hfl k).trans h0
        · intro hnf
          exact ⟨fun h => hnf (const_flat h), fun h => hnf (const_flat h)⟩
      simpa [hcompl] using hc (S false) (S true) hsf hst hdisj hno
    · refine three_of_no_flat ho hs he (active_color ha true) fun i hi => hst ⟨i, ?_⟩
      exact mem_filter.mpr ⟨mem_univ i, hi⟩
  · refine three_of_no_flat ho hs he (active_color ha false) fun i hi => hsf ⟨i, ?_⟩
    exact mem_filter.mpr ⟨mem_univ i, hi⟩

#print axioms ThreeConnected.protected_rails

end CircuitSwitch
