import CrossJunction

/-!
# Perfect matching in each copy

Each cover of the double graph gives a perfect matching in each copy.
Each vertex different from port nine has one selected edge in the copy.
Port nine has at most two edges, and the even vertex count makes the degree one.
-/

namespace RailJunction

open Finset RailBridge

private theorem cross_inc_iff {b : Bool} {v : V} (hv : v ≠ 9) (l : Link) :
    ((cross l).1 = liftV b v ∨ (cross l).2 = liftV b v) ↔
      ∃ e, l = liftE b e ∧ ((ends e).1 = v ∨ (ends e).2 = v) := by
  rcases l with ⟨b', e⟩ | ⟨b', c⟩
  · simp only [cross, liftV, liftE]
    cases hg : isGate e
    · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, h1⟩ | ⟨rfl, h2⟩)
        · exact ⟨e, ⟨rfl, rfl⟩, Or.inl h1⟩
        · exact ⟨e, ⟨rfl, rfl⟩, Or.inr h2⟩
      · rintro ⟨e', h, h1 | h2⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact Or.inl ⟨rfl, h1⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact Or.inr ⟨rfl, h2⟩
    · simp only [↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, or_false]
      have he := gate_ends hg
      constructor
      · rintro ⟨rfl, h0⟩
        exact ⟨e, ⟨rfl, rfl⟩, Or.inl (by rw [he]; exact h0)⟩
      · rintro ⟨e', h, h1 | h2⟩
        · obtain ⟨rfl, rfl⟩ := h
          rw [he] at h1
          exact ⟨rfl, h1⟩
        · obtain ⟨rfl, rfl⟩ := h
          rw [he] at h2
          exact absurd h2.symm hv
  · simp only [cross, liftV, liftE, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, or_false,
      false_and, exists_false, iff_false]
    rintro ⟨_, h9⟩
    exact hv h9.symm

private theorem region_unique_ne_nine {A : Finset Link} (ha : Cover A) (b : Bool)
    {v : V} (hv : v ≠ 9) :
    ∃! e, e ∈ region A b ∧ ((ends e).1 = v ∨ (ends e).2 = v) := by
  obtain ⟨l, ⟨hlA, hlinc⟩, hlu⟩ := ha (liftV b v)
  obtain ⟨e, rfl, heinc⟩ := (cross_inc_iff hv l).mp hlinc
  refine ⟨e, ⟨mem_region.mpr hlA, heinc⟩, ?_⟩
  rintro e' ⟨he'A, he'inc⟩
  have hEq : liftE b e' = liftE b e :=
    hlu (liftE b e') ⟨mem_region.mp he'A, (cross_inc_iff hv (liftE b e')).mpr ⟨e', rfl, he'inc⟩⟩
  simpa [liftE] using hEq

private theorem sum_card_inc (B : Finset E) :
    (∑ v : V, (B.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card) = 2 * B.card := by
  simp only [card_filter]
  rw [sum_comm]
  have h2 (e : E) : (∑ v : V, if (ends e).1 = v ∨ (ends e).2 = v then 1 else 0) = 2 := by
    have hne : (ends e).1 ≠ (ends e).2 := loopless e
    have hsplit (v : V) :
        (if (ends e).1 = v ∨ (ends e).2 = v then (1 : ℕ) else 0) =
          (if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0) := by
      by_cases h1 : (ends e).1 = v
      · have h2' : (ends e).2 ≠ v := fun h2' => hne (h1.trans h2'.symm)
        simp [h1, h2']
      · by_cases h2' : (ends e).2 = v <;> simp [h1, h2']
    simp_rw [hsplit]
    rw [sum_add_distrib]
    simp
  simp [h2, mul_comm]

private theorem card_inc_nine_le_two {A : Finset Link} (ha : Cover A) (b : Bool) :
    ((region A b).filter fun e => (ends e).1 = 9 ∨ (ends e).2 = 9).card ≤ 2 := by
  set S := (region A b).filter fun e => (ends e).1 = 9 ∨ (ends e).2 = 9
  have hsplit : S.card = (S.filter fun e => isGate e = true).card +
      (S.filter fun e => ¬ isGate e = true).card :=
    (filter_card_add_filter_neg_card_eq_card (s := S) (p := fun e => isGate e = true)).symm
  have hg : (S.filter fun e => isGate e = true).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e₁ h₁ e₂ h₂
    simp only [mem_filter, S, mem_region] at h₁ h₂
    obtain ⟨l, _, hlu⟩ := ha (liftV b 0)
    have hl₁ : liftE b e₁ = l := hlu (liftE b e₁) ⟨h₁.1.1, by simp [cross, liftE, h₁.2]⟩
    have hl₂ : liftE b e₂ = l := hlu (liftE b e₂) ⟨h₂.1.1, by simp [cross, liftE, h₂.2]⟩
    have hEq : liftE b e₁ = liftE b e₂ := hl₁.trans hl₂.symm
    simpa [liftE] using hEq
  have hng : (S.filter fun e => ¬ isGate e = true).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e₁ h₁ e₂ h₂
    simp only [mem_filter, S, mem_region, Bool.not_eq_true] at h₁ h₂
    obtain ⟨l, _, hlu⟩ := ha (liftV b 9)
    have hl₁ : liftE b e₁ = l := by
      refine hlu (liftE b e₁) ⟨h₁.1.1, ?_⟩
      simp only [cross, liftE, h₁.2, Bool.false_eq_true, ↓reduceIte]
      rcases h₁.1.2 with h | h
      · exact Or.inl (congrArg (liftV b) h)
      · exact Or.inr (congrArg (liftV b) h)
    have hl₂ : liftE b e₂ = l := by
      refine hlu (liftE b e₂) ⟨h₂.1.1, ?_⟩
      simp only [cross, liftE, h₂.2, Bool.false_eq_true, ↓reduceIte]
      rcases h₂.1.2 with h | h
      · exact Or.inl (congrArg (liftV b) h)
      · exact Or.inr (congrArg (liftV b) h)
    have hEq : liftE b e₁ = liftE b e₂ := hl₁.trans hl₂.symm
    simpa [liftE] using hEq
  omega

theorem cover_perfect {A : Finset Link} (ha : Cover A) (b : Bool) :
    Perfect (region A b) := by
  intro v
  by_cases hv : v = 9
  · subst hv
    have hcard_ne (u : V) (hu : u ≠ 9) :
        ((region A b).filter fun e => (ends e).1 = u ∨ (ends e).2 = u).card = 1 := by
      obtain ⟨e, he, huniq⟩ := region_unique_ne_nine ha b hu
      have hset : ((region A b).filter fun e => (ends e).1 = u ∨ (ends e).2 = u) = {e} := by
        ext e'
        simp only [mem_filter, mem_singleton]
        exact ⟨huniq e', fun h => h ▸ he⟩
      rw [hset, card_singleton]
    have hsum := sum_card_inc (region A b)
    rw [← add_sum_erase univ _ (mem_univ (9 : V))] at hsum
    have herase : (∑ u ∈ univ.erase (9 : V),
        ((region A b).filter fun e => (ends e).1 = u ∨ (ends e).2 = u).card) = 23 := by
      rw [sum_congr rfl fun u hu => hcard_ne u (ne_of_mem_erase hu)]
      simp
    have hle := card_inc_nine_le_two ha b
    have h9 : ((region A b).filter fun e => (ends e).1 = 9 ∨ (ends e).2 = 9).card = 1 := by
      omega
    obtain ⟨e, hset⟩ := card_eq_one.mp h9
    refine ⟨e, ?_, ?_⟩
    · have hm : e ∈ ((region A b).filter fun e => (ends e).1 = 9 ∨ (ends e).2 = 9) := by
        rw [hset]; exact mem_singleton_self e
      exact mem_filter.mp hm
    · intro e' he'
      have hm : e' ∈ ((region A b).filter fun e => (ends e).1 = 9 ∨ (ends e).2 = 9) :=
        mem_filter.mpr he'
      rw [hset] at hm
      exact mem_singleton.mp hm
  · exact region_unique_ne_nine ha b hv

#print axioms cover_perfect

end RailJunction
