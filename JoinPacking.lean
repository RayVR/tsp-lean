import JoinTours
import Mathlib.Combinatorics.Hall.Finite

/-!
# Integral gluing at two or four contacts

Hall's theorem pairs the two lists without a change in the number of copies.
-/

namespace RailBridge.Join

open Finset TSPRealTours

noncomputable section

variable {I J V W : Type} [Fintype I] [Fintype J] {n : ℕ}
  {E : I → Type} {F : J → Type} [∀ i, Fintype (E i)] [∀ j, Fintype (F j)]
  {e : ∀ i, E i → V × V} {d : ∀ j, F j → W × W} {a : Fin n → V} {b : Fin n → W}

open Classical in
theorem pairing_iff (hn : n = 2 ∨ n = 4)
    (hl : ∀ i, Attached (e i) a) (hr : ∀ j, Attached (d j) b)
    (hc : Fintype.card I = Fintype.card J) :
    (∃ σ : I ≃ J, ∀ i, Connected (edges (e i) a (d (σ i)) b) univ) ↔
    ∀ s, (univ.filter fun i => Obstructs (e i) a s).card +
      (univ.filter fun j => Obstructs (d j) b s).card ≤ Fintype.card I := by
  classical
  let P i j := Connected (edges (e i) a (d j) b) univ
  have hb (i j) : ¬ P i j ↔ ∃ s, Obstructs (e i) a s ∧ Obstructs (d j) b s := by
    unfold P
    rw [connected_iff (by omega) (hl i) (hr j)]
    push_neg
    rfl
  constructor
  · rintro ⟨σ, hσ⟩ s
    have hsub :
        (univ.filter fun i => Obstructs (e i) a s).image σ ⊆
          (univ.filter fun j => Obstructs (d j) b s)ᶜ := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_compl.mpr fun h => (hb i _).mpr ⟨s, (mem_filter.mp hi).2, (mem_filter.mp h).2⟩
        (hσ i)
    rw [hc, ← card_image_of_injective _ σ.injective]
    exact (Nat.add_le_add_right (card_le_card hsub) _).trans_eq (card_compl_add_card _)
  intro hm
  let N := fun i => univ.filter (P i)
  have hall (S : Finset I) : S.card ≤ (S.biUnion N).card := by
    by_cases hs : S.Nonempty
    · by_cases ht : (S.biUnion N)ᶜ.Nonempty
      · obtain ⟨i, hi⟩ := hs
        obtain ⟨j, hj⟩ := ht
        have hpair (x) (hx : x ∈ S) (y) (hy : y ∈ (S.biUnion N)ᶜ) :
            ∃ s, Obstructs (e x) a s ∧ Obstructs (d y) b s := by
          refine (hb x y).mp fun h => mem_compl.mp hy ?_
          exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, h⟩⟩
        obtain ⟨s, h₁, h₂⟩ := hpair i hi j hj
        have hl' : S ⊆ univ.filter fun x => Obstructs (e x) a s := by
          intro x hx
          obtain ⟨t, ht, hu⟩ := hpair x hx j hj
          exact mem_filter.mpr ⟨mem_univ _, (unique_obstruction hn (hr j) t s hu h₂) ▸ ht⟩
        have hr' : (S.biUnion N)ᶜ ⊆ univ.filter fun y => Obstructs (d y) b s := by
          intro y hy
          obtain ⟨t, ht, hu⟩ := hpair i hi y hy
          exact mem_filter.mpr ⟨mem_univ _, (unique_obstruction hn (hl i) t s ht h₁) ▸ hu⟩
        have hu := (Nat.add_le_add (card_le_card hl') (card_le_card hr')).trans (hm s)
        have he := card_compl_add_card (S.biUnion N)
        omega
      · have he := card_compl_add_card (S.biUnion N)
        rw [not_nonempty_iff_eq_empty.mp ht, card_empty, zero_add] at he
        rw [he, ← hc]
        exact card_le_univ S
    · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f, hf, hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hc⟩),
    fun i => (mem_filter.mp (hN i)).2⟩

#print axioms pairing_iff

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

open Classical in
theorem paired_tours (hn : n = 2 ∨ n = 4)
    (hl : ∀ i, Attached (e i) a) (hr : ∀ j, Attached (d j) b)
    (hc : Fintype.card I = Fintype.card J)
    (hm : ∀ s, (univ.filter fun i => Obstructs (e i) a s).card +
      (univ.filter fun j => Obstructs (d j) b s).card ≤ Fintype.card I)
    (r : V ⊕ W) :
    ∃ (σ : I ≃ J) (l : I → List (V ⊕ W)),
      (∀ i, Connected (edges (e i) a (d (σ i)) b) univ) ∧
      (∀ i, IsTour r (l i)) ∧
      ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ x y, c x y = c y x) →
        (∀ x, c x x = 0) → (∀ x y z, c x z ≤ c x y + c y z) →
        (∑ i, pathCost c r (l i) r) ≤
        (∑ i, ∑ x, c (.inl (e i x).1) (.inl (e i x).2)) +
        (∑ j, ∑ y, c (.inr (d j y).1) (.inr (d j y).2)) +
        Fintype.card I * ∑ k, c (.inl (a k)) (.inr (b k)) := by
  obtain ⟨σ, hσ⟩ := (pairing_iff hn hl hr hc).mpr hm
  choose l ht hcost using fun i => joint_tour (by omega : 0 < n) hl hr r i (σ i) (hσ i)
  refine ⟨σ, l, hσ, ht, ?_⟩
  intro c hs hz htri
  have h := sum_le_sum (s := univ) fun i _ => hcost i c hs hz htri
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← add_assoc] at h
  have he := Equiv.sum_comp σ (fun j => ∑ y, c (.inr (d j y).1) (.inr (d j y).2))
  rw [he] at h
  exact h

#print axioms paired_tours

end
end RailBridge.Join
