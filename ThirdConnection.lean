import JointFee

/-!
# A low-cost connection after contraction of free edges

Each nontrivial cut that avoids the free edges has three or more edges.
The sum of the fiber cuts counts each edge between different classes two times.
The `RailBridge.joint_fee` theorem then gives a connected edge set with 2/3 of the total weight
or less.
-/

namespace RailBridge

open Finset

noncomputable section

private theorem connected_univ_of_cut3 {V E : Type} [Fintype E]
    (ends : E → V × V)
    (S : Finset E) (h3 : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      3 ≤ (univ.filter fun e => g (ends e).1 ≠ g (ends e).2).card) :
    Connected ends univ := by
  intro g hg i j
  by_contra hne
  have hcut := h3 g ⟨i, j, hne⟩ (fun e _ => hg e (mem_univ _))
  have hempty : (univ.filter fun e => g (ends e).1 ≠ g (ends e).2) = ∅ := by
    ext e
    simp [hg e (mem_univ e)]
  rw [hempty, card_empty] at hcut
  omega

private theorem sum_fiber_cuts {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → V × V) (f : V → V) :
    (∑ q ∈ univ.image f,
      (univ.filter fun e => decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q)).card) =
      2 * (univ.filter fun e => f (ends e).1 ≠ f (ends e).2).card := by
  let Q : Finset V := univ.image f
  have hinner (e : E) :
      (∑ q ∈ Q, if decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q) then (1 : ℕ) else 0) =
        if f (ends e).1 ≠ f (ends e).2 then 2 else 0 := by
    by_cases hne : f (ends e).1 ≠ f (ends e).2
    · rw [if_pos hne, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hpair :
          (Q.filter fun q => decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q)) =
            {f (ends e).1, f (ends e).2} := by
        ext q
        simp only [mem_filter, mem_insert, mem_singleton, ne_eq, decide_eq_decide]
        constructor
        · rintro ⟨_, h⟩
          by_cases h1 : f (ends e).1 = q
          · exact Or.inl h1.symm
          · by_cases h2 : f (ends e).2 = q
            · exact Or.inr h2.symm
            · exact (h (iff_of_false h1 h2)).elim
        · rintro (rfl | rfl)
          · exact ⟨mem_image_of_mem f (mem_univ _), fun h => hne (h.mp rfl).symm⟩
          · exact ⟨mem_image_of_mem f (mem_univ _), fun h => hne (h.mpr rfl)⟩
      rw [hpair, card_pair hne]
    · rw [if_neg hne]
      push_neg at hne
      simp [hne]
  calc
    (∑ q ∈ Q,
        (univ.filter fun e => decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q)).card)
      = ∑ q ∈ Q,
          ∑ e : E, if decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q) then 1 else 0 := by
        refine sum_congr rfl fun q _ => ?_
        rw [card_filter]
    _ = ∑ e : E,
          ∑ q ∈ Q, if decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q) then 1 else 0 :=
        sum_comm
    _ = ∑ e : E, if f (ends e).1 ≠ f (ends e).2 then 2 else 0 :=
        sum_congr rfl fun e _ => hinner e
    _ = 2 * (univ.filter fun e => f (ends e).1 ≠ f (ends e).2).card := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

private theorem partition_bound_cut3 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → V × V)
    (S : Finset E) (h3 : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      3 ≤ (univ.filter fun e => g (ends e).1 ≠ g (ends e).2).card)
    (P : Finset E) (f : V → V) (hf : ∀ e, e ∈ S ∨ e ∉ P → f (ends e).1 = f (ends e).2) :
    (((univ.image f).card - 1 : ℕ) : ℝ) ≤ ∑ _e ∈ P, (2 / 3 : ℝ) := by
  let Q : Finset V := univ.image f
  by_cases hQ : 2 ≤ Q.card
  · have hclass (q : V) (hq : q ∈ Q) :
        3 ≤ (univ.filter fun e => decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q)).card := by
      obtain ⟨i, _, hi⟩ := mem_image.mp hq
      obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := one_lt_card.mp (by omega : 1 < Q.card)
      have hother : ∃ q' ∈ Q, q' ≠ q := by
        by_cases h1 : q₁ = q
        · exact ⟨q₂, hq₂, fun h => hq₁₂ (h1.trans h.symm)⟩
        · exact ⟨q₁, hq₁, h1⟩
      obtain ⟨q', hq', hne⟩ := hother
      obtain ⟨j, _, hj⟩ := mem_image.mp hq'
      refine h3 (fun v => decide (f v = q)) ⟨i, j, ?_⟩ ?_
      · simp [hi, hj, hne]
      intro e he
      simp only [hf e (.inl he)]
    have hsum_nat :
        3 * Q.card ≤ 2 * (univ.filter fun e => f (ends e).1 ≠ f (ends e).2).card := by
      rw [← sum_fiber_cuts ends f]
      calc
        3 * Q.card = ∑ _q ∈ Q, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun q hq => hclass q hq
    have hsub : (univ.filter fun e => f (ends e).1 ≠ f (ends e).2) ⊆ P := by
      intro e he
      have hne : f (ends e).1 ≠ f (ends e).2 := (mem_filter.mp he).2
      exact Classical.byContradiction fun h => hne (hf e (Or.inr h))
    have hcard_le : (univ.filter fun e => f (ends e).1 ≠ f (ends e).2).card ≤ P.card :=
      card_le_card hsub
    have hnat : 3 * (Q.card - 1) ≤ 2 * P.card := by omega
    have hreal : (3 : ℝ) * (((Q.card - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) * (P.card : ℝ) := by
      exact_mod_cast hnat
    rw [sum_const, nsmul_eq_mul]
    linarith
  · have hzero : Q.card - 1 = 0 := by omega
    rw [hzero, Nat.cast_zero]
    exact sum_nonneg fun _ _ => by norm_num

/-- A connection of the free components costs at most two thirds of the total price. -/
theorem cheap_connection {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] (ends : E → V × V)
    (S : Finset E) (h3 : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      3 ≤ (univ.filter fun e => g (ends e).1 ≠ g (ends e).2).card)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ T : Finset E, Connected ends (S ∪ T) ∧ 3 * (∑ e ∈ T, w e) ≤ 2 * ∑ e, w e := by
  have hpb :
      PartitionBounds
        (fun _ : Unit => ends)
        (fun _ : Unit => S)
        (fun _ : Unit => (1 : ℝ))
        (fun _ : E => (2 / 3 : ℝ)) := by
    intro P g hg
    simpa using partition_bound_cut3 ends S h3 P (g ()) (hg ())
  obtain ⟨F, hconn, hcost⟩ :=
    joint_fee
      (ends := fun _ : Unit => ends)
      (S := fun _ : Unit => S)
      (p := fun _ : Unit => (1 : ℝ))
      (b := fun _ : E => (2 / 3 : ℝ))
      (fun _ => connected_univ_of_cut3 ends S h3)
      (fun _ => by norm_num)
      hpb
      w
      hw
  refine ⟨F (), ?_, ?_⟩
  · exact hconn ()
  · have hcost' : (∑ e ∈ F (), w e) ≤ (2 / 3 : ℝ) * ∑ e, w e := by
      simpa [mul_sum] using hcost
    linarith

#print axioms cheap_connection

end
end RailBridge
