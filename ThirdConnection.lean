import JointFee

/-!
# A low-cost connection from weighted cuts

Each partition class receives a discount d. The edges share an extra capacity u.
The total discount plus twice the extra capacity cannot exceed two.
The partition inequality then holds for the initial capacity alone.
-/

namespace RailBridge

open Finset

noncomputable section

private theorem connected_univ_of_weighted_cut {V E : Type} [Fintype V] [Fintype E]
    (ends : E → V × V) (S : Finset E) (b : E → ℝ)
    (hcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      2 - 2 / (Fintype.card V : ℝ) ≤ ∑ e, if g (ends e).1 ≠ g (ends e).2 then b e else 0) :
    Connected ends univ := by
  intro g hg i j
  by_contra hne
  have hc := hcut g ⟨i, j, hne⟩ (fun e _ => hg e (mem_univ _))
  have hzero : (∑ e, if g (ends e).1 ≠ g (ends e).2 then b e else 0) = 0 :=
    sum_eq_zero fun e _ => by simp [hg e (mem_univ e)]
  have hn : (1 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr ⟨i,j,ne_of_apply_ne g hne⟩)
  have h : 2 / (Fintype.card V : ℝ) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

/-- Each edge with different endpoint labels contributes to two class cuts. -/
theorem sum_fiber_cuts_weighted {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → V × V) (b : E → ℝ) (f : V → V) :
    (∑ q ∈ univ.image f,
      ∑ e : E, if decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q) then b e else 0) =
      2 * ∑ e : E, if f (ends e).1 ≠ f (ends e).2 then b e else 0 := by
  let Q : Finset V := univ.image f
  have hinner (e : E) :
      (∑ q ∈ Q, if decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q) then b e else 0) =
        if f (ends e).1 ≠ f (ends e).2 then 2 * b e else 0 := by
    by_cases hne : f (ends e).1 ≠ f (ends e).2
    · rw [if_pos hne, ← sum_filter, sum_const, nsmul_eq_mul]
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
      rw [hpair, card_pair hne, Nat.cast_ofNat]
    · rw [if_neg hne]
      push_neg at hne
      simp [hne]
  calc
    (∑ q ∈ Q,
        ∑ e : E, if decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q) then b e else 0)
      = ∑ e : E,
          ∑ q ∈ Q, if decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q) then b e else 0 :=
        sum_comm
    _ = ∑ e : E, if f (ends e).1 ≠ f (ends e).2 then 2 * b e else 0 :=
        sum_congr rfl fun e _ => hinner e
    _ = 2 * ∑ e : E, if f (ends e).1 ≠ f (ends e).2 then b e else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        split_ifs <;> ring

#print axioms sum_fiber_cuts_weighted

private theorem partition_bound_weighted {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → V × V) (S : Finset E) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (u : E → ℝ) (hu : ∀ e, 0 ≤ u e) (d : ℝ) (hd : 0 ≤ d)
    (ht : d * Fintype.card V + 2 * ∑ e, u e ≤ 2)
    (hcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      2 - d ≤ ∑ e, if g (ends e).1 ≠ g (ends e).2 then b e + u e else 0)
    (P : Finset E) (f : V → V) (hf : ∀ e, e ∈ S ∨ e ∉ P → f (ends e).1 = f (ends e).2) :
    (((univ.image f).card - 1 : ℕ) : ℝ) ≤ ∑ e ∈ P, b e := by
  let Q : Finset V := univ.image f
  by_cases hQ : 2 ≤ Q.card
  · have hclass (q : V) (hq : q ∈ Q) :
        2 - d ≤ ∑ e : E,
          if decide (f (ends e).1 = q) ≠ decide (f (ends e).2 = q) then b e + u e else 0 := by
      obtain ⟨i, _, hi⟩ := mem_image.mp hq
      obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := one_lt_card.mp (by omega : 1 < Q.card)
      have hother : ∃ q' ∈ Q, q' ≠ q := by
        by_cases h1 : q₁ = q
        · exact ⟨q₂, hq₂, fun h => hq₁₂ (h1.trans h.symm)⟩
        · exact ⟨q₁, hq₁, h1⟩
      obtain ⟨q', hq', hne⟩ := hother
      obtain ⟨j, _, hj⟩ := mem_image.mp hq'
      refine hcut (fun v => decide (f v = q)) ⟨i, j, ?_⟩ ?_
      · simp [hi, hj, hne]
      intro e he
      simp only [hf e (.inl he)]
    have hsum :
        (2 - d) * (Q.card : ℝ) ≤ 2 * ∑ e : E, if f (ends e).1 ≠ f (ends e).2 then b e + u e else 0 := by
      rw [← sum_fiber_cuts_weighted ends (fun e => b e + u e) f]
      calc
        (2 - d) * (Q.card : ℝ) = ∑ _q ∈ Q, (2 - d) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun q hq => hclass q hq
    have hplus : (∑ e : E, if f (ends e).1 ≠ f (ends e).2 then b e + u e else 0) ≤
        (∑ e ∈ P, b e) + ∑ e, u e := by
      rw [← sum_filter]
      rw [sum_add_distrib]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hb e))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hu e))
      intro e he
      by_contra h
      exact (mem_filter.mp he).2 (hf e (Or.inr h))
    have hQN : (Q.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ Q)
    have hdisc := mul_le_mul_of_nonneg_left hQN hd
    change ((Q.card - 1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sub (by omega : 1 ≤ Q.card),Nat.cast_one]
    linarith
  · have hzero : Q.card - 1 = 0 := by omega
    rw [hzero, Nat.cast_zero]
    exact sum_nonneg fun e _ => hb e

/-- The cut estimate can use an extra capacity. Only the initial capacity pays for the connection. -/
theorem discounted_connection {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] (ends : E → V × V) (S : Finset E)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (u : E → ℝ) (hu : ∀ e, 0 ≤ u e) (d : ℝ) (hd : 0 ≤ d)
    (ht : d * Fintype.card V + 2 * ∑ e, u e ≤ 2)
    (hcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      2 - d ≤ ∑ e, if g (ends e).1 ≠ g (ends e).2 then b e + u e else 0)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ T : Finset E, Connected ends (S ∪ T) ∧
      (∑ e ∈ T, w e) ≤ ∑ e, b e * w e := by
  have hs : d ≤ 2 / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    linarith [show 0 ≤ ∑ e, u e from sum_nonneg fun e _ => hu e]
  have hpb :
      PartitionBounds
        (fun _ : Unit => ends)
        (fun _ : Unit => S)
        (fun _ : Unit => (1 : ℝ))
        b := by
    intro P g hg
    simpa using partition_bound_weighted ends S b hb u hu d hd ht hcut P (g ()) (hg ())
  obtain ⟨F, hconn, hcost⟩ :=
    joint_fee
      (ends := fun _ : Unit => ends)
      (S := fun _ : Unit => S)
      (p := fun _ : Unit => (1 : ℝ))
      (b := b)
      (fun _ => connected_univ_of_weighted_cut ends S (fun e => b e + u e)
        (fun g hg hgS => (sub_le_sub_left hs _).trans (hcut g hg hgS)))
      (fun _ => by norm_num)
      hpb
      w
      hw
  exact ⟨F (), hconn (), by simpa using hcost⟩

/-- A connection of the free components has a total weight of `∑ e, b e * w e` or less. -/
theorem weighted_connection {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] (ends : E → V × V) (S : Finset E)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (hcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      2 - 2 / (Fintype.card V : ℝ) ≤ ∑ e, if g (ends e).1 ≠ g (ends e).2 then b e else 0)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ T : Finset E, Connected ends (S ∪ T) ∧
      (∑ e ∈ T, w e) ≤ ∑ e, b e * w e := by
  refine discounted_connection ends S b hb (fun _ => 0) (fun _ => le_rfl)
    (2 / Fintype.card V) (by positivity) ?_ ?_ w hw
  · rw [div_mul_cancel₀ _ ((Nat.cast_pos.mpr Fintype.card_pos).ne' : (Fintype.card V : ℝ) ≠ 0)]
    simp
  · simpa using hcut

/-- A connection of the free components has `(2 − 2/n) / k` of the total weight or less. -/
theorem cheap_connection {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] (ends : E → V × V)
    (k : ℕ) (hk : 1 ≤ k) (S : Finset E)
    (hcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      k ≤ (univ.filter fun e => g (ends e).1 ≠ g (ends e).2).card)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ T : Finset E, Connected ends (S ∪ T) ∧
      (∑ e ∈ T, w e) ≤ (2 - 2 / (Fintype.card V : ℝ)) / (k : ℝ) * ∑ e, w e := by
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  have hpos : 0 ≤ 2 - 2 / (Fintype.card V : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hwcut : ∀ g : V → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ S, g (ends e).1 = g (ends e).2) →
      2 - 2 / (Fintype.card V : ℝ) ≤ ∑ e, if g (ends e).1 ≠ g (ends e).2 then (2 - 2 / (Fintype.card V : ℝ)) / (k : ℝ) else 0 := by
    intro g hne hS
    have hc : (k : ℝ) ≤ ((univ.filter fun e => g (ends e).1 ≠ g (ends e).2).card : ℝ) :=
      Nat.cast_le.mpr (hcut g hne hS)
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ hk']
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hc hpos
  obtain ⟨T, hconn, hcost⟩ :=
    weighted_connection ends S (fun _ => (2 - 2 / (Fintype.card V : ℝ)) / (k : ℝ)) (fun _ => by positivity) hwcut w hw
  exact ⟨T, hconn, by simpa [mul_sum] using hcost⟩

#print axioms discounted_connection
#print axioms weighted_connection
#print axioms cheap_connection

end
end RailBridge
