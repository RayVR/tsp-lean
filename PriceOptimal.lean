import RowPrices

/-!
# A tour that attains the parity bound

A nearest sign vector makes the zero assignment optimal.
The tour order for this assignment uses one shortcut for each nonzero sign.
-/

namespace XorTour
open XorExpansion TripleMetric TSPRealTours Finset TourDecomposition SelectedCutTours
open scoped Classical
noncomputable section

variable {n : ℕ} (P : Ports n) (b : Eqn n → Bool)

private theorem price_bypass (i : Eqn n) :
    price P b (bypass i).1 (bypass i).2 ≤ 33 := by
  have hs : unit shortcut (bypass i).1 (bypass i).2 :=
    Or.inr (.inl ⟨rfl,rfl,i,(false,false),label (some 2),rfl,rfl⟩)
  unfold price charge
  rw [if_pos hs]
  split_ifs <;> decide

private theorem price_sum {a : City (Node n)} {l : List (City (Node n))} (ht : IsTour a l)
    (hs : ∀ u v, (u,v) ∈ arcs a l a →
      unit (Arc P b) u v ∨ ∃ i, b i = true ∧ (u,v) = bypass i) :
    pathCost (fun u v => (price P b u v:ℝ)) a l a ≤
      32 * (Fintype.card (City (Node n)) : ℝ) + ((univ.filter fun i => b i = true).card:ℝ) := by
  let E := (arcs a l a).toFinset
  let T := univ.filter fun i => b i = true
  obtain ⟨σ,hσ,_⟩ := exists_perm_of_isTour a l ht
  have he : E.card ≤ Fintype.card (City (Node n)) := by
    rw [← card_univ]
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    rintro ⟨u,v⟩ h ⟨u',v'⟩ h' h₁
    change u = u' at h₁
    subst u'
    have h₂ := (hσ u v).mp (List.mem_toFinset.mp h)
    have h₃ := (hσ u v').mp (List.mem_toFinset.mp h')
    exact Prod.ext rfl (h₂.symm.trans h₃)
  have hw (e : City (Node n) × City (Node n)) (h : e ∈ E) :
      (price P b e.1 e.2:ℝ) ≤ 32 + if e ∈ T.image bypass then 1 else 0 := by
    rcases hs e.1 e.2 (List.mem_toFinset.mp h) with hu|⟨i,hi,hb⟩
    · have hch : charge P b e.1 e.2 = 0 := by rw [charge,if_pos hu]
      rw [price,hch]
      split_ifs <;> norm_num
    · change e = bypass i at hb
      rw [if_pos (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hb.symm⟩),hb]
      exact_mod_cast price_bypass P b i
  rw [← sum_arcs_eq_pathCost _ _ _ ht]
  apply (sum_le_sum hw).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,mul_comm]
  have hT : (E.filter fun e => e ∈ T.image bypass).card ≤ T.card :=
    (card_le_card fun _ h => (mem_filter.mp h).2).trans card_image_le
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by norm_num)) (by exact_mod_cast hT)

variable [NeZero n]

/-- A fixed order attains the exact cost for each start city. -/
theorem price_optimal
    (hmin : ∀ ω, (univ.filter fun i => b i = true).card ≤
      (univ.filter fun i => parity P ω i ≠ b i).card) (a : City (Node n)) :
    let c := fun u v => (price P b u v : ℝ)
    let C := 32 * (Fintype.card (City (Node n)) : ℝ) + ((univ.filter fun i => b i = true).card:ℝ)
    ∃ l, IsTour a l ∧ pathCost c a l a = C ∧
      (∀ u v, (u,v) ∈ arcs a l a ↔
        OrderedCycle.next (OrderedCycle.tripleKey (key P (fun _ => false) (fun _ => false))) u v) ∧
      ∀ a' l', IsTour a' l' → C ≤ pathCost c a' l' a' := by
  intro c C
  obtain ⟨l,ht,hn,hs⟩ := exists_zero_tour P b a
  have hlo (a' l') (ht' : IsTour a' l') : C ≤ pathCost c a' l' a' := by
    obtain ⟨ω,h⟩ := lower_price P b ht'
    exact le_trans (add_le_add le_rfl (Nat.cast_le.mpr (hmin ω))) h
  exact ⟨l,ht,le_antisymm (price_sum P b ht hs) (hlo _ _ ht),hn,hlo⟩

#print axioms price_optimal
end
end XorTour
