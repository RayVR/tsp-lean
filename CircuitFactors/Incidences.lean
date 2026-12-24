import CircuitFactors.Regions
import PairFrequencies

/-!
# Complementary factors with simultaneous pair frequencies
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

/-- The two factors separate each prescribed pair in at least two thirds of the rows.
This does not require a bipartition of the graph. -/
theorem frequent_pairs (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E,
      (∀ i v, (X i ∩ star g v).card = 2) ∧
      ∀ v, 2 * q ≤ ∑ i, if (X i ∩ M v).card = 1 then 1 else 0 := by
  obtain ⟨q,hq,D,hd,_,hp,_⟩ := rows_hit_pairs hg hl h6 hn hm ∅ (by simp)
  let B (i : Fin (3 * q)) := univ.filter fun v => Odd (D i ∩ M v).card
  have he (i) : EvenState g (D i) := by
    intro f
    simpa using hd i f
  have hmark (i : Fin (3 * q)) (v) (hv : v ∈ B i) :
      M v ⊆ star g v ∧ (M v).card = 2 ∧ (D i ∩ M v).card = 1 := by
    have hle := card_le_card (show D i ∩ M v ⊆ M v from inter_subset_right)
    rw [(hm v).2] at hle
    obtain ⟨k,hk⟩ := (mem_filter.mp hv).2
    exact ⟨(hm v).1,(hm v).2,by omega⟩
  choose X _ hv hx using fun i => balance_marked_row hl hg (he i) (hmark i)
  refine ⟨q,hq,X,hv,fun v => ?_⟩
  rw [Nat.mul_comm,← hp v]
  refine sum_le_sum fun i _ => ?_
  by_cases h : Odd (D i ∩ M v).card
  · rw [if_pos h,if_pos (hx i v (mem_filter.mpr ⟨mem_univ _,h⟩))]
  simp [h]

#print axioms frequent_pairs

omit [Fintype V] in
/-- A split pair and the opposite pair give the same test at a vertex. -/
theorem split_at_star (hg : Quartic g) {X : Finset E} {v : V} {S : Finset V}
    (hx : (X ∩ star g v).card = 2)
    (hm : M v ⊆ star g v ∧ (M v).card = 2)
    (h : (X ∩ M v).card = 1)
    (hS : (border g S ∩ star g v).card = 2)
    (hp : (M v ∩ (border g S ∩ star g v)).card ≠ 1) :
    (X ∩ (border g S ∩ star g v)).card = 1 := by
  let A := border g S ∩ star g v
  have hle : (M v ∩ A).card ≤ (M v).card := card_le_card inter_subset_left
  have ha : A.card = 2 := hS
  change (M v ∩ A).card ≠ 1 at hp
  by_cases hz : (M v ∩ A).card = 0
  · exact other_pair hm.1 inter_subset_right (disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp hz)) hm.2 hS (hg.degree v) hx h
  have hc := hm.2
  have h₁ : M v ∩ A = M v :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have h₂ : M v ∩ A = A :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  rw [h₁.symm.trans h₂] at h
  exact h

omit [Fintype V] in
/-- The cut meets each factor at a split contact. -/
theorem cut_meets_pair {X : Finset E} {v : V} {S : Finset V}
    (hS : (border g S ∩ star g v).card = 2)
    (hs : (X ∩ (border g S ∩ star g v)).card = 1) :
    (X ∩ border g S).Nonempty ∧ ((univ \ X) ∩ border g S).Nonempty := by
  let D := border g S ∩ star g v
  have h : (D \ X).card + (X ∩ D).card = D.card := by
    rw [inter_comm X D,card_sdiff_add_card_inter]
  rw [hs,hS] at h
  have hr : (X ∩ D).Nonempty := card_pos.mp (by rw [hs]; decide)
  have hb : (D \ X).Nonempty := card_pos.mp (by omega)
  refine ⟨hr.mono (inter_subset_inter (Subset.refl _) inter_subset_left),?_⟩
  obtain ⟨e,he⟩ := hb
  exact ⟨e,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩,
    (mem_inter.mp (mem_sdiff.mp he).1).1⟩⟩

omit [Fintype V] in
/-- A cut without an edge of one color cannot have a split contact. -/
theorem no_split_of_closed {X Y : Finset E} (hy : Y = X ∨ Y = univ \ X)
    {A : Finset V} (hd : Disjoint Y (border g A))
    {v : V} (hp : (border g A ∩ star g v).card = 2) :
    (X ∩ (border g A ∩ star g v)).card ≠ 1 := by
  intro h
  obtain ⟨hr,hb⟩ := cut_meets_pair hp h
  have : (Y ∩ border g A).Nonempty := by
    rcases hy with rfl|rfl
    · exact hr
    exact hb
  rw [disjoint_iff_inter_eq_empty.mp hd] at this
  exact not_nonempty_empty this

end
end RailBridge.Paired
