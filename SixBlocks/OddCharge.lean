import SixBlocks.Chips

/-!
# A charge for each independent odd set

An odd set contains an isolated chip or both types of chip at one city.
In the first case the chip pays. In the second case the city pays.
-/

namespace RailBridge.SixBlock
open Finset Paired PairRank
open Uniform hiding tip
noncomputable section

open Chip

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {x : E → Bool}
    {F : Finset (Finset (Chip V E))} {a : Finset (Chip V E)} {v : V} {e : E}

open scoped Classical

def mixedCities (S : Finset V) (a : Finset (Chip V E)) :=
  S.filter fun v => (∃ b, seat v b ∈ a) ∧ (∃ e, tip v e ∈ a)

def mixedSets (S : Finset V) (F : Finset (Finset (Chip V E))) :=
  F.filter fun a => (mixedCities S a).Nonempty

def alone (F : Finset (Finset (Chip V E))) (t : Chip V E) :=
  ∀ y ∈ F.biUnion id, ¬adjacent t y

/-- Relative to one unit for each chip, an isolated chip gains one.
An uncovered chip loses one. Double all units for the cut count. -/
def charge (F : Finset (Finset (Chip V E))) (t : Chip V E) : ℤ :=
  if t ∈ F.biUnion id then (if alone F t then 2 else 0) else -2

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem Islands.same_set {s : Finset (Chip V E)} (h : Islands adjacent s F)
    (ha : a ∈ F) {b} (hb : b ∈ F) {t z} (ht : t ∈ a) (hz : z ∈ b)
    (had : adjacent t z) : a = b :=
  Classical.byContradiction fun hne => (h.apart _ ha _ hb hne _ ht _ hz).2 had

private theorem paired_tips (h : Islands adjacent (board g S x) F)
    (ha : a ∈ F) (hm : ¬(mixedCities S a).Nonempty) :
    ∃ t ∈ a, alone F t := by
  by_contra! hn
  have hh (t) (ht : t ∈ a) : ∃ y ∈ a, adjacent t y := by
    have hna := hn t ht
    unfold alone at hna
    push_neg at hna
    obtain ⟨y,hy,he⟩ := hna
    obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hy
    exact ⟨y,h.same_set ha hb ht hb' he ▸ hb',he⟩
  have hs (v : V) (i : Bool) : seat v i ∉ a := by
    intro hi
    obtain ⟨z,hz,had⟩ := hh _ hi
    cases z with
    | seat => exact had
    | tip w e =>
      have : v = w := had
      subst w
      exact hm ⟨v,mem_filter.mpr ⟨seat_mem.mp (h.sub a ha hi),⟨i,hi⟩,e,hz⟩⟩
  let I := univ.filter fun e => ∃ v, tip v e ∈ a
  let P (e : E) : Finset (Chip V E) := {tip (g e).1 e,tip (g e).2 e}
  have hp (e) (he : e ∈ I) : P e ⊆ a ∧ (P e).card = 2 := by
    obtain ⟨v,hv⟩ := (mem_filter.mp he).2
    obtain ⟨z,hz,had⟩ := hh _ hv
    cases z with
    | seat w i => exact (hs _ _ hz).elim
    | tip w j =>
      obtain ⟨hne,rfl⟩ := show v ≠ w ∧ e = j from had
      have h₁ := star_ends.mp (tip_mem.mp (h.sub a ha hv)).2.1
      have h₂ := star_ends.mp (tip_mem.mp (h.sub a ha hz)).2.1
      refine ⟨?_,by simp [P,h₁.1]⟩
      rcases h₁.2 with h₁|h₁ <;> rcases h₂.2 with h₂|h₂
      · exact (hne (h₁.symm.trans h₂)).elim
      · simp [P,h₁,h₂,Finset.insert_subset_iff,hv,hz]
      · simp [P,h₁,h₂,Finset.insert_subset_iff,hv,hz]
      exact (hne (h₁.symm.trans h₂)).elim
  have hu : a = I.biUnion P := by
    refine Subset.antisymm ?_ (biUnion_subset.mpr fun e he => (hp _ he).1)
    intro y ht
    cases y with
    | seat v i => exact (hs v i ht).elim
    | tip v e =>
      refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,v,ht⟩,?_⟩
      rcases (star_ends.mp (tip_mem.mp (h.sub a ha ht)).2.1).2 with hh|hh <;> simp [P,hh]
  have hd : (I : Set E).PairwiseDisjoint P := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun t ht ht' => ?_
    simp only [P,mem_insert,mem_singleton] at ht ht'
    rcases ht with rfl|rfl <;> simp [hij] at ht'
  have he : a.card = I.card * 2 := by
    rw [hu,card_biUnion hd]
    refine (sum_congr rfl (g := fun _ => 2) fun e he => (hp e he).2).trans ?_
    simp
  have := h.odd a ha
  omega

theorem charge_bound (h : Islands adjacent (board g S x) F)
    (hbad : (board g S x).card + 2 ≤ islandCost F) :
    4 ≤ (∑ t ∈ board g S x, charge F t) + 2 * (mixedSets S F).card := by
  let C := F.biUnion id
  have hd : (F : Set (Finset (Chip V E))).PairwiseDisjoint id := by
    intro a ha b hb hne
    exact disjoint_left.mpr fun y hy hy' => (h.apart _ ha _ hb hne _ hy _ hy').1 rfl
  have hc : (∑ t ∈ C, charge F t) + 2 * (mixedSets S F).card ≥ 2 * (F.card : ℤ) := by
    have hm : (2 : ℤ) * (mixedSets S F).card =
        ∑ a ∈ F, (if (mixedCities S a).Nonempty then (2 : ℤ) else 0) := by
      unfold mixedSets
      rw [← sum_filter]
      simp [mul_comm]
    unfold C
    rw [hm,sum_biUnion hd,← sum_add_distrib]
    have heq : 2 * (F.card : ℤ) = ∑ _a ∈ F, (2 : ℤ) := by simp [mul_comm]
    rw [heq]
    refine sum_le_sum fun a ha => ?_
    have hn : ∀ t ∈ a, 0 ≤ charge F t := by
      intro t ht
      rw [charge,if_pos (mem_biUnion.mpr ⟨a,ha,ht⟩)]
      split <;> norm_num
    by_cases ha' : (mixedCities S a).Nonempty
    · rw [if_pos ha']
      exact le_add_of_nonneg_left (sum_nonneg hn)
    obtain ⟨t,ht,ht'⟩ := paired_tips h ha ha'
    rw [if_neg ha',add_zero]
    have hh : charge F t = 2 := by
      rw [charge,if_pos (mem_biUnion.mpr ⟨a,ha,ht⟩),if_pos ht']
    exact hh.ge.trans (single_le_sum hn ht)
  have hu : C ⊆ board g S x := h.cover
  have hf : (∑ t ∈ board g S x \ C, charge F t) =
      ((board g S x).card : ℤ) * (-2) - (C.card : ℤ) * (-2) := by
    refine (sum_congr rfl (g := fun _ => (-2 : ℤ)) fun t ht =>
      if_neg (mem_sdiff.mp ht).2).trans ?_
    rw [sum_const,nsmul_eq_mul,card_sdiff hu,Nat.cast_sub (card_le_card hu)]
    ring
  rw [← sum_sdiff hu,hf]
  rw [h.cost] at hbad
  change (board g S x).card + 2 ≤ C.card + F.card at hbad
  omega

#print axioms charge_bound

end
end RailBridge.SixBlock
