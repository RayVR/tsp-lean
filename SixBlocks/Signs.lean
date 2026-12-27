import SixBlocks.OddCharge

/-!
# The three possible signs of a city in the matching test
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

def hasSeat (F : Finset (Finset (Chip V E))) (v : V) : Prop :=
  ∃ i, seat v i ∈ F.biUnion id

def hasTip (F : Finset (Finset (Chip V E))) (v : V) : Prop :=
  ∃ e, tip v e ∈ F.biUnion id

def side (F : Finset (Finset (Chip V E))) (v : V) : ℤ :=
  if hasSeat F v then (if hasTip F v then 0 else 1) else -1

omit [Fintype E] in
theorem side_range (F : Finset (Finset (Chip V E))) (v : V) :
    -1 ≤ side F v ∧ side F v ≤ 1 := by
  unfold side
  split_ifs <;> norm_num

omit [Fintype E] in
theorem seat_cost (F : Finset (Finset (Chip V E))) (v : V) :
    charge F (seat v false) + charge F (seat v true) ≤ 4 * side F v := by
  have hh (i : Bool) : charge F (seat v i) ≤ 2 * side F v := by
    by_cases hs : hasSeat F v
    · by_cases ht : hasTip F v
      · have ha : ¬alone F (seat v i) := by
          obtain ⟨e,he⟩ := ht
          exact fun h => h (tip v e) he rfl
        rw [side,if_pos hs,if_pos ht,charge]
        split_ifs <;> omega
      rw [side,if_pos hs,if_neg ht,charge]
      split_ifs <;> omega
    have hn : seat v i ∉ F.biUnion id := fun h => hs ⟨_,h⟩
    rw [side,if_neg hs,charge,if_neg hn]
    norm_num
  have := hh true
  have := hh false
  omega

omit [Fintype E] in
theorem tip_cost (F : Finset (Finset (Chip V E))) (v : V) (e : E) :
    (tip v e ∈ F.biUnion id → side F v ≤ 0) ∧
    (side F v = 1 → charge F (tip v e) = -2) ∧
    (side F v = 0 → charge F (tip v e) ≤ 0) ∧
    charge F (tip v e) ≤ 2 := by
  refine ⟨fun h => ?_,?_,?_,by unfold charge;split_ifs <;> omega⟩
  · have ht : hasTip F v := ⟨e,h⟩
    rw [side]
    split_ifs <;> omega
  · intro h
    have ht : tip v e ∉ F.biUnion id := by
      intro he
      have ht : hasTip F v := ⟨e,he⟩
      unfold side at h
      split_ifs at h
      omega
    exact if_neg ht
  intro h
  have hs : hasSeat F v := by
    by_contra hn
    rw [side,if_neg hn] at h
    omega
  obtain ⟨i,hi⟩ := hs
  have hn : ¬alone F (tip v e) := fun ha => ha (seat v i) hi rfl
  unfold charge
  split_ifs <;> omega

theorem mixed_common (h : Islands adjacent (board g S x) F)
    (ha : a ∈ F) (hv : v ∈ mixedCities S a) :
    side F v = 0 ∧ ∀ e, tip v e ∈ F.biUnion id → tip v e ∈ a := by
  obtain ⟨_,⟨i,hi⟩,e,he⟩ := mem_filter.mp hv
  have hs : hasSeat F v := ⟨i,mem_biUnion.mpr ⟨a,ha,hi⟩⟩
  have ht : hasTip F v := ⟨e,mem_biUnion.mpr ⟨a,ha,he⟩⟩
  refine ⟨by simp [side,hs,ht],fun f hf => ?_⟩
  obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hf
  have : a = b := h.same_set ha hb hi hb' rfl
  exact this.symm ▸ hb'

theorem single_mix (h : Islands adjacent (board g S x) F)
    (ha : a ∈ F) (hv : v ∈ mixedCities S a)
    {b} (hb : b ∈ F) (hw : v ∈ mixedCities S b) : a = b := by
  obtain ⟨i,hi⟩ := (mem_filter.mp hv).2.1
  obtain ⟨e,he⟩ := (mem_filter.mp hw).2.2
  exact h.same_set ha hb hi he rfl

theorem mixed_of_zero (h : Islands adjacent (board g S x) F)
    (hv : v ∈ S) (hz : side F v = 0) :
    ∃ a ∈ F, v ∈ mixedCities S a := by
  have hm : hasSeat F v ∧ hasTip F v := by
    unfold side at hz
    split_ifs at hz <;> first | omega | exact ⟨by assumption,by assumption⟩
  obtain ⟨⟨i,hi⟩,e,he⟩ := hm
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
  obtain ⟨b,hb,he⟩ := mem_biUnion.mp he
  have : a = b := h.same_set ha hb hi he rfl
  subst b
  exact ⟨a,ha,mem_filter.mpr ⟨hv,⟨i,hi⟩,e,he⟩⟩

theorem mixed_count (h : Islands adjacent (board g S x) F) (v : V) :
    (∑ a ∈ mixedSets S F, (if v ∈ mixedCities S a then (1 : ℤ) else 0)) ≤
      if side F v = 0 then 1 else 0 := by
  by_cases hx : ∃ a ∈ mixedSets S F, v ∈ mixedCities S a
  · obtain ⟨a,ha,hv⟩ := hx
    have ha' := (mem_filter.mp ha).1
    rw [(mixed_common h ha' hv).1,if_pos rfl,
      sum_eq_single_of_mem a ha,if_pos hv]
    intro b hb hne
    exact if_neg fun hw => hne (single_mix h (mem_filter.mp hb).1 hw ha' hv)
  push_neg at hx
  rw [sum_eq_zero (fun a ha => if_neg (hx a ha))]
  split <;> norm_num

#print axioms mixed_count

end
end RailBridge.SixBlock
