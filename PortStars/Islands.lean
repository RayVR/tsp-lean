import SixBlocks.OddSets

/-!
# Changes to a family of odd sets

Among the families of maximum cost, choose one with the most members.
A new member or a larger member admits a direct comparison with this family.
-/

namespace RailBridge.SixBlock
open Finset
noncomputable section

variable {X : Type} [DecidableEq X] {r : X → X → Prop} {s a b : Finset X}
    {F : Finset (Finset X)}

/-- First maximize cost. Then maximize the number of members. -/
def Largest (r : X → X → Prop) (s : Finset X) (F : Finset (Finset X)) : Prop :=
  ∀ G, Islands r s G → islandCost F ≤ islandCost G →
    islandCost G ≤ islandCost F ∧ G.card ≤ F.card

omit [DecidableEq X] in
theorem largest_violation (h : ¬ Room r s) :
    ∃ F, Islands r s F ∧ s.card < islandCost F ∧ Largest r s F := by
  classical
  let A := s.powerset.powerset.filter (Islands r s)
  have memA (G) : G ∈ A ↔ Islands r s G := by
    unfold A
    rw [mem_filter]
    exact and_iff_right_of_imp fun k => mem_powerset.mpr fun a ha => mem_powerset.mpr (k.sub a ha)
  unfold Room at h
  push_neg at h
  obtain ⟨H,hH,hh⟩ := h
  obtain ⟨G,hG,hg⟩ := exists_max_image A islandCost ⟨H,(memA H).mpr hH⟩
  obtain ⟨F,hF,hf⟩ := exists_max_image (A.filter fun K => islandCost G ≤ islandCost K)
    card ⟨G,mem_filter.mpr ⟨hG,le_rfl⟩⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp hF
  refine ⟨F,(memA _).mp ha,hh.trans_le ((hg _ ((memA H).mpr hH)).trans hb),?_⟩
  intro K hk hc
  have hn := (memA K).mpr hk
  exact ⟨(hg _ hn).trans hb,hf _ (mem_filter.mpr ⟨hn,hb.trans hc⟩)⟩

theorem Islands.append_odd (h : Islands r s F) (hr : ∀ ⦃t z⦄, r t z → r z t)
    (hb : b ⊆ s) (ho : b.card % 2 = 1)
    (hn : ∀ t ∈ F.biUnion id, ∀ z ∈ b, t ≠ z ∧ ¬ r t z) :
    Islands r s (insert b F) ∧ islandCost (insert b F) = islandCost F + (b.card + 1) ∧
      (insert b F).card = F.card + 1 := by
  have hc : ∀ t ∈ F.biUnion id, ∀ z ∈ ({b} : Finset (Finset X)).biUnion id,
      t ≠ z ∧ ¬ r t z := by simpa using hn
  obtain ⟨hk,hd⟩ := h.merge (Islands.one hb ho) hc hr
  have hh : b ∉ F := disjoint_singleton_right.mp hd
  rw [union_idempotent,show F ∪ {b} = insert b F by ext; simp [or_comm]] at hk
  exact ⟨hk,by rw [islandCost,sum_insert hh,add_comm];rfl,card_insert_of_not_mem hh⟩

theorem Islands.replace_odd (h : Islands r s F) (hr : ∀ ⦃t z⦄, r t z → r z t)
    (ha : a ∈ F) (hb : b ⊆ s) (ho : b.card % 2 = 1)
    (hn : ∀ t ∈ (F.erase a).biUnion id, ∀ z ∈ b, t ≠ z ∧ ¬ r t z) :
    Islands r s (insert b (F.erase a)) ∧
    islandCost (insert b (F.erase a)) + a.card = islandCost F + b.card ∧
    (insert b (F.erase a)).card = F.card := by
  obtain ⟨hk,hc,hd⟩ := (h.subset (erase_subset a F)).append_odd hr hb ho hn
  have he : islandCost (F.erase a) + (a.card + 1) = islandCost F :=
    sum_erase_add _ (fun u => u.card + 1) ha
  have hc' := card_erase_add_one ha
  exact ⟨hk,by omega,by omega⟩

#print axioms largest_violation
#print axioms Islands.replace_odd

end
end RailBridge.SixBlock
