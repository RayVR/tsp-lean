import PortStars.Islands
import SixBlocks.SeatColors
import SixBlocks.EdgeCharge

/-!
# The two seats at a selected city

All covered chips at this city must be in the same odd set.
If a tip is present, at least one seat is present.
Otherwise exactly one seat is present and saves four units.
-/

namespace RailBridge.SixBlock
open Finset Paired PairRank
open Uniform hiding tip
noncomputable section

open Chip
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S U : Finset V} {x : E → Bool}
    {F : Finset (Finset (Chip V E))} {a : Finset (Chip V E)} {v : V} {t : Chip V E}

theorem Islands.ordinary (h : Islands (flexible U) (board g S x) F) :
    Islands adjacent (board g S x) F := by
  refine ⟨h.sub,h.odd,fun a ha b hb hne i hi j hj => ?_⟩
  exact (h.apart a ha b hb hne i hi j hj).imp_right fun hn he => hn (Or.inl he)

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem far_seat (ht : site t ≠ v) (b : Bool) :
    t ≠ seat v b ∧ ¬ flexible U t (seat v b) := by
  refine ⟨fun he => ht (he ▸ rfl),?_⟩
  rintro (h|h)
  · cases t with
    | seat => exact h
    | tip => exact ht h
  exact ht h.2.1

private theorem far_rest (h : Islands (flexible U) (board g S x) F)
    (ha : a ∈ F) (hu : v ∈ U) (ht : t ∈ a) (hs : site t = v)
    {z : Chip V E} (hz : z ∈ (F.erase a).biUnion id) : site z ≠ v := by
  obtain ⟨b,hb,hz⟩ := mem_biUnion.mp hz
  obtain ⟨hn,hb⟩ := mem_erase.mp hb
  have hk := h.apart _ ha _ hb (Ne.symm hn) _ ht _ hz
  exact fun he => hk.2 (Or.inr ⟨hs.symm ▸ hu,hs.trans he.symm,hk.1⟩)

private theorem one_seat (h : Islands (flexible U) (board g S x) F)
    (hm : Largest (flexible U) (board g S x) F) (hv : v ∈ S) (hu : v ∈ U) :
    hasSeat F v := by
  by_contra hn
  have hs (b : Bool) : seat v b ∉ F.biUnion id := fun he => hn ⟨b,he⟩
  by_cases ht : hasTip F v
  · obtain ⟨e,he⟩ := ht
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    let B := insert (seat v false) (insert (seat v true) a)
    have hh (b : Bool) : seat v b ∉ a := fun hb => hs b (mem_biUnion.mpr ⟨a,ha,hb⟩)
    have hb : B.card = a.card + 2 := by simp [B,hh]
    have hsub : B ⊆ board g S x :=
      insert_subset (seat_mem.mpr hv) (insert_subset (seat_mem.mpr hv) (h.sub _ ha))
    have ho : B.card % 2 = 1 := by have := h.odd _ ha;omega
    have hk : ∀ t ∈ (F.erase a).biUnion id, ∀ z ∈ B, t ≠ z ∧ ¬ flexible U t z := by
      intro t ht z hz
      have hf := far_rest h ha hu (t := tip v e) he rfl ht
      rcases mem_insert.mp hz with rfl|hz
      · exact far_seat hf _
      rcases mem_insert.mp hz with rfl|hz
      · exact far_seat hf _
      obtain ⟨c,hc,ht⟩ := mem_biUnion.mp ht
      exact h.apart c (mem_erase.mp hc).2 a ha (mem_erase.mp hc).1 _ ht _ hz
    obtain ⟨hf,hc,_⟩ := h.replace_odd flexible_symm ha hsub ho hk
    have := (hm _ hf (by omega)).1
    omega
  have hn' : ∀ t ∈ F.biUnion id, ∀ z ∈ ({seat v false} : Finset (Chip V E)),
      t ≠ z ∧ ¬ flexible U t z := by
    intro t ht' z hz
    rw [mem_singleton.mp hz]
    apply far_seat
    cases t with
    | seat u b => exact fun h => hs b ((show u = v from h) ▸ ht')
    | tip u e => exact fun h => ht ⟨e,(show u = v from h) ▸ ht'⟩
  obtain ⟨hf,hc,_⟩ := h.append_odd flexible_symm (singleton_subset_iff.mpr
    (seat_mem.mpr hv)) (by simp) hn'
  have := (hm _ hf (by omega)).1
  omega

private theorem at_most_one (h : Islands (flexible U) (board g S x) F)
    (hm : Largest (flexible U) (board g S x) F) (hv : v ∈ S) (hu : v ∈ U)
    (ht : ¬ hasTip F v) (h₀ : seat v false ∈ F.biUnion id)
    (h₁ : seat v true ∈ F.biUnion id) : False := by
  obtain ⟨a,ha,h₀⟩ := mem_biUnion.mp h₀
  obtain ⟨b,hb,h₁⟩ := mem_biUnion.mp h₁
  have he : a = b := Classical.byContradiction fun hn =>
    (h.apart a ha b hb hn _ h₀ _ h₁).2 (Or.inr ⟨hu,rfl,by simp⟩)
  subst b
  let B := a \ {seat v false,seat v true}
  have hsub : ({seat v false,seat v true} : Finset (Chip V E)) ⊆ a :=
    insert_subset h₀ (singleton_subset_iff.mpr h₁)
  have hc : B.card + 2 = a.card := by simpa [B] using card_sdiff_add_card_eq_card hsub
  have ho : B.card % 2 = 1 := by have := h.odd _ ha;omega
  have hk : ∀ t ∈ (F.erase a).biUnion id, ∀ z ∈ B, t ≠ z ∧ ¬ flexible U t z := by
    intro t ht z hz
    obtain ⟨c,hc,ht⟩ := mem_biUnion.mp ht
    exact h.apart c (mem_erase.mp hc).2 a ha (mem_erase.mp hc).1 _ ht _ (mem_sdiff.mp hz).1
  obtain ⟨hf,hm',hc'⟩ := h.replace_odd (b := B) flexible_symm ha
    (sdiff_subset.trans (h.sub a ha)) ho hk
  have hn : ∀ t ∈ (insert B (F.erase a)).biUnion id, ∀ z ∈ ({seat v false} : Finset (Chip V E)),
      t ≠ z ∧ ¬ flexible U t z := by
    intro t ht' z hz
    rw [mem_singleton.mp hz]
    apply far_seat
    rw [biUnion_insert] at ht'
    rcases mem_union.mp ht' with ht'|ht'
    · obtain ⟨ht₁,ht₂⟩ := mem_sdiff.mp (show t ∈ B from ht')
      cases t with
      | seat u i =>
        intro hh
        have : u = v := hh
        cases i <;> simp [this] at ht₂
      | tip u e =>
        intro hh
        have : u = v := hh
        exact ht ⟨e,mem_biUnion.mpr ⟨a,ha,this ▸ ht₁⟩⟩
    exact far_rest h ha hu (t := seat v false) h₀ rfl ht'
  obtain ⟨hg,hi,hj⟩ := hf.append_odd flexible_symm (singleton_subset_iff.mpr
    (seat_mem.mpr hv)) (by simp) hn
  rw [card_singleton] at hi
  have := (hm _ hg (by omega)).2
  omega

/-- A selected city outside the mixed sets saves four units. -/
theorem seat_saving (h : Islands (flexible U) (board g S x) F)
    (hm : Largest (flexible U) (board g S x) F) (hu : U ⊆ S) :
    4 * ((U.filter fun v => side F v ≠ 0).card : ℤ) +
      (∑ v ∈ S, (charge F (seat v false) + charge F (seat v true))) ≤
      ∑ v ∈ S, 4 * side F v := by
  let R := U.filter fun v => side F v ≠ 0
  have hr : R ⊆ S := (filter_subset _ _).trans hu
  have he : 4 * (R.card : ℤ) = ∑ v ∈ S, if v ∈ R then (4 : ℤ) else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr hr,sum_const,nsmul_eq_mul,mul_comm]
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  by_cases hv' : v ∈ R
  · rw [if_pos hv']
    obtain ⟨hvU,hn⟩ := mem_filter.mp hv'
    have hs := one_seat h hm hv hvU
    have ht : ¬ hasTip F v := fun ht => hn (by simp [side,hs,ht])
    have h₀ := at_most_one h hm hv hvU ht
    rw [side,if_pos hs,if_neg ht]
    unfold charge
    split_ifs <;> first | omega | exact (h₀ (by assumption) (by assumption)).elim
  rw [if_neg hv',zero_add]
  exact seat_cost F v

#print axioms seat_saving

end
end RailBridge.SixBlock
