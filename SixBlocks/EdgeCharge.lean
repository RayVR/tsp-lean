import SixBlocks.Signs

/-!
# Count the cost of cuts and equal signs on each edge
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

/-- Count one unit for each mixed class that this edge leaves. -/
def crossings (g : E → V × V) (S : Finset V) (F : Finset (Finset (Chip V E))) (e : E) : ℤ :=
  ∑ a ∈ mixedSets S F, if e ∈ border g (mixedCities S a) then (1 : ℤ) else 0

def innerFault (F : Finset (Finset (Chip V E))) (u v : V) : ℤ :=
  if side F u = side F v ∧ side F u ≠ 0 then 2 else 0

def outerFault (F : Finset (Finset (Chip V E))) (v : V) (b : Bool) : ℤ :=
  if side F v = (if b then 1 else -1) then 2 else 0

private theorem cross_bound (h : Islands adjacent (board g S x) F) (e : E) :
    crossings g S F e ≤
      (if side F (g e).1 = 0 then 1 else 0) + (if side F (g e).2 = 0 then 1 else 0) := by
  refine le_trans ?_ (add_le_add (mixed_count h (g e).1) (mixed_count h (g e).2))
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  simp only [mem_border]
  split_ifs <;> norm_num
  tauto

private theorem cross_zero (h : Islands adjacent (board g S x) F) (he : e ∈ inside g S)
    (hn : (g e).1 ≠ (g e).2) (h₁ : tip (g e).1 e ∈ F.biUnion id)
    (h₂ : tip (g e).2 e ∈ F.biUnion id)
    (hz : side F (g e).1 = 0) (hw : side F (g e).2 = 0) :
    crossings g S F e = 0 := by
  obtain ⟨a,ha,hv⟩ := mixed_of_zero h (mem_inside.mp he).1 hz
  obtain ⟨b,hb,hu⟩ := mixed_of_zero h (mem_inside.mp he).2 hw
  have h' : a = b := h.same_set ha hb ((mixed_common h ha hv).2 e h₁)
    ((mixed_common h hb hu).2 e h₂) ⟨hn,rfl⟩
  subst b
  refine sum_eq_zero fun c hc => if_neg fun hc' => ?_
  have hc₁ := (mem_filter.mp hc).1
  exact mem_border.mp hc' ⟨fun hy => single_mix h ha hv hc₁ hy ▸ hu,
    fun hy => single_mix h ha hu hc₁ hy ▸ hv⟩

private theorem on_edge (h : Islands adjacent (board g S x) F) (he : e ∈ inside g S)
    (hn : (g e).1 ≠ (g e).2) :
    charge F (tip (g e).1 e) + charge F (tip (g e).2 e) + side F (g e).1 +
      side F (g e).2 + crossings g S F e + innerFault F (g e).1 (g e).2 ≤ 0 := by
  have h₁ := tip_cost F (g e).1 e
  have h₂ := tip_cost F (g e).2 e
  have := side_range F (g e).1
  have := side_range F (g e).2
  have hb := cross_bound h e
  unfold innerFault
  by_cases hl : tip (g e).1 e ∈ F.biUnion id
  · by_cases hr : tip (g e).2 e ∈ F.biUnion id
    · have := h₁.1 hl
      have := h₂.1 hr
      have hn₁ : ¬alone F (tip (g e).1 e) := fun ha => ha _ hr ⟨hn,rfl⟩
      have hn₂ : ¬alone F (tip (g e).2 e) := fun ha => ha _ hl ⟨Ne.symm hn,rfl⟩
      rw [charge,if_pos hl,if_neg hn₁,charge,if_pos hr,if_neg hn₂]
      by_cases hboth : side F (g e).1 = 0 ∧ side F (g e).2 = 0
      · rw [cross_zero h he hn hl hr hboth.1 hboth.2]
        omega
      omega
    rw [show charge F (tip (g e).2 e) = -2 from if_neg hr]
    omega
  rw [show charge F (tip (g e).1 e) = -2 from if_neg hl]
  omega

private theorem at_port (h : Islands adjacent (board g S x) F) (he : e ∈ border g S) :
    (if x e then charge F (tip (pin g S e) e) else 0) + side F (pin g S e) +
      crossings g S F e + outerFault F (pin g S e) (x e) ≤ 1 := by
  have hc : crossings g S F e ≤ if side F (pin g S e) = 0 then 1 else 0 := by
    apply le_trans _ (mixed_count h (pin g S e))
    refine sum_le_sum fun a _ => ?_
    let A := mixedCities S a
    have hh : A ⊆ S := filter_subset _ _
    by_cases hb : e ∈ border g A
    · rw [if_pos hb,if_pos ((pin_contact he hh).mp (border_contacts _ _ hb))]
    rw [if_neg hb]
    split <;> norm_num
  have := tip_cost F (pin g S e) e
  have := side_range F (pin g S e)
  unfold outerFault
  cases x e <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

def faults (g : E → V × V) (S : Finset V) (x : E → Bool) (F : Finset (Finset (Chip V E))) : ℤ :=
  (∑ e ∈ inside g S, innerFault F (g e).1 (g e).2) +
    ∑ e ∈ border g S, outerFault F (pin g S e) (x e)

theorem all_crossings (g : E → V × V) (S : Finset V)
    (F : Finset (Finset (Chip V E))) :
    (∑ e ∈ inside g S, crossings g S F e) + (∑ e ∈ border g S, crossings g S F e) =
      ∑ a ∈ mixedSets S F, ((border g (mixedCities S a)).card : ℤ) := by
  unfold crossings
  rw [sum_comm,sum_comm (s := border g S),← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have hd : Disjoint (inside g S) (border g S) :=
    disjoint_left.mpr fun e he hh =>
      mem_border.mp hh (iff_of_true (mem_inside.mp he).1 (mem_inside.mp he).2)
  have hs : border g (mixedCities S a) ⊆ inside g S ∪ border g S := by
    intro e he
    have hc : mixedCities S a ⊆ S := filter_subset _ _
    rw [mem_union,mem_inside,mem_border]
    have hv := mem_border.mp he
    by_cases h : (g e).1 ∈ mixedCities S a
    · have := hc h
      tauto
    have := hc (show (g e).2 ∈ mixedCities S a by tauto)
    tauto
  rw [← sum_union hd,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  simp

/-- An extra saving on the seats enters the same boundary inequality. -/
theorem seat_bound (hd : ∀ v ∈ S, (star g v).card = 4) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : Islands adjacent (board g S x) F)
    (hbad : (board g S x).card + 2 ≤ islandCost F) {p : ℤ}
    (hv : p + (∑ v ∈ S, (charge F (seat v false) + charge F (seat v true))) ≤
      ∑ v ∈ S, 4 * side F v) :
    4 + p + faults g S x F + (∑ a ∈ mixedSets S F, ((border g (mixedCities S a)).card : ℤ)) ≤
      (border g S).card + 2 * (mixedSets S F).card := by
  have hc := charge_bound h hbad
  rw [sum_board hl] at hc
  have hi := sum_le_sum (s := inside g S) fun e he => on_edge h he (hl e)
  have ho := sum_le_sum (s := border g S) fun _ he => at_port h he
  have hh := sum_incidence hl S (fun v _ => side F v)
  have hs : (∑ v ∈ S, 4 * side F v) = ∑ v ∈ S, ∑ _e ∈ star g v, side F v :=
    sum_congr rfl fun v hv => by rw [sum_const,nsmul_eq_mul,hd v hv,Nat.cast_ofNat]
  rw [← hs] at hh
  rw [← all_crossings]
  unfold faults
  simp only [sum_add_distrib,sum_const,smul_zero,nsmul_eq_mul,mul_one]
    at hi ho hv hh hc ⊢
  linarith only [hc,hi,ho,hv,hh]

theorem fault_bound (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hb : (border g S).card = 6) (h : Islands adjacent (board g S x) F)
    (hbad : (board g S x).card + 2 ≤ islandCost F) :
    faults g S x F + (∑ a ∈ mixedSets S F, ((border g (mixedCities S a)).card : ℤ)) ≤
      2 + 2 * (mixedSets S F).card := by
  have hc := seat_bound (fun v _ => hg.degree v) hl h hbad (p := 0)
    (by rw [zero_add];exact sum_le_sum (fun v _ => seat_cost F v))
  omega

#print axioms seat_bound
#print axioms fault_bound

end
end RailBridge.SixBlock
