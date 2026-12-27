import SixBlocks.EdgeCharge
import SixBlocks.Conflicts
import SixBlocks.SeatColors

/-!
# A failed two-factor prescription forces a single conflict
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

/-- Each set of two or more cities in the block has six or more exits in the full graph. -/
def SixShore (g : E → V × V) (S : Finset V) : Prop :=
  ∀ A ⊆ S, 2 ≤ A.card → 6 ≤ (border g A).card

omit [DecidableEq E] in
theorem SixShore.width (hs : SixShore g S) (hg : Quartic g)
    {A : Finset V} (ha : A ⊆ S) (hn : A.Nonempty) : 4 ≤ (border g A).card := by
  by_cases hl : 2 ≤ A.card
  · exact le_trans (by decide) (hs A ha hl)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show A.card = 1 by have := card_pos.mpr hn; omega)
  have : border g {v} = star g v := by ext; simp [mem_border,Paired.star]
  rw [this,hg.degree]

private theorem nonnegative_faults (g : E → V × V) (S : Finset V)
    (x : E → Bool) (F : Finset (Finset (Chip V E))) : 0 ≤ faults g S x F := by
  refine add_nonneg (sum_nonneg fun e _ => ?_) (sum_nonneg fun e _ => ?_)
  · unfold innerFault
    split <;> norm_num
  unfold outerFault
  split_ifs <;> norm_num

private theorem small_mix (hg : Quartic g) (hs : SixShore g S)
    (h : Islands adjacent (board g S x) F)
    (hc : faults g S x F + (∑ a ∈ mixedSets S F, ((border g (mixedCities S a)).card : ℤ)) ≤
      2 + 2 * (mixedSets S F).card) :
    (mixedSets S F).card ≤ 1 ∧
      ∀ u ∈ S, side F u = 0 → ∀ v ∈ S, side F v = 0 → u = v := by
  have hf := nonnegative_faults g S x F
  have hb : (∑ a ∈ mixedSets S F, (4 : ℤ)) ≤
      ∑ a ∈ mixedSets S F, ((border g (mixedCities S a)).card : ℤ) := by
    refine sum_le_sum fun a ha => ?_
    exact_mod_cast hs.width hg (filter_subset _ _) (mem_filter.mp ha).2
  rw [sum_const,nsmul_eq_mul] at hb
  have hm : (mixedSets S F).card ≤ 1 := by omega
  refine ⟨hm,fun u hu hz v hv hw => ?_⟩
  obtain ⟨a,ha,hu'⟩ := mixed_of_zero h hu hz
  obtain ⟨b,hb',hv'⟩ := mixed_of_zero h hv hw
  have ha' : a ∈ mixedSets S F := mem_filter.mpr ⟨ha,u,hu'⟩
  have hb'' : b ∈ mixedSets S F := mem_filter.mpr ⟨hb',v,hv'⟩
  have : a = b := card_le_one.mp hm _ ha' _ hb''
  subst b
  refine Classical.byContradiction fun hne => ?_
  have hk := hs (mixedCities S a) (filter_subset _ _) (one_lt_card.mpr ⟨u,hu',v,hv',hne⟩)
  have hhi : ((border g (mixedCities S a)).card : ℤ) ≤
      ∑ b ∈ mixedSets S F, ((border g (mixedCities S b)).card : ℤ) :=
    single_le_sum (f := fun b => ((border g (mixedCities S b)).card : ℤ))
      (fun _ _ => by positivity) ha'
  omega

private theorem crossing_one (g : E → V × V) (ha : a ∈ F) (hn : (mixedCities S a).Nonempty)
    (he : e ∈ border g (mixedCities S a)) : 1 ≤ crossings g S F e := by
  have hh : a ∈ mixedSets S F := mem_filter.mpr ⟨ha,hn⟩
  have h := single_le_sum (f := fun b => if e ∈ border g (mixedCities S b) then (1 : ℤ) else 0)
    (fun _ _ => by dsimp only; split <;> norm_num) hh
  simp only [if_pos he] at h
  exact h

private theorem crossing_nonneg (g : E → V × V) (S : Finset V) (F : Finset (Finset (Chip V E)))
    (e : E) : 0 ≤ crossings g S F e :=
  sum_nonneg fun _ _ => by split <;> norm_num

def preference (F : Finset (Finset (Chip V E))) (b : Bool) (v : V) :=
  if side F v = 0 then b else decide (side F v = -1)

private theorem inside_votes (h : Islands adjacent (board g S x) F)
    (hz : ∀ u ∈ S, side F u = 0 → ∀ v ∈ S, side F v = 0 → u = v)
    (he : e ∈ inside g S) (hne : (g e).1 ≠ (g e).2) :
    (if preference F false (g e).1 = preference F false (g e).2 then (1 : ℤ) else 0) +
    (if preference F true (g e).1 = preference F true (g e).2 then (1 : ℤ) else 0) ≤
      innerFault F (g e).1 (g e).2 + crossings g S F e := by
  obtain ⟨hu,hv⟩ := mem_inside.mp he
  unfold preference innerFault
  by_cases h₁ : side F (g e).1 = 0
  · have h₂ : side F (g e).2 ≠ 0 := fun hh => hne (hz _ hu h₁ _ hv hh)
    obtain ⟨a,ha,hm⟩ := mixed_of_zero h hu h₁
    have hc := crossing_one (e := e) g ha ⟨_,hm⟩
      (mem_border.mpr fun hf => h₂ (mixed_common h ha (hf.mp hm)).1)
    by_cases hk : side F (g e).2 = -1 <;> simp [h₁,h₂,hk] <;> exact hc
  by_cases h₂ : side F (g e).2 = 0
  · obtain ⟨a,ha,hm⟩ := mixed_of_zero h hv h₂
    have hc := crossing_one (e := e) g ha ⟨_,hm⟩
      (mem_border.mpr fun hf => h₁ (mixed_common h ha (hf.mpr hm)).1)
    by_cases hk : side F (g e).1 = -1 <;> simp [h₁,h₂,hk] <;> exact hc
  have := crossing_nonneg g S F e
  have := side_range F (g e).1
  have := side_range F (g e).2
  simp only [h₁,h₂,if_false,decide_eq_decide,ne_eq,not_false_eq_true,and_true]
  split_ifs <;> omega

private theorem link_votes (h : Islands adjacent (board g S x) F) (he : e ∈ border g S) :
    (if x e ≠ preference F false (pin g S e) then (1 : ℤ) else 0) +
    (if x e ≠ preference F true (pin g S e) then (1 : ℤ) else 0) ≤
      outerFault F (pin g S e) (x e) + crossings g S F e := by
  have hs := side_range F (pin g S e)
  unfold preference outerFault
  by_cases hz : side F (pin g S e) = 0
  · obtain ⟨a,ha,hm⟩ := mixed_of_zero h (pin_mem he) hz
    have hc := crossing_one (e := e) g ha ⟨_,hm⟩ (by
      apply mem_border.mpr
      have hh : mixedCities S a ⊆ S := filter_subset _ _
      have hne := mem_border.mp he
      have hpin := pin_mem he
      unfold pin at hm
      split at hm <;> intro hf
      · exact hne (iff_of_true (hh hm) (hh (hf.mp hm)))
      exact hne (iff_of_true (hh (hf.mpr hm)) (hh hm)))
    cases x e <;> simp [hz] <;> omega
  have := crossing_nonneg g S F e
  cases x e <;> simp [hz] <;> split_ifs <;> omega

/-- Each even prescription on a six-edge shore gives a two-factor
or a city labeling with one conflict. -/
theorem factor_or_conflict (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : SixShore g S) (hb : (border g S).card = 6)
    (hx : Even (∑ e ∈ border g S, (x e).toNat)) :
    (∃ y : E → Bool, (∀ e ∈ border g S, y e = x e) ∧
      ∀ v ∈ S, (star g v ∩ color y true).card = 2) ∨
    ∃ z, (conflicts g S x z).card = 1 := by
  by_cases hr : Room adjacent (board g S x)
  · exact Or.inl (two_at_each (hr.partners adjacent_symm))
  right
  unfold Room at hr
  push_neg at hr
  obtain ⟨F,h,hbad⟩ := hr
  have hc := fault_bound hg hl hb h (by
    have := h.even
    have := board_even hl hx
    omega)
  obtain ⟨hm,hz⟩ := small_mix hg hs h hc
  have hv : ((conflicts g S x (preference F false)).card : ℤ) +
      (conflicts g S x (preference F true)).card ≤ 4 := by
    have hi := sum_le_sum (s := inside g S) fun e he => inside_votes h hz he (hl e)
    have ho := sum_le_sum (s := border g S) fun _ he => link_votes h he
    rw [conflict_count,conflict_count]
    rw [← all_crossings,faults] at hc
    simp only [sum_add_distrib] at hi ho
    omega
  have := odd_conflicts hg hl hb hx (preference F false)
  have := odd_conflicts hg hl hb hx (preference F true)
  by_cases hey : (conflicts g S x (preference F false)).card = 1
  · exact ⟨_,hey⟩
  exact ⟨preference F true,by omega⟩

#print axioms factor_or_conflict

end
end RailBridge.SixBlock
