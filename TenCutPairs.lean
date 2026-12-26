import QuarticWalkCost

/-!
# The pairs forced by ten-edge cuts

A cut with two edges at a vertex specifies a partition of its star into pairs.
For large shores the ten-edge cut hypothesis makes this partition unique.
The proof compares two opposite corners before and after a change at the vertex.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq V] {g : E → V × V}

def side [Fintype V] (f : V → Bool) (b : Bool) := univ.filter fun x => f x = b

/-- The minimum boundary is four, six, eight or ten if the smaller
side has one, two, three or at least four vertices, respectively. -/
def CutBound [Fintype V] (g : E → V × V) : Prop :=
  ∀ f : V → Bool, ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
    (∀ b, k ≤ (side f b).card) → 2*k+2 ≤ boundary g f

/-- Edges of the cut that meet v. -/
def pins (g : E → V × V) (v : V) (f : V → Bool) :=
  (star g v).filter fun e => f (g e).1 ≠ f (g e).2

def change (v : V) (f : V → Bool) (x : V) := if x = v then !f x else f x

theorem change_crosses {e : E} {v : V} {f : V → Bool}
    (h : e ∈ star g v) :
    (change v f (g e).1 ≠ change v f (g e).2) ↔ f (g e).1 = f (g e).2 := by
  have he := (mem_filter.mp h).2
  unfold change
  by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v <;>
    simp [h₁,h₂] at he ⊢

theorem change_boundary (v : V) (f : V → Bool) (hg : Quartic g) :
    boundary g (change v f) + 2*(pins g v f).card = boundary g f + 4 := by
  classical
  have he (e) : jump (change v f (g e).1) (change v f (g e).2) +
      2*(if e ∈ pins g v f then 1 else 0) =
      jump (f (g e).1) (f (g e).2) + (if e ∈ star g v then 1 else 0) := by
    by_cases h : e ∈ star g v
    · have hh := change_crosses (f := f) h
      simp only [pins,mem_filter,h,true_and,jump,if_true]
      split_ifs <;> first | decide | tauto
    have ha := (not_and.mp (mt mem_filter.mpr h)) (mem_univ e)
    by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v <;>
      simp [h₁,h₂] at ha <;> simp [change,jump,pins,h,h₁,h₂]
  have hh := sum_congr (s₁ := univ) rfl fun e _ => he e
  simpa only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    hg.degree,boundary] using hh

variable [Fintype V]

private def apart (v : V) (f : V → Bool) (u : V) := decide (f u ≠ f v)

private def corner (v : V) (f h : V → Bool) (a b : Bool) (u : V) :=
  decide (apart v f u = a ∧ apart v h u = b)

private def sector (v : V) (f h : V → Bool) (a b : Bool) :=
  (side (corner v f h a b) true).erase v

private theorem diagonal (v : V) {f h : V → Bool} (hw : CutBound g)
    (hf : boundary g f ≤ 10) (hh : boundary g h ≤ 10)
    {e : E} (he : e ∈ pins g v f) (he' : e ∈ pins g v h) :
    (sector v f h true false).card ≤ 3 ∨ (sector v f h false true).card ≤ 3 := by
  classical
  let A := corner v f h true false
  let B := corner v f h false true
  have hcost : boundary g A + boundary g B < boundary g f + boundary g h := by
    unfold boundary
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_lt_sum
    · intro a _
      have hit (u w : V) :
          jump (A u) (A w) + jump (B u) (B w) ≤ jump (f u) (f w) + jump (h u) (h w) := by
        unfold A B corner apart
        generalize f v = a₁
        generalize h v = a₂
        generalize f u = x
        generalize h u = y
        generalize f w = x'
        generalize h w = y'
        revert a₁ a₂ x y x' y'
        decide
      exact hit _ _
    refine ⟨e,mem_univ _,?_⟩
    obtain ⟨hs,h₁⟩ := mem_filter.mp he
    have h₂ := (mem_filter.mp he').2
    have hmem := (mem_filter.mp hs).2
    by_cases hv : (g e).1 = v
    · rw [hv] at h₁ h₂ ⊢
      simp [A,B,corner,apart,jump,h₁,h₂,Ne.symm h₁,Ne.symm h₂]
    have hv' : (g e).2 = v := by simpa [hv] using hmem
    rw [hv'] at h₁ h₂ ⊢
    simp [A,B,corner,apart,jump,h₁,h₂]
  by_contra! hn
  have hA : 4 ≤ (side A true).card := (show 4 ≤ (sector v f h true false).card from hn.1).trans (card_le_card (erase_subset _ _))
  have hB : 4 ≤ (side B true).card := (show 4 ≤ (sector v f h false true).card from hn.2).trans (card_le_card (erase_subset _ _))
  have hAB : side A true ⊆ side B false := by
    intro u hu
    simp [A,B,side,corner] at hu ⊢
    simp [hu.1]
  have hBA : side B true ⊆ side A false := by
    intro u hu
    simp [A,B,side,corner] at hu ⊢
    simp [hu.1]
  have h₁ := hw A 4 (by decide) le_rfl (by
    rintro (_|_)
    · exact hB.trans (card_le_card hBA)
    · exact hA)
  have h₂ := hw B 4 (by decide) le_rfl (by
    rintro (_|_)
    · exact hA.trans (card_le_card hAB)
    · exact hB)
  omega

private theorem sector_change (v : V) (f h : V → Bool) (a b : Bool) :
    sector v f (change v h) a b = sector v f h a (!b) := by
  ext u
  by_cases hu : u = v
  · simp [hu,sector]
  simp only [sector,mem_erase,side,mem_filter,mem_univ,true_and,corner,decide_eq_true_eq,
    apart,change,hu,if_false,if_true]
  cases h u <;> cases h v <;> cases b <;> simp

private theorem sector_swap (v : V) (f h : V → Bool) (a b : Bool) :
    sector v f h a b = sector v h f b a := by
  ext
  simp [sector,side,corner,and_comm]

private theorem large_sector (v : V) (f h : V → Bool) (hf : ∀ b, 8 ≤ (side f b).card)
    (a : Bool) :
    7 ≤ (sector v f h a false).card + (sector v f h a true).card := by
  let b := if a then !(f v) else f v
  have hi : side f b ⊆ insert v (sector v f h a false ∪ sector v f h a true) := by
    intro u hu
    by_cases hv : u = v
    · exact mem_insert.mpr (Or.inl hv)
    have hfu : apart v f u = a := by
      rw [apart,(mem_filter.mp hu).2]
      unfold b
      cases f v <;> cases a <;> decide
    apply mem_insert_of_mem
    cases hh : apart v h u <;> simp [sector,side,corner,hfu,hh,hv]
  have ht := (hf b).trans (card_le_card hi)
  have h₁ := card_insert_le v (sector v f h a false ∪ sector v f h a true)
  have h₂ := card_union_le (sector v f h a false) (sector v f h a true)
  omega

/-- Large cuts of size ten specify compatible pairs at a common vertex. -/
theorem pairs_agree (hg : Quartic g) (hw : CutBound g) (v : V) {f h : V → Bool}
    (hf : ∀ b, 8 ≤ (side f b).card) (hh : ∀ b, 8 ≤ (side h b).card)
    (hfc : boundary g f ≤ 10) (hhc : boundary g h ≤ 10)
    (ha : (pins g v f).card = 2) (hb : (pins g v h).card = 2)
    {e : E} (he : e ∈ pins g v f) (he' : e ∈ pins g v h) : pins g v f = pins g v h := by
  apply eq_of_subset_of_card_le _ (by omega)
  intro a hfa
  by_contra hha
  have had : a ∈ pins g v (change v h) := by
    have has := (mem_filter.mp hfa).1
    exact mem_filter.mpr ⟨has,(change_crosses has).mpr (by
      by_contra hn
      exact hha (mem_filter.mpr ⟨has,hn⟩))⟩
  have hcut : boundary g (change v h) ≤ 10 := by have := change_boundary v h hg; omega
  have h₁ := diagonal v hw hfc hhc he he'
  have h₂ := diagonal v hw hfc hcut hfa had
  simp only [sector_change,Bool.not_false,Bool.not_true] at h₂
  have h₃ := large_sector v f h hf true
  have h₄ := large_sector v f h hf false
  have h₅ := large_sector v h f hh true
  have h₆ := large_sector v h f hh false
  simp only [sector_swap v h f] at h₅ h₆
  omega

#print axioms pairs_agree

end
end RailBridge.Paired.Ten
