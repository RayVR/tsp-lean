import Mathlib.Combinatorics.Colex
import Mathlib.Data.Prod.Lex

namespace TourDecomposition
open Finset

variable {α β γ τ : Type*} [DecidableEq β]
  [LinearOrder γ] [LinearOrder τ]

/-- Keep the least-cost and least-tie item for each key. -/
def arcSelect (R : Finset α) (key : α → β) (cost : α → γ) (tie : α → τ) : Finset α :=
  R.filter fun x => ∀ y ∈ R, key y = key x →
    cost x ≤ cost y ∧ (cost x = cost y → tie x ≤ tie y)

theorem mem_arcSelect {R : Finset α} {key : α → β} {cost : α → γ} {tie : α → τ} {x : α} :
    x ∈ arcSelect R key cost tie ↔ x ∈ R ∧ ∀ y ∈ R, key y = key x →
      cost x ≤ cost y ∧ (cost x = cost y → tie x ≤ tie y) := by
  simp [arcSelect]

theorem arcSelect_subset (R : Finset α) (key : α → β) (cost : α → γ) (tie : α → τ) :
    arcSelect R key cost tie ⊆ R := by
  intro x hx
  exact (mem_arcSelect.mp hx).1

/-- Each input key has an output item with no larger cost. -/
theorem arcSelect_complete (R : Finset α) (key : α → β) (cost : α → γ) (tie : α → τ)
    {x : α} (hx : x ∈ R) :
    ∃ y ∈ arcSelect R key cost tie, key y = key x ∧ cost y ≤ cost x := by
  let B := R.filter fun y => key y = key x
  have hxB : x ∈ B := mem_filter.mpr ⟨hx,rfl⟩
  obtain ⟨m,hmB,hmin⟩ := B.exists_min_image cost ⟨x,hxB⟩
  let T := B.filter fun y => cost y = cost m
  have hmT : m ∈ T := mem_filter.mpr ⟨hmB,rfl⟩
  obtain ⟨y,hyT,htie⟩ := T.exists_min_image tie ⟨m,hmT⟩
  have hyB : y ∈ B := (mem_filter.mp hyT).1
  have hycost : cost y = cost m := (mem_filter.mp hyT).2
  have hyR : y ∈ R := (mem_filter.mp hyB).1
  have hykey : key y = key x := (mem_filter.mp hyB).2
  refine ⟨y,mem_arcSelect.mpr ⟨hyR,?_⟩,hykey,?_⟩
  · intro z hz hzk
    have hzB : z ∈ B := mem_filter.mpr ⟨hz,hzk.trans hykey⟩
    have hcost : cost m ≤ cost z := hmin z hzB
    refine ⟨hycost.trans_le hcost,?_⟩
    intro heq
    apply htie z
    exact mem_filter.mpr ⟨hzB,heq.symm.trans hycost⟩
  · exact hycost.trans_le (hmin x hxB)

theorem arcSelect_cheapest (R : Finset α) (key : α → β) (cost : α → γ) (tie : α → τ)
    {x y : α} (hx : x ∈ arcSelect R key cost tie) (hy : y ∈ R) (hkey : key y = key x) :
    cost x ≤ cost y :=
  ((mem_arcSelect.mp hx).2 y hy hkey).1

theorem arcSelect_key_injective (R : Finset α) (key : α → β) (cost : α → γ) (tie : α → τ)
    (htie : Function.Injective tie) :
    Set.InjOn key (arcSelect R key cost tie : Set α) := by
  intro x hx y hy hkey
  have hxy := (mem_arcSelect.mp hx).2 y (mem_arcSelect.mp hy).1 hkey.symm
  have hyx := (mem_arcSelect.mp hy).2 x (mem_arcSelect.mp hx).1 hkey
  have hcost : cost x = cost y := le_antisymm hxy.1 hyx.1
  exact htie (le_antisymm (hxy.2 hcost) (hyx.2 hcost.symm))

theorem card_arcSelect_le (R : Finset α) (key : α → β) (cost : α → γ) (tie : α → τ)
    (htie : Function.Injective tie) :
    (arcSelect R key cost tie).card ≤ (R.image key).card := by
  rw [← card_image_iff.mpr (arcSelect_key_injective R key cost tie htie)]
  exact card_le_card (image_mono key (arcSelect_subset R key cost tie))

/-- Each candidate includes its key, cost, and tie value. -/
def selectTagged [DecidableEq α] (R : Finset α) (key : α → β)
    (cost : α → γ) (tie : α → τ) : Finset α :=
  let S := R.image fun x => (x,key x,cost x,tie x)
  (arcSelect S (fun z => z.2.1) (fun z => z.2.2.1) (fun z => z.2.2.2)).image Prod.fst

theorem selectTagged_eq [DecidableEq α] (R : Finset α) (key : α → β)
    (cost : α → γ) (tie : α → τ) :
    selectTagged R key cost tie = arcSelect R key cost tie := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,hc⟩ := mem_arcSelect.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    exact mem_arcSelect.mpr ⟨hu,fun y hy => hc _ (mem_image_of_mem _ hy)⟩
  · intro hx
    obtain ⟨hr,hc⟩ := mem_arcSelect.mp hx
    refine mem_image.mpr ⟨(x,key x,cost x,tie x),mem_arcSelect.mpr
      ⟨mem_image_of_mem _ hr,?_⟩,rfl⟩
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact hc y hy

/-- Give an arc set an executable colex tie key. -/
def arcTie {V : Type*} [LinearOrder V]
    (s : Finset (V × V)) : Finset.Colex (V ×ₗ V) :=
  Finset.Colex.toColex (s.image toLex)

theorem arcTie_injective {V : Type*} [LinearOrder V] :
    Function.Injective (arcTie (V := V)) := by
  intro s t h
  apply image_injective (fun x y hxy => by simpa using congrArg ofLex hxy)
  exact Finset.toColex_injective h

#print axioms arcSelect
#print axioms arcSelect_subset
#print axioms arcSelect_complete
#print axioms arcSelect_cheapest
#print axioms arcSelect_key_injective
#print axioms card_arcSelect_le
#print axioms arcTie_injective
#print axioms selectTagged_eq

end TourDecomposition
