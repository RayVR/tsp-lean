import OddRings.Chain
import OddRings.PoleCuts

/-!
# Internal cuts of the eight blocks

A split block or a change between two constant blocks costs three edges.
With the exterior bits fixed, isolate one block and apply the chain bound.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank Branch

def block (y : Town → Bool) (i : Fin 8) (v : Site) := y (i,v)

def loadAt (y : Town → Bool) (i : Fin 8) := boundary pole (block y i)

def entry (y : Town → Bool) (b : Bool) (i : Fin 8) :=
  minority (block y i ∘ portAt i.val) b

def exitCount (y : Town → Bool) (b : Bool) (i : Fin 8) :=
  minority (block y i ∘ portAt (i.val+1)) b

def linkCost (y : Town → Bool) (t : Fin 7) :=
  ∑ j, jump (y (road (.inr (t,j))).1) (y (road (.inr (t,j))).2)

theorem road_sum (y : Town → Bool) :
    boundary road y = (∑ i, loadAt y i) + ∑ t, linkCost y t := by
  simp only [boundary,loadAt,linkCost,Fintype.sum_sum_type,Fintype.sum_prod_type,road,block]

theorem shell (y : Town → Bool) (b : Bool) :
    minority (exposed pins y) b = entry y b 0 + exitCount y b 7 := by
  simp only [minority,Fintype.sum_prod_type,Fintype.sum_bool]
  exact add_comm _ _

theorem port_total (y : Town → Bool) (b : Bool) (i : Fin 8) :
    rim (block y i) b = entry y b i + exitCount y b i := by
  unfold entry exitCount rim portAt
  split
  · rw [if_neg (by omega)]
  rw [if_pos (by omega),add_comm]

private theorem at_most (f : Fin 3 → Bool) (b : Bool) : minority f b ≤ 3 := by
  rw [minority_card]
  simpa using card_le_univ (univ.filter fun v => f v ≠ b)

private theorem block_change (y : Town → Bool) (b : Bool) (i : Fin 8) :
    entry y b i ≤ exitCount y b i + loadAt y i ∧
    exitCount y b i ≤ entry y b i + loadAt y i := by
  by_cases h : PathSubtour.Nonconstant (block y i)
  · have h3 : 3 ≤ loadAt y i := (pole_bounds _).1 h
    unfold entry exitCount
    constructor <;> apply (at_most _ _).trans <;> omega
  have he (v) : block y i v = block y i 0 := Classical.byContradiction fun hn => h ⟨v,0,hn⟩
  have h' : entry y b i = exitCount y b i := by
    unfold entry exitCount minority
    exact sum_congr rfl fun j _ => congrArg (jump · b) ((he _).trans (he _).symm)
  omega

private theorem link_change (y : Town → Bool) (b : Bool) (t : Fin 7) :
    entry y b t.succ ≤ exitCount y b t.castSucc + linkCost y t ∧
    exitCount y b t.castSucc ≤ entry y b t.succ + linkCost y t := by
  have h : ∀ a d z, jump d z ≤ jump a z + jump a d ∧
      jump a z ≤ jump d z + jump a d := by decide
  simp only [entry,exitCount,linkCost,minority,road,block,Function.comp_apply,Fin.val_succ,
    Fin.coe_castSucc,← sum_add_distrib]
  exact ⟨sum_le_sum fun _ _ => (h _ _ _).1,sum_le_sum fun _ _ => (h _ _ _).2⟩

theorem focus (y : Town → Bool) (b : Bool) (a : Fin 8) :
    boundary pole (block y a) + rim (block y a) b ≤
      boundary road y + minority (exposed pins y) b := by
  rw [road_sum,shell,port_total]
  exact chain_bound _ _ _ _ (block_change y b) (link_change y b) a

#print axioms focus

theorem single_split {A : Type} [Fintype A] {x : A → Bool} {b : Bool}
    (hs : 1 < Fintype.card A) (hx : minority x b = 1) : PathSubtour.Nonconstant x := by
  have hA := Fintype.one_lt_card_iff_nontrivial.mp hs
  obtain ⟨w⟩ := (inferInstance : Nonempty A)
  by_contra h
  have he (v) : x v = x w := Classical.byContradiction fun hd => h ⟨_,_,hd⟩
  have h' : minority x b = Fintype.card A * jump (x w) b := by
    unfold minority
    simp_rw [show ∀ v, jump (x v) b = jump (x w) b from fun v =>
      congrArg (jump · b) (he v)]
    simp
  unfold jump at h'
  split at h' <;> simp at h' <;> omega

theorem road_three (y : Town → Bool) (hy : PathSubtour.Nonconstant y) :
    3 ≤ boundary road y := by
  rw [road_sum]
  by_contra! h
  have he (i : Fin 8) (v : Site) : y (i,v) = y (i,0) := by
    by_contra hn
    have hi : 3 ≤ loadAt y i := (pole_bounds _).1 ⟨v,0,hn⟩
    have h' := single_le_sum (f := loadAt y) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hj (t : Fin 7) : y (t.succ,0) = y (t.castSucc,0) := by
    by_contra hn
    have ht : linkCost y t = 3 := by
      simp [linkCost,road,he,jump,Ne.symm hn]
    have h' := single_le_sum (f := linkCost y) (fun _ _ => Nat.zero_le _) (mem_univ t)
    omega
  have hk (i : Fin 8) : y (i,0) = y (0,0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ t ih => exact (hj t).trans ih
  obtain ⟨⟨i,u⟩,⟨j,v⟩,hne⟩ := hy
  exact hne (((he i u).trans (hk i)).trans ((he j v).trans (hk j)).symm)

theorem pins_le (y : Town → Bool) (b : Bool) : minority (exposed pins y) b ≤ minority y b := by
  rw [minority_card,minority_card]
  apply card_le_card_of_injOn (fun w : Hub => side (pins w.2) w.1)
  · exact fun _ hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
  exact (show Function.Injective (fun w : Hub => side (pins w.2) w.1) by
    intro a b
    revert a b
    decide).injOn

theorem road_six (y : Town → Bool) {b : Bool} (h : 2 ≤ minority y b) :
    6 ≤ boundary road y + minority (exposed pins y) b := by
  by_cases h₂ : ∃ i, 2 ≤ minority (block y i) b
  · obtain ⟨i,hi⟩ := h₂
    exact (((pole_bounds _).2 b).2 hi).trans (focus y b i)
  push_neg at h₂
  have hw (i) : 3 * minority (block y i) b ≤ loadAt y i := by
    by_cases h₀ : minority (block y i) b = 0
    · simp [h₀]
    have h₁ : minority (block y i) b = 1 := by have := h₂ i; omega
    rw [h₁,mul_one]
    exact (pole_bounds _).1 (single_split (by simp [Site]) h₁)
  have hs := sum_le_sum (s := univ) fun i _ => hw i
  have he : minority y b = ∑ i, minority (block y i) b := by
    simp only [minority,Fintype.sum_prod_type,block]
  rw [← mul_sum,← he] at hs
  rw [road_sum]
  omega

theorem road_four (y : Town → Bool) {b : Bool} (h : 1 ≤ minority y b) :
    4 ≤ boundary road y + minority (exposed pins y) b := by
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ minority (block y i) b := by
    by_contra! hn
    have hm (i) : minority (block y i) b = 0 := Nat.lt_one_iff.mp (hn i)
    have he : minority y b = ∑ i, minority (block y i) b := by
      simp only [minority,Fintype.sum_prod_type,block]
    simp [he,hm] at h
  exact (((pole_bounds _).2 b).1 hi).trans (focus y b i)

theorem pin_cost {Y : Type} [DecidableEq Y] (f : Town → Y) :
    (changes pins f).card ≤ (changes road f).card := by
  by_cases hx : (changes pins f).Nonempty
  · obtain ⟨j,hj⟩ := hx
    let y (v : Town) := decide (f v = f (pins j).1)
    have hn : PathSubtour.Nonconstant y :=
      ⟨(pins j).2,(pins j).1,by simp [y,Ne.symm (mem_filter.mp hj).2]⟩
    have hi : changes road y ⊆ changes road f := by
      intro e he
      refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp he).2 ?_⟩
      simp [y,h]
    have hs := card_le_card hi
    rw [changes_bool] at hs
    have hl : (changes pins f).card ≤ 3 := by simpa using card_le_univ (changes pins f)
    exact hl.trans ((road_three y hn).trans hs)
  simp [not_nonempty_iff_eq_empty.mp hx]

#print axioms road_six
#print axioms road_four
#print axioms pin_cost

end
end RailBridge.OddRing
