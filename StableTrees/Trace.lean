import StableTrees.Fill

/-!
# Parity under a map of vertices

A face with one repeated label has two deletions that remove this repetition.
The contributions cancel in the binary boundary.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

variable {E I : Type} [DecidableEq E] [DecidableEq I] {p : E → I}
    {S : Finset E} {T : Finset I} {i : I}

private theorem erase_image_eq {a b : E} (ha : a ∈ S) (hb : b ∈ S)
    (hne : a ≠ b) (he : p a = p b) : (S.erase a).image p = S.image p := by
  refine Subset.antisymm (image_subset_image (erase_subset _ _)) ?_
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  rcases eq_or_ne u a with rfl|h
  · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hne.symm,hb⟩,he.symm⟩
  exact mem_image_of_mem p (mem_erase.mpr ⟨h,hu⟩)

private theorem repeat_zero (hs : S.card = T.card) (hi : i ∈ T)
    (ha : ¬Set.InjOn p (S : Set E)) (u : ZMod 2) :
    (∑ v ∈ S, if (S.erase v).image p = T.erase i then u else 0) = 0 := by
  unfold Set.InjOn at ha
  push_neg at ha
  obtain ⟨a,ha,b,hb,he,hne⟩ := ha
  have hin : ({a,b} : Finset E) ⊆ S :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have hskip (x : E) (hx : x ∈ S) (hx' : x ∉ ({a,b} : Finset E)) :
      (S.erase x).image p ≠ T.erase i := by
    intro h
    have hj : Set.InjOn p (S.erase x : Finset E) := card_image_iff.mp (by
      rw [h,card_erase_of_mem hx,card_erase_of_mem hi,hs])
    simp only [mem_insert,mem_singleton,not_or] at hx'
    exact hne (hj (mem_erase.mpr ⟨Ne.symm hx'.1,ha⟩)
      (mem_erase.mpr ⟨Ne.symm hx'.2,hb⟩) he)
  rw [← sum_subset hin (fun x hx h => if_neg (hskip x hx h)), sum_pair hne,
    erase_image_eq ha hb hne he, erase_image_eq hb ha hne.symm he.symm,CharTwo.add_self_eq_zero]

private theorem trace_face (hs : S.card = T.card) (hp : S.image p ⊆ T) (hi : i ∈ T)
    (u : ZMod 2) :
    (∑ v ∈ S, if (S.erase v).image p = T.erase i then u else 0) =
      if S.image p = T then u else 0 := by
  by_cases he : S.image p = T
  · have hj : Set.InjOn p (S : Set E) := card_image_iff.mp (by rw [he,hs])
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (he.symm ▸ hi : i ∈ S.image p)
    have hi' : (S.erase v).image p = T.erase (p v) := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro a ha
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        exact mem_erase.mpr ⟨fun hz => (mem_erase.mp hb).1
          (hj (mem_of_mem_erase hb) hv hz),hp (mem_image_of_mem p (mem_of_mem_erase hb))⟩
      · have hj' : Set.InjOn p (S.erase v : Finset E) :=
          fun _ ha _ hb => hj (mem_of_mem_erase ha) (mem_of_mem_erase hb)
        rw [card_image_iff.mpr hj',card_erase_of_mem hi,card_erase_of_mem hv,hs]
    rw [if_pos he, sum_eq_single_of_mem v hv, if_pos hi']
    intro a _ hav
    apply if_neg
    intro hf
    have hz : p v ∈ (S.erase a).image p := mem_image_of_mem p (mem_erase.mpr ⟨hav.symm,hv⟩)
    exact not_mem_erase _ _ (hf ▸ hz)
  rw [if_neg he]
  exact repeat_zero hs hi (fun hj => he (eq_of_subset_of_card_le hp (by
    rw [card_image_iff.mpr hj,hs]))) _

variable [Fintype E]

/-- Sum the coefficients of the faces with this set of labels. -/
def tally (p : E → I) (T : Finset I) (c : Chains E) : ZMod 2 :=
  ∑ S, if S.image p = T then c S else 0

private theorem swap_sum (v : E) (f : Finset E → ZMod 2) :
    (∑ S : Finset E, if v ∈ S then 0 else f S) =
      ∑ S : Finset E, if v ∈ S then f (S.erase v) else 0 := by
  rw [← sum_filter,show (∑ S : Finset E, if v ∈ S then 0 else f S) =
    ∑ S : Finset E, if v ∉ S then f S else 0 by simp, ← sum_filter]
  refine sum_bij' (fun S _ => insert v S) (fun S _ => S.erase v)
    (by simp) (by simp) ?_ ?_ ?_
  · exact fun S h => erase_insert (mem_filter.mp h).2
  · exact fun S h => insert_erase (mem_filter.mp h).2
  · exact fun S h => by rw [erase_insert (mem_filter.mp h).2]

theorem tally_bd {c : Chains E} (hi : i ∈ T)
    (hc : Supported (fun S => S.image p ⊆ T) T.card c) :
    tally p (T.erase i) (bd c) = tally p T c := by
  unfold tally
  have ifsum (h : Prop) [Decidable h] (f : E → ZMod 2) :
      (if h then ∑ x, f x else 0) = ∑ x, if h then f x else 0 := by
    rw [sum_ite_irrel, sum_const_zero]
  simp_rw [bd_apply, ifsum]
  have hv (v : E) :
      (∑ S : Finset E,
        if S.image p = T.erase i then if v ∈ S then 0 else c (insert v S) else 0) =
        ∑ S : Finset E, if v ∈ S then
          if (S.erase v).image p = T.erase i then c S else 0 else 0 := by
    have h := swap_sum v (fun S => if S.image p = T.erase i then c (insert v S) else 0)
    convert h using 1
    · refine sum_congr rfl fun S _ => ?_
      split_ifs <;> rfl
    · refine sum_congr rfl fun S _ => ?_
      by_cases hS : v ∈ S <;> simp [hS,insert_erase]
  rw [sum_comm]
  simp_rw [hv]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_ite_mem,univ_inter]
  by_cases hs : c S = 0
  · simp [hs]
  exact trace_face (hc _ hs).2 (hc _ hs).1 hi _


end
end RailBridge.StableTrees
