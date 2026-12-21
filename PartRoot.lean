import PartCounts
import MarkedSplice

/-!
# A component label at a root of degree two

A label that respects the edges away from the root has a unique extension
to the two root edges. The extension uses an existing label.
-/

namespace RailBridge.PairRank
open Finset Paired
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {S : Finset E} {r : V}

omit [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq V] in
private theorem last_edge (hS : EvenState g S) (f : Option V → I) (e : E) (he : e ∈ S)
    (hf : ∀ a ∈ S, a ≠ e → f (g a).1 = f (g a).2) : Flat g S f := by
  classical
  intro a ha
  by_cases h : a = e
  · subst a
    let b (v : Option V) : ZMod 2 := if f v = f (g e).2 then 1 else 0
    have hz := hS b
    rw [sum_eq_single_of_mem e he] at hz
    · by_contra hn
      simp [b,hn] at hz
    · intro d hd hne
      have hb : b (g d).1 = b (g d).2 := by simp only [b,hf d hd hne]
      rw [hb]
      exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  · exact hf a ha h

omit [Fintype V] in
theorem Flat.extend (hS : EvenState g S) (hd : (S ∩ star g none).card = 2)
    {a : V → I} (ha : Flat (interior g r) S a) :
    ∃ w : V, Flat g S (Option.elim' (a w) a) := by
  obtain ⟨d,e,hde,hset⟩ := card_eq_two.mp hd
  have hd' : d ∈ star g none := (mem_inter.mp
    (show d ∈ S ∩ star g none by rw [hset]; simp)).2
  have he : e ∈ S := (mem_inter.mp
    (show e ∈ S ∩ star g none by rw [hset]; simp)).1
  obtain ⟨w,hw⟩ : ∃ w : V, (g d = (none,some w)) ∨ (g d = (some w,none)) := by
    rcases h : g d with ⟨_|i,_|j⟩ <;> simp [Paired.star,h] at hd' ⊢
  let b := Option.elim' (a w) a
  refine ⟨w,last_edge hS b e he ?_⟩
  · intro x hx hne
    by_cases hh : x ∈ star g none
    · have hm := mem_inter.mpr (show x ∈ S ∧ x ∈ star g none from ⟨hx,hh⟩)
      rw [hset,mem_insert,mem_singleton] at hm
      have hxd := hm.resolve_right hne
      rw [hxd]
      rcases hw with h|h <;> rw [h] <;> rfl
    · have h := ha x hx
      rcases hu : g x with ⟨_|i,_|j⟩ <;> simp [Paired.star,hu,Paired.interior,b] at hh h ⊢
      exact h

theorem extend_root (hS : EvenState g S) (hd : (S ∩ star g none).card = 2)
    {l : V → I} {a : V → V} (ha : Respects (interior g r) l S a) :
    ∃ b : Option V → V, Respects g (Option.map l) S b ∧ deficit b = deficit a := by
  obtain ⟨w,hw⟩ := Flat.extend hS hd ha.1
  let b := Option.elim' (a w) a
  refine ⟨b,⟨hw,?_⟩,?_⟩
  · rintro (_|v) (_|w) h <;> simp [b] at h ⊢
    exact ha.2 v w h
  · have hi : univ.image b = univ.image a := by
      ext z
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨_|v,rfl⟩
        · exact ⟨w,rfl⟩
        · exact ⟨v,rfl⟩
      · rintro ⟨v,rfl⟩
        exact ⟨some v,rfl⟩
    unfold deficit
    rw [hi]

variable [Fintype I] [DecidableEq I]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem evenCount_option (l : V → I) : evenCount (Option.map l) = evenCount l := by
  classical
  have hs (i : I) : (univ.filter fun v => Option.map l v = some i) =
      (univ.filter (fun v => l v = i)).image some := by
    ext v
    cases v <;> simp
  have hn : (univ.filter fun v => Option.map l v = none) = {none} := by
    ext v
    cases v <;> simp
  unfold evenCount
  conv_rhs => rw [card_filter]
  rw [card_filter,Fintype.sum_option]
  simp only [hn,card_singleton,hs,card_image_of_injective _ (Option.some_injective V)]
  simp

#print axioms Flat.extend
#print axioms extend_root
#print axioms evenCount_option
end
end RailBridge.PairRank
