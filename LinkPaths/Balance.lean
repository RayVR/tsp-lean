import LinkPaths.Transfer
import BridgeExchange
import Mathlib.Data.Fintype.Pi

/-!
# Balance marked edges in connected spanning classes

Change one marked edge at a time. The unmarked edges in the
two classes can move with no change to the other classes.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}

/-- The marked edges are A and B. The edges of D form the common reserve.
One edge can move from the larger set to the smaller one. -/
theorem transfer_edge {A B D L : Finset E} (hl : L ⊆ D)
    (hx : Connected g (A ∪ L)) (hy : Connected g (B ∪ (D \ L))) (hk : B.card < A.card) :
    ∃ e ∈ A, ∃ K ⊆ D, Connected g (A.erase e ∪ K) ∧
      Connected g (insert e B ∪ (D \ K)) := by
  classical
  have hg := connected_mono hx (subset_univ _)
  let w : E → ℝ := fun _ => 1
  choose F hF hc using fun X => fee_attained (w := w) (X := X) hg
  let f (X) := (F X).card
  have hf (X) : (f X : ℝ) = fee g w X := by rw [hc]; simp [f,w]
  have le (X Y) (h : Connected g (X ∪ Y)) : f X ≤ Y.card := by
    suffices (f X : ℝ) ≤ (Y.card : ℝ) by exact_mod_cast this
    rw [hf]
    simpa [w] using fee_le (w := w) hg h
  have ha : Antitone f := fun X Y h => le Y (F X)
    (connected_mono (hF X) (union_subset_union h Subset.rfl))
  have hu (X Y) : f X ≤ f (X ∪ Y) + Y.card := by
    have he := le X (Y ∪ F (X ∪ Y)) (by rw [← union_assoc]; exact hF _)
    exact he.trans ((card_union_le _ _).trans (le_of_eq (Nat.add_comm _ _)))
  have hm (X Y Z) (h : X ⊆ Y) : f (X ∪ Z) + f Y ≤ f X + f (Y ∪ Z) := by
    have ht := fee_union (w := w) hg X Y Z h
    simp only [← hf] at ht
    exact_mod_cast ht
  have hb (X) (_ : X ⊆ D) : f (A ∪ X) + f (B ∪ X) ≤ (D \ X).card := by
    have he : (D \ X) \ L = (D \ L) \ X := by ext; simp; tauto
    have hi : (D \ X) ∩ L = L \ X := by
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hl h.1,h.2⟩,h.1⟩⟩
    have hs := card_sdiff_add_card_inter (D \ X) L
    rw [he,hi,add_comm] at hs
    rw [← hs]
    apply Nat.add_le_add
    · exact le _ _ (connected_mono hx (by intro i hi; simp only [mem_union,mem_sdiff] at hi ⊢; tauto))
    exact le _ _ (connected_mono hy (by intro i hi; simp only [mem_union,mem_sdiff] at hi ⊢; tauto))
  obtain ⟨e,he,h⟩ := transfer_mark hm ha hu hb hk
  have hmod (C X Y Z) (h : X ⊆ Y) :
      f (C ∪ (X ∪ Z)) + f (C ∪ Y) ≤ f (C ∪ X) + f (C ∪ (Y ∪ Z)) := by
    simpa only [union_assoc] using hm _ _ Z (union_subset_union (Subset.rfl : C ⊆ C) h)
  obtain ⟨K,hK,h₁,h₂⟩ := deficit_partition D (fun X => f (A.erase e ∪ X))
    (fun X => f (insert e B ∪ X)) (hmod _) (hmod _) h
  have hz (X) (h : f X = 0) : Connected g X := by
    have h₀ : F X = ∅ := card_eq_zero.mp h
    simpa only [h₀,union_empty] using hF X
  exact ⟨e,he,K,hK,hz _ h₁,hz _ h₂⟩

#print axioms transfer_edge

variable {I : Type} [DecidableEq I] {p : E → I} {a b : I}
    {M : Finset E}

theorem shift_color
    (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hi : (M.filter fun e => p e = b).card < (M.filter fun e => p e = a).card) :
    ∃ q : E → I, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      (M.filter fun e => q e = a).card + 1 = (M.filter fun e => p e = a).card ∧
      (M.filter fun e => q e = b).card = (M.filter fun e => p e = b).card + 1 ∧
      ∀ i, i ≠ a → i ≠ b → (M.filter fun e => q e = i) = (M.filter fun e => p e = i) := by
  have h : a ≠ b := by rintro rfl; exact (lt_irrefl _ hi)
  let A := M.filter fun e => p e = a
  let B := M.filter fun e => p e = b
  let L := Mᶜ.filter fun e => p e = a
  let D := L ∪ Mᶜ.filter fun e => p e = b
  have ha : Connected g (A ∪ L) := by
    apply connected_mono (hp a)
    intro e he
    by_cases hv : e ∈ M <;> simp [A,L,hv,(mem_filter.mp he).2]
  have hb : Connected g (B ∪ (D \ L)) := by
    apply connected_mono (hp b)
    intro e he
    by_cases hv : e ∈ M <;> simp [B,D,L,hv,(mem_filter.mp he).2,h.symm]
  obtain ⟨t,ht,K,hK,h₁,h₂⟩ := transfer_edge (show L ⊆ D from subset_union_left) ha hb hi
  obtain ⟨htm,hta⟩ := mem_filter.mp ht
  have mn (e) (he : e ∈ M) : e ∉ D := by simp [D,L,he]
  let q e := if e ∈ D then (if e ∈ K then a else b) else if e = t then b else p e
  have eq (e) (he : e ∈ M) : q e = if e = t then b else p e := if_neg (mn e he)
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i
    rcases eq_or_ne i a with rfl|hia
    · apply connected_mono h₁
      intro e he
      rcases mem_union.mp he with he|he
      · obtain ⟨hn,he⟩ := mem_erase.mp he
        obtain ⟨hm,hp⟩ := mem_filter.mp he
        simp [eq e hm,hn,hp]
      simp [q,hK he,he]
    rcases eq_or_ne i b with rfl|hib
    · apply connected_mono h₂
      intro e he
      rcases mem_union.mp he with he|he
      · rcases mem_insert.mp he with rfl|he
        · simp [eq _ htm]
        obtain ⟨hm,hp⟩ := mem_filter.mp he
        simp [eq e hm,hp]
      simp [q,(mem_sdiff.mp he).1,(mem_sdiff.mp he).2]
    apply connected_mono (hp i)
    intro e he
    have hv := (mem_filter.mp he).2
    have hd : e ∉ D := by simp [D,L,hv,hia,hib]
    have hn : e ≠ t := by rintro rfl; exact hia (hv.symm.trans hta)
    simp [q,hd,hn,hv]
  · have he : (M.filter fun e => q e = a) = A.erase t := by
      ext e
      by_cases hv : e ∈ M
      · by_cases hn : e = t <;> simp [A,eq e hv,eq t htm,hn,hv,h.symm]
      simp [A,hv]
    rw [he]
    exact card_erase_add_one ht
  · have he : (M.filter fun e => q e = b) = insert t B := by
      ext e
      by_cases hn : e = t
      · subst e
        simp [htm,eq _ htm]
      by_cases hv : e ∈ M <;> simp [q,B,D,L,hv,hn]
    rw [he]
    exact card_insert_of_not_mem (show t ∉ B by simp [B,hta,h])
  intro i ha hb
  refine filter_congr fun e he => ?_
  by_cases hn : e = t <;> simp [eq e he,eq t htm,hn,ha.symm,hb.symm,hta]

#print axioms shift_color

variable [Fintype I]

/-- A prescribed set can have counts that differ by at most one.
Connectivity is required for all the classes. -/
theorem equitable (M : Finset E)
    (hp : ∀ i, Connected g (univ.filter fun e => p e = i)) :
    ∃ q : E → I, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      ∀ a b, (M.filter fun e => q e = a).card ≤ (M.filter fun e => q e = b).card + 1 := by
  classical
  let L := univ.filter fun q : E → I => ∀ i, Connected g (univ.filter fun e => q e = i)
  let f (q : E → I) i := (M.filter fun e => q e = i).card ^ 2
  obtain ⟨q,hq,hm⟩ := exists_min_image L (fun q => ∑ i, f q i)
    ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  refine ⟨q,(mem_filter.mp hq).2,?_⟩
  intro a b
  by_contra! he
  have hn : b ≠ a := by rintro rfl; omega
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := shift_color (mem_filter.mp hq).2 (Nat.lt_of_succ_lt he)
  have hv := hm r (mem_filter.mpr ⟨mem_univ _,hr⟩)
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hn,mem_univ _⟩
  have hx : (∑ i ∈ (univ.erase a).erase b, f q i) =
      ∑ i ∈ (univ.erase a).erase b, f r i := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi,hi'⟩ := mem_erase.mp hi
    rw [show f r i = f q i by simp only [f,h₃ i (mem_erase.mp hi').1 hi]]
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ (f r) (mem_univ a),
    ← sum_erase_add _ _ hb,← sum_erase_add _ (f r) hb,hx] at hv
  rw [add_assoc,add_assoc (∑ i ∈ (univ.erase a).erase b, f r i) (f r b)] at hv
  have ht := Nat.le_of_add_le_add_left hv
  simp only [f,← h₁,h₂] at ht
  rw [← h₁] at he
  nlinarith

#print axioms equitable

end
end RailBridge.Precolor
