import DeficitPartition
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Order.Monotone.Basic

/-!
# Rank decreases from the status of the individual marks

Use a supermodular integer deficit. An essential mark increases the
deficit on removal. Each mark can save at most one unit.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E : Type} [DecidableEq E] {f : Finset E → ℕ}
    (hm : ∀ X Y Z : Finset E, X ⊆ Y → f (X ∪ Z) + f Y ≤ f X + f (Y ∪ Z))
    (ha : Antitone f) (hu : ∀ X Y, f X ≤ f (X ∪ Y) + Y.card)
    {A B D X Y : Finset E}

include hm in
theorem remove_cost {K : Finset E} (hk : K ⊆ A)
    (he : ∀ e ∈ K, f (A ∪ Y) < f (A.erase e ∪ Y)) (h : X ⊆ Y) :
    f (A ∪ X) + K.card ≤ f ((A \ K) ∪ X) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert e K hn ih =>
    have heA := hk (mem_insert_self _ _)
    have hi := ih ((subset_insert e _).trans hk)
      (fun u hu => he u (mem_insert_of_mem hu))
    have hh := he e (mem_insert_self _ _)
    have hs : A \ insert e K ⊆ A.erase e := by
      intro i hi
      simp only [mem_sdiff,mem_insert,mem_erase] at hi ⊢
      tauto
    have hx := hm _ _ {e} (union_subset_union hs h)
    have heq : insert e (A \ insert e K) = A \ K := by
      ext i
      by_cases hit : i = e <;> simp [hit,heA,hn]
    rw [union_right_comm,union_right_comm (A.erase e),union_comm _ {e},← insert_eq,heq,
      union_comm _ {e},← insert_eq,insert_erase heA] at hx
    rw [card_insert_of_not_mem hn]
    omega

include hm ha in
theorem add_free {K : Finset E} (h : X ⊆ Y)
    (he : ∀ e ∈ K, f (insert e X) = f X) : f (Y ∪ K) = f Y := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert e K hn ih =>
    have hh := ih (fun u hu => he u (mem_insert_of_mem hu))
    have hv := hm _ _ {e} (h.trans (show Y ⊆ Y ∪ K from subset_union_left))
    rw [union_comm _ {e},← insert_eq,he e (mem_insert_self _ _),union_comm _ {e},
      ← insert_eq] at hv
    rw [union_insert]
    exact le_antisymm ((ha (subset_insert _ _)).trans hh.le) (by omega)

include hm ha hu in
/-- Each mark is free on the second side or necessary on the first.
Compare the two rank decreases at opposite sides of a square. -/
theorem compare_drop
    (he : ∀ e ∈ A, f (insert e (B ∪ X)) = f (B ∪ X) ∨
      f (A ∪ Y) < f (A.erase e ∪ Y)) :
    f (B ∪ X) + f (A ∪ Y) ≤ f (B ∪ (X ∪ Y)) + f (A ∪ (X ∩ Y)) := by
  let K := A.filter fun e => f (A ∪ Y) < f (A.erase e ∪ Y)
  let L := A \ K
  have hk : K ⊆ A := filter_subset _ _
  have hL : ∀ e ∈ L, f (insert e (B ∪ X)) = f (B ∪ X) := by
    intro e h
    obtain ⟨ha',hn⟩ := mem_sdiff.mp h
    exact (he e ha').resolve_right (fun ht => hn (mem_filter.mpr ⟨ha',ht⟩))
  have h₁ := remove_cost hm hk (fun _ h => (mem_filter.mp h).2)
    (show Y ⊆ Y from Subset.rfl)
  have h₂ := hu (L ∪ X ∩ Y) K
  have h₃ := hm _ _ Y (show L ∪ X ∩ Y ⊆ B ∪ X ∪ L from
    union_subset subset_union_right (inter_subset_left.trans
      (subset_union_right.trans subset_union_left)))
  rw [add_free hm ha Subset.rfl hL] at h₃
  rw [union_right_comm (B ∪ X),add_free hm ha subset_union_left hL,union_assoc B X,
    union_assoc L,union_eq_right.mpr inter_subset_right] at h₃
  rw [union_right_comm,show L ∪ K = A from sdiff_union_of_subset hk] at h₂
  change f (A ∪ Y) + K.card ≤ f (L ∪ Y) at h₁
  omega

#print axioms compare_drop

end
end RailBridge.Precolor
