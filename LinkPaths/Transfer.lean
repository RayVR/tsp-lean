import LinkPaths.TightGap
import LinkPaths.Drop
import Mathlib.Data.Finset.Basic

/-!
# Transfer of one mark between two feasible classes

A failed transfer has a tight set as witness.
The intersection and one decrease on the tight sets suffice.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E : Type} [DecidableEq E] {f : Finset E → ℕ}
    (hm : ∀ X Y Z : Finset E, X ⊆ Y → f (X ∪ Z) + f Y ≤ f X + f (Y ∪ Z))
    (ha : Antitone f) (hu : ∀ X Y, f X ≤ f (X ∪ Y) + Y.card)
    {A B D X Y : Finset E}

include hm in
private theorem square (A X Y : Finset E) :
    f (A ∪ X) + f (A ∪ Y) ≤ f (A ∪ (X ∩ Y)) + f (A ∪ (X ∪ Y)) := by
  have h := hm _ _ X (union_subset_union (Subset.rfl : A ⊆ A)
    (show X ∩ Y ⊆ Y from inter_subset_right))
  rwa [union_assoc A (X ∩ Y),union_eq_right.mpr inter_subset_left,union_assoc,
    union_comm Y X] at h

include hm ha hu in
/-- Change just one mark. All unmarked edges of D can change sides. -/
theorem transfer_mark
    (hb : ∀ X ⊆ D, f (A ∪ X) + f (B ∪ X) ≤ (D \ X).card)
    (hk : B.card < A.card) :
    ∃ e ∈ A, ∀ X ⊆ D, f (A.erase e ∪ X) + f (insert e B ∪ X) ≤ (D \ X).card := by
  classical
  by_contra! hn
  let T := D.powerset.filter fun X => f (A ∪ X) + f (B ∪ X) = (D \ X).card
  let d (X : Finset E) : ℤ := (f (B ∪ X) : ℤ) - f (A ∪ X)
  have ht (X) : X ∈ T ↔ X ⊆ D ∧ f (A ∪ X) + f (B ∪ X) = (D \ X).card := by
    simp [T]
  have H (X) (hx : X ∈ T) (Y) (hy : Y ∈ T) :
      X ∪ Y ∈ T ∧ X ∩ Y ∈ T ∧ d (X ∪ Y) + d (X ∩ Y) = d X + d Y ∧
      f (A ∪ X) + f (A ∪ Y) = f (A ∪ (X ∩ Y)) + f (A ∪ (X ∪ Y)) := by
    obtain ⟨h₁,hx⟩ := (ht X).mp hx
    obtain ⟨h₂,hy⟩ := (ht Y).mp hy
    have hi : X ∩ Y ⊆ D := inter_subset_left.trans h₁
    have h₃ := union_subset h₁ h₂
    have hp := hb _ hi
    have hq := hb _ h₃
    rw [ht,ht]
    have h₄ := square hm A X Y
    have h₅ := square hm B X Y
    have hm' := card_union_add_card_inter X Y
    have h₆ := card_le_card h₁
    have h₇ := card_le_card h₂
    have h₈ := card_le_card h₃
    have h₉ := card_le_card hi
    rw [card_sdiff h₁] at hx
    rw [card_sdiff h₂] at hy
    rw [card_sdiff hi] at hp
    rw [card_sdiff h₃] at hq
    simp only [d,card_sdiff hi,card_sdiff h₃]
    exact ⟨⟨h₃,by omega⟩,⟨hi,by omega⟩,by omega,by omega⟩
  have hD : D ∈ T ∧ d D = 0 := by
    have h := hb D Subset.rfl
    simp only [sdiff_self,bot_eq_empty,card_empty] at h
    rw [ht]
    simp only [d,sdiff_self,bot_eq_empty,card_empty]
    exact ⟨⟨Subset.rfl,by omega⟩,by omega⟩
  have witness (e) (he : e ∈ A) : ∃ Z ∈ T, f (A ∪ Z) < f (A.erase e ∪ Z) ∧
      f (insert e (B ∪ Z)) = f (B ∪ Z) := by
    obtain ⟨Z,hz,h⟩ := hn e he
    rw [insert_union] at h
    have h₁ := hb Z hz
    have h₂ := ha (subset_insert e (B ∪ Z))
    have h₃ := hu (A.erase e ∪ Z) {e}
    rw [union_right_comm,union_comm _ {e},← insert_eq,insert_erase he,card_singleton] at h₃
    exact ⟨Z,(ht Z).mpr ⟨hz,by omega⟩,by omega,by omega⟩
  obtain ⟨W,hw,hmin⟩ := exists_min_image T card ⟨D,hD.1⟩
  have hW (Z) (hz : Z ∈ T) : W ⊆ Z :=
    inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (hmin _ (H _ hw _ hz).2.1))
  have hp : f (A ∪ W) + A.card ≤ f W := by
    suffices h : ∀ e ∈ A, f (A ∪ W) < f (A.erase e ∪ W) by
      simpa using remove_cost hm (Subset.rfl : A ⊆ A) h Subset.rfl
    intro e he
    obtain ⟨Z,hz,he',_⟩ := witness _ he
    simpa [sdiff_singleton_eq_erase,Nat.add_one_le_iff] using remove_cost hm (singleton_subset_iff.mpr he)
      (by simpa using he') (hW _ hz)
  have hq := hu W B
  rw [union_comm W] at hq
  have hd : d (W ∪ D) < d W := by
    rw [union_eq_right.mpr ((ht _).mp hw).1,hD.2]
    unfold d
    omega
  obtain ⟨X,hx,Y,hy,hd,hs⟩ := tight_gap
    (fun x hx y hy => (H x hx y hy).imp_right fun h => ⟨h.1,h.2.1⟩)
    ⟨W,hw,D,hD.1,hd⟩
  have he (e) (he : e ∈ A) :
      f (insert e (B ∪ X)) = f (B ∪ X) ∨ f (A ∪ Y) < f (A.erase e ∪ Y) := by
    obtain ⟨Z,hz,he',he''⟩ := witness _ he
    rcases hs _ hz with h|h
    · left
      simpa [← insert_eq,union_comm _ {e}] using
        add_free hm ha (union_subset_union (Subset.rfl : B ⊆ B) h)
          (K := {e}) (by simpa using he'')
    right
    have h₁ := remove_cost hm (singleton_subset_iff.mpr he) (by simpa using he') h
    simpa [sdiff_singleton_eq_erase,Nat.add_one_le_iff] using h₁
  have hn := compare_drop hm ha hu he
  have hh := (H X hx Y hy).2.2.2
  unfold d at hd
  omega

#print axioms transfer_mark

end
end RailBridge.Precolor
