import TreeDiameter
import TreeMetric
import ShortTrees

/-!
# The lengths of internal paths and leaf edges

The two endpoints each supply one leaf multiplicity.
A missing leaf can receive a full period without a change of slack.
-/

namespace HalfCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def leaf (r a : V) : Finset V := if a = r then ({a} : Finset V)ᶜ else {a}

private theorem leaf_injective (hn : 3 ≤ Fintype.card V) (r : V) :
    Function.Injective (leaf r) := by
  intro a b he
  have hc := congrArg Finset.card he
  by_cases ha : a = r <;> by_cases hb : b = r <;>
    simp [leaf,ha,hb,card_compl] at he hc ⊢
  all_goals first | assumption | omega

private theorem leaf_small (r a : V) : ¬large (leaf r a) := by
  by_cases ha : a = r <;> simp [large,leaf,ha]

private theorem leaf_of_small (r : V) (S : Finset V)
    (hh : S.Nonempty ∧ r ∉ S) (h : ¬large S) :
    ∃ v, S = leaf r v := by
  have hp := proper_shape S ⟨hh.1,fun e => hh.2 (e.symm ▸ mem_univ r)⟩
  rcases hp with hs|hs|hs
  · obtain ⟨v,rfl⟩ := card_eq_one.mp hs
    exact ⟨v,by simp [leaf,show v ≠ r by rintro rfl; exact hh.2 (mem_singleton_self _)]⟩
  · obtain ⟨v,hv⟩ := card_eq_one.mp hs
    have hrv : r = v := mem_singleton.mp (hv ▸ mem_compl.mpr hh.2)
    exact ⟨r,by simp [leaf,hrv,← hv]⟩
  exact (h hs).elim

theorem leaf_lengths (hn : 3 ≤ Fintype.card V) (r : V)
    [DecidablePred (large (V := V))] (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ r ∉ S) (a b : V) (hab : a ≠ b) :
    lengthSum M a b = lengthSum (M.filter large) a b +
      M.count (leaf r a) + M.count (leaf r b) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons S M ih =>
    have ht := ih (fun T hT => hm T (by simp [hT]))
    have hs := hm S (by simp)
    rw [lengthSum_cons,ht,Multiset.filter_cons,Multiset.count_cons,Multiset.count_cons]
    by_cases hl : large S
    · have hne (v : V) : leaf r v ≠ S := fun e => leaf_small r v (e.symm ▸ hl)
      simp [hl,hne,add_assoc]
    obtain ⟨v,rfl⟩ := leaf_of_small r S hs hl
    have hstep : across (leaf r v) a b = across {v} a b := by
      unfold leaf
      split
      · exact across_compl _ _ _
      rfl
    rw [hstep,across_singleton hab]
    simp only [if_neg hl,zero_add,(leaf_injective hn r).eq_iff]
    omega

omit [Fintype V] in
theorem length_card (M : Multiset (Finset V)) (a b : V) :
    lengthSum M a b ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [lengthSum]
  | cons S M ih =>
    rw [lengthSum_cons,Multiset.card_cons]
    have h : across S a b ≤ 1 := by unfold across; split <;> simp
    omega

theorem large_diameter [DecidablePred (large (V := V))]
    {k : ℕ} (hk : 0 < k) (r : V) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ r ∉ S)
    (hc : ∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hl : ∀ S, large S → M.count S < k) (a b : V) :
    lengthSum (M.filter large) a b ≤ (Fintype.card V - 3) * k := by
  have hle := Multiset.filter_le large M
  have h := depth_range (k := k) (d := 1) r (M.filter large)
    (fun S hs => (hm S (Multiset.mem_of_le hle hs)).2)
    (fun A ha B hb => hc A (Multiset.mem_of_le hle ha) B (Multiset.mem_of_le hle hb))
    (fun _ hs => (Multiset.mem_filter.mp hs).2)
    (fun S => by
      rw [Multiset.count_filter]
      split
      · exact hl S (by assumption)
      exact hk) a b
  simpa [Nat.sub_sub] using h

theorem leaf_count (hn : 3 ≤ Fintype.card V) (r : V)
    [DecidablePred (large (V := V))] (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ r ∉ S) :
    M.card = (M.filter large).card + ∑ a, M.count (leaf r a) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons S M ih =>
    have ht := ih (fun T hT => hm T (by simp [hT]))
    have hs := hm S (by simp)
    rw [Multiset.card_cons,ht,Multiset.filter_cons]
    simp_rw [Multiset.count_cons,sum_add_distrib]
    by_cases hl : large S
    · have hne (v : V) : leaf r v ≠ S := fun e => leaf_small r v (e.symm ▸ hl)
      simp [hl,hne]
      omega
    obtain ⟨v,rfl⟩ := leaf_of_small r S hs hl
    simp [hl,(leaf_injective hn r).eq_iff,add_assoc]

#print axioms leaf_count
#print axioms leaf_lengths
#print axioms large_diameter
end
end HalfCuts
