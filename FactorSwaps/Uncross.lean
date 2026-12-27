import FactorSwaps.Sides
import Prescribed.Separators

/-!
# Differences of sets from several partitions

Keep one index for each original set. The replacements never increase
the number of separations of two specified vertices. Each vertex loses
memberships in pairs.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype I] {F H : I → Finset V}

def separations (F : I → Finset V) (u v : V) : ℕ :=
  ∑ i, jump (decide (u ∈ F i)) (decide (v ∈ F i))

def multiplicity (F : I → Finset V) (v : V) : ℕ :=
  (univ.filter fun i => v ∈ F i).card

omit [Fintype I] in
def Nested (F : I → Finset V) : Prop :=
  ∀ i j, Disjoint (F i) (F j) ∨ F i ⊆ F j ∨ F j ⊆ F i

theorem multiplicity_le (hs : ∀ i, H i ⊆ F i) (v : V) :
    multiplicity H v ≤ multiplicity F v :=
  card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,hs i (mem_filter.mp hi).2⟩

theorem kept_of_eq (hs : ∀ i, H i ⊆ F i) {v : V} (h : multiplicity H v = multiplicity F v)
    (i : I) (hv : v ∈ F i) : v ∈ H i := by
  have he : (univ.filter fun j => v ∈ H j) = (univ.filter fun j => v ∈ F j) :=
    eq_of_subset_of_card_le (fun j hj =>
      mem_filter.mpr ⟨mem_univ _,hs j (mem_filter.mp hj).2⟩) h.ge
  have hi : i ∈ univ.filter fun j => v ∈ H j := he.symm ▸ mem_filter.mpr ⟨mem_univ _,hv⟩
  exact (mem_filter.mp hi).2

theorem flat_of_zero {u v : V} (h : separations H u v = 0) (i : I) :
    u ∈ H i ↔ v ∈ H i := by
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_univ _)
  by_cases hu : u ∈ H i <;> by_cases hv : v ∈ H i <;> simp [jump,hu,hv] at he ⊢

theorem zero_of_flat {u v : V} (h : ∀ i, u ∈ H i ↔ v ∈ H i) : separations H u v = 0 :=
  sum_eq_zero fun i _ => by simp [jump,h i]

private theorem two_terms [DecidableEq I] {i j : I} (h : i ≠ j) (f : I → ℕ) :
    ∑ t, f t = f i + f j + ∑ t ∈ (univ.erase i).erase j, f t := by
  have hj := mem_erase.mpr ⟨h.symm,mem_univ j⟩
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj,add_assoc]

private theorem jump_diff (A B : Finset V) (u v : V) :
    jump (decide (u ∈ A \ B)) (decide (v ∈ A \ B)) +
    jump (decide (u ∈ B \ A)) (decide (v ∈ B \ A)) ≤
    jump (decide (u ∈ A)) (decide (v ∈ A)) + jump (decide (u ∈ B)) (decide (v ∈ B)) := by
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> by_cases hu' : u ∈ B <;>
    by_cases hv' : v ∈ B <;> simp [jump,hu,hv,hu',hv']

/-- The indices distinguish equal sets from different partitions. -/
theorem nested_differences (F : I → Finset V) (hn : ∀ i, (F i).Nonempty) :
    ∃ H : I → Finset V, Nested H ∧ (∀ i, (H i).Nonempty) ∧ (∀ i, H i ⊆ F i) ∧
      (∀ u v, separations H u v ≤ separations F u v) ∧
      ∀ v, multiplicity H v % 2 = multiplicity F v % 2 := by
  classical
  induction hsize : (∑ i, (F i).card) using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hl : Nested F
    · exact ⟨F,hl,hn,fun _ => Subset.rfl,fun _ _ => le_rfl,fun _ => rfl⟩
    unfold Nested at hl
    push_neg at hl
    obtain ⟨i,j,hd,hi,hj⟩ := hl
    have hne : i ≠ j := fun h => hi (h ▸ Subset.rfl)
    obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp hd
    obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp hi
    obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp hj
    let G (t : I) := if t = i then F i \ F j else if t = j then F j \ F i else F t
    have gi : G i = F i \ F j := by simp [G]
    have gj : G j = F j \ F i := by simp [G,hne.symm]
    have go (t) (ht : t ∈ (univ.erase i).erase j) : G t = F t := by
      simp [G,(mem_erase.mp ht).1,(mem_erase.mp (mem_erase.mp ht).2).1]
    have gn (t) : (G t).Nonempty := by
      unfold G
      split_ifs
      · exact ⟨a,mem_sdiff.mpr ⟨ha,ha'⟩⟩
      · exact ⟨b,mem_sdiff.mpr ⟨hb,hb'⟩⟩
      exact hn _
    have gs (t) : G t ⊆ F t := by
      by_cases he : t = i
      · rw [he,gi]; exact sdiff_subset
      by_cases hf : t = j
      · rw [hf,gj]; exact sdiff_subset
      simp [G,he,hf]
    have glt : ∑ t, (G t).card < n := by
      rw [← hsize]
      refine sum_lt_sum (fun t _ => card_le_card (gs t)) ⟨i,mem_univ _,?_⟩
      exact card_lt_card ⟨gs i,fun h => (mem_sdiff.mp (gi ▸ h hu)).2 hu'⟩
    obtain ⟨H,hH,hN,hS,hC,hP⟩ := ih _ glt G gn rfl
    refine ⟨H,hH,hN,fun t => (hS t).trans (gs t),fun x y => (hC x y).trans ?_,
      fun x => (hP x).trans ?_⟩
    · unfold separations
      rw [two_terms hne, two_terms hne,gi,gj]
      exact add_le_add (jump_diff _ _ _ _) (sum_le_sum fun t ht => by rw [go t ht])
    unfold multiplicity
    rw [card_filter,card_filter,two_terms hne,two_terms hne,gi,gj]
    have he := sum_congr (rfl : (univ.erase i).erase j = (univ.erase i).erase j)
      (fun t ht => show (if x ∈ G t then 1 else 0 : ℕ) =
        (if x ∈ F t then 1 else 0) by rw [go t ht])
    rw [he]
    by_cases hi : x ∈ F i <;> by_cases hj : x ∈ F j <;> simp [hi,hj]

#print axioms nested_differences

end
end RailBridge.FactorSwap
