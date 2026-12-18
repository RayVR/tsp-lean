import SplitPrices

/-!
# Uncross split distances

Replace two sets that cross by their intersection and their union.
This keeps the parity of each distance. It decreases the total
distance and cannot increase a price after the parity correction.
-/

namespace HalfCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem at_pair (A B : Finset V) (a b : V) :
    across A a b + across B a b =
      across (A ∩ B) a b + across (A ∪ B) a b +
      (if (a ∈ A ∧ a ∉ B ∧ b ∈ B ∧ b ∉ A) ∨
          (b ∈ A ∧ b ∉ B ∧ a ∈ B ∧ a ∉ A) then 2 else 0) := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    by_cases hc : a ∈ B <;> by_cases hd : b ∈ B <;>
    simp [across,ha,hb,hc,hd]

/-- A set can occur more than one time in the new family. -/
theorem uncross (r : V) (L : Multiset (Finset V))
    (hn : ∀ S ∈ L, S.Nonempty ∧ r ∉ S) :
    ∃ K : Multiset (Finset V), K.card = L.card ∧
      (∀ S ∈ K, S.Nonempty ∧ r ∉ S) ∧
      (∀ A ∈ K, ∀ B ∈ K, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      (∀ i, lengthSum K r i = lengthSum L r i) ∧
      (∀ a b, lengthSum K a b % 2 = lengthSum L a b % 2) ∧
      ∀ a b, lengthSum K a b ≤ lengthSum L a b := by
  induction ht : (∑ a, ∑ b, lengthSum L a b) using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A
    · exact ⟨L,rfl,hn,hl,fun _ => rfl,fun _ _ => rfl,fun _ _ => le_rfl⟩
    push_neg at hl
    obtain ⟨A,hA,B,hB,hI,hab,hba⟩ := hl
    obtain ⟨u,hu,hv⟩ := Finset.not_subset.mp hab
    obtain ⟨v,hw,hz⟩ := Finset.not_subset.mp hba
    obtain ⟨t,h1,h2⟩ := not_disjoint_iff.mp hI
    have hne : B ≠ A := fun h => hv (h.symm ▸ hu)
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hA
    obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hB).resolve_left hne)
    let D := (A ∩ B) ::ₘ (A ∪ B) ::ₘ N
    have hd (S) (hS : S ∈ D) : S.Nonempty ∧ r ∉ S := by
      have hra := (hn A hA).2
      have hrb := (hn B hB).2
      rcases Multiset.mem_cons.mp hS with rfl | hS
      · exact ⟨⟨t,mem_inter.mpr ⟨h1,h2⟩⟩,by simp [hra]⟩
      rcases Multiset.mem_cons.mp hS with rfl | hS
      · exact ⟨⟨u,mem_union_left _ hu⟩,by simp [hra,hrb]⟩
      exact hn S (by simp [hS])
    have hp (a b : V) : lengthSum D a b % 2 =
        lengthSum (A ::ₘ B ::ₘ N) a b % 2 ∧
        lengthSum D a b ≤ lengthSum (A ::ₘ B ::ₘ N) a b := by
      have heq := at_pair A B a b
      simp only [D,lengthSum_cons]
      split at heq <;> omega
    have hs : lengthSum D u v < lengthSum (A ::ₘ B ::ₘ N) u v := by
      simp [D,across,hu,hv,hw,hz]
      omega
    have hlt : (∑ a, ∑ b, lengthSum D a b) < n := by
      rw [← ht]
      refine sum_lt_sum (fun a _ => sum_le_sum (fun b _ => (hp a b).2)) ⟨u,mem_univ _,?_⟩
      exact sum_lt_sum (fun b _ => (hp u b).2) ⟨v,mem_univ _,hs⟩
    have hroot (i) : lengthSum D r i = lengthSum (A ::ₘ B ::ₘ N) r i := by
      have h := at_pair A B r i
      simp only [not_false_eq_true, (hn _ hA).2, (hn _ hB).2, false_and, and_false,
        or_self, if_false, add_zero] at h
      simp only [D,lengthSum_cons,← add_assoc,h]
    obtain ⟨K,hc,hkn,hkl,hkr,hke,hkp⟩ := ih _ hlt D hd rfl
    exact ⟨K,by simpa [D] using hc,hkn,hkl,fun i => (hkr i).trans (hroot i),fun a b => (hke a b).trans (hp a b).1,
      fun a b => (hkp a b).trans (hp a b).2⟩

/-- One root can be in the complement of each shore without a change of length. -/
theorem orient_splits (r : V) (L : Multiset (Finset V))
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) :
    ∃ M : Multiset (Finset V), M.card = L.card ∧
      (∀ S ∈ M, S.Nonempty ∧ r ∉ S) ∧ lengthSum M = lengthSum L := by
  let f (S : Finset V) := if r ∈ S then Sᶜ else S
  refine ⟨L.map f,Multiset.card_map _ _,?_,?_⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := Multiset.mem_map.mp hS
    obtain ⟨ht,hne⟩ := hl T hT
    by_cases h : r ∈ T
    · exact ⟨nonempty_iff_ne_empty.mpr (by simpa [f,h] using hne),by simp [f,h]⟩
    simpa [f,h] using ht
  · funext a b
    rw [lengthSum,lengthSum,Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro S _
    by_cases h : r ∈ S <;> simp [f,h,across_compl]

#print axioms uncross
end
end HalfCuts
