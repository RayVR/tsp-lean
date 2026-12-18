import OmittedPairs

/-!
# Opposite edges and integer objectives

Each edge occurs in one of the three terms for a triple.
For a triple tensor of denominator q, the complete sum of all edge
prices equals 3q times the objective on the projection.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]

/-- Each integer edge table gives integer prices for all allowed omissions. -/
theorem opposite_prices (T : I → Finset V) (ht : ∀ i, (T i).card = 3)
    (c : V → V → ℤ) (hs : ∀ a b, c a b = c b a) :
    ∃ w : I → V → ℤ, ∀ i, ∀ v ∈ T i, (w i v : ℝ) =
      objective (oppositeEdge (T i) v) (fun a b => (c a b : ℝ)) := by
  have hex (i : I) (v : V) : ∃ n : ℤ, v ∈ T i → (n : ℝ) =
      objective (oppositeEdge (T i) v) (fun a b => (c a b : ℝ)) := by
    by_cases h : v ∈ T i
    · obtain ⟨a,b,hab,he⟩ := opposite_pair (ht i) h
      refine ⟨c a b,fun _ => ?_⟩
      rw [oppositeEdge_pair hab he, objective_edge_value (fun x y => by simp [hs x y])]
    exact ⟨0,fun hv => (h hv).elim⟩
  choose w hw using hex
  exact ⟨w,hw⟩

omit [Fintype V] in
private theorem opposite_sum {T : Finset V} (ht : T.card = 3) {a b : V} (hab : a ≠ b) :
    ∑ v ∈ T, oppositeEdge T v a b = if a ∈ T ∧ b ∈ T then 1 else 0 := by
  by_cases h : a ∈ T ∧ b ∈ T
  · rw [if_pos h]
    have he := mem_erase.mpr ⟨Ne.symm hab,h.2⟩
    have hn : ((T.erase a).erase b).card = 1 := by
      rw [card_erase_of_mem he,card_erase_of_mem h.1,ht]
    obtain ⟨v,hv⟩ := card_eq_one.mp hn
    have hx : v ∈ (T.erase a).erase b := by simp [hv]
    obtain ⟨hvb,hva,htv⟩ := (show v ≠ b ∧ v ≠ a ∧ v ∈ T by simpa using hx)
    have herr : T = {a,b,v} := by rw [← hv,insert_erase he,insert_erase h.1]
    rw [herr,sum_insert (by simp [hab,Ne.symm hva]),
        sum_insert (by simp [Ne.symm hvb]),sum_singleton]
    simp [oppositeEdge,hab,Ne.symm hva,Ne.symm hvb]
  rw [if_neg h]
  exact sum_eq_zero fun v _ => if_neg fun h' => h
    ⟨(mem_erase.mp h'.2.1).2,(mem_erase.mp h'.2.2).2⟩

/-- The indexed triples give the objective of the projection with scale factor 3q. -/
theorem TripleCounts.opposite_cost {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (c : V → V → ℝ) :
    3 * q * objective c (used (fun i j l => (m i j l : ℝ) / (3 * q))) =
      ∑ i : CountedCopy m, ∑ v ∈ copyTriple i,
        objective (oppositeEdge (copyTriple i) v) c := by
  let U := fun i j l => (m i j l : ℝ) / (3 * q)
  have he : (fun a b => 3 * (q:ℝ) * used U a b) =
      fun a b => ∑ i : CountedCopy m, ∑ v ∈ copyTriple i,
        oppositeEdge (copyTriple i) v a b := by
    funext a b
    by_cases h : a = b
    · subst b
      have hd : used U a a = 0 := hm.weights.diagonal a
      simp [hd,oppositeEdge]
    have hq := hm.positive
    have hrow (i : CountedCopy m) := opposite_sum (show (copyTriple i).card = 3
      from i.1.property) h
    simp_rw [hrow]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,counted_pair hm h]
    unfold used U
    rw [← sum_div,Nat.cast_sum,mul_div_cancel₀ _ (by positivity)]
  rw [objective_comm c,← objective_mul,he,objective_sum]
  apply sum_congr rfl
  intro i _
  exact objective_sum c (copyTriple i) (oppositeEdge (copyTriple i))

#print axioms TripleCounts.opposite_cost
end
end FractionalCuts
