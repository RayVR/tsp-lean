import ThreeConnections

/-!
# One representative side for each choice of complement

If all copies of a row use the same side changes, the use of another side is
the representative bit or its complement. The relation can vary from row to row.
A partition test suffices even if the relation becomes known after the choice.
-/

namespace RailBridge.CapWord
open Finset
noncomputable section

private theorem pair_totals (m : Fin 3) (b : Fin 3 → Bool) :
    let n := ∑ j : Fin 3 × Bool,
      if decide ((if j.2 then j.1 else j.1 + 1) ≠ m) = b j.1 then 1 else 0
    n = 2 ∨ n = 4 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  fin_cases m <;> cases b 0 <;> cases b 1 <;> cases b 2 <;> decide

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A partition into t classes must have at least 3(t−1)/2 crossing representatives.
This test is exact for six connected selections in three pairs. An arbitrary
complement on each pair keeps the total for its side at two or four. -/
theorem representative_pairs_iff [Nonempty V] {g : E → V × V} (hc : Connected g univ) :
    (∀ f : V → V, 3*((univ.image f).card - 1) ≤
      2*(univ.filter fun e => f (g e).1 ≠ f (g e).2).card) ↔
    ∃ F : Fin 3 × Bool → Finset E, (∀ j, Connected g (F j)) ∧
      ∀ e (b : Fin 3 → Bool),
        let n := ∑ j, if decide (e ∈ F j) = b j.1 then 1 else 0
        n = 2 ∨ n = 4 := by
  constructor
  · intro h
    obtain ⟨A,hA,ha⟩ := Paired.shared_connections (S := ∅) (k := 3) (b := 2) hc
      (by decide) (fun f _ => h f)
    have hm (e) : ∃ i, e ∉ A i := by
      by_contra! hall
      have hl := ha e
      simp [copies,hall] at hl
    choose m hm using hm
    let k (j : Fin 3 × Bool) := if j.2 then j.1 else j.1 + 1
    refine ⟨fun j => univ.filter (fun e => k j ≠ m e), fun j => ?_, fun e b => ?_⟩
    · apply connected_mono (hA (k j))
      rw [empty_union]
      intro e he
      exact mem_filter.mpr ⟨mem_univ _,fun h' => hm e (h' ▸ he)⟩
    · simpa only [k,mem_filter,mem_univ,true_and] using pair_totals (m e) b
  · rintro ⟨F,hF,hc'⟩ f
    let P := univ.filter fun e => f (g e).1 ≠ f (g e).2
    have hm (e) : copies F e ≤ 4 := by
      have he := hc' e (fun _ => true)
      simp only [decide_eq_true_eq] at he
      unfold copies
      omega
    have h (i) : (univ.image f).card - 1 ≤ (F i ∩ P).card := by
      refine connected_rank_on (S := ∅) (by simpa using hF i) f ?_
      intro e he
      simpa [P] using he
    have ht := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      smul_eq_mul,← copies_sum] at ht
    have hu := sum_le_sum (s := P) fun e _ => hm e
    rw [sum_const,smul_eq_mul] at hu
    change 3*((univ.image f).card - 1) ≤ 2 * P.card
    omega

#print axioms representative_pairs_iff

end
end RailBridge.CapWord
