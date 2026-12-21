import RailWalkBudget

/-!
# Edge budgets on each tight cut

The same list gives all the bounds. A walk that crosses a tight cut six times
uses two more pairs of contacts. The list has at most q more pairs.
The internal sum counts the two ends of each edge.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ} {q : ℕ}

theorem tight_walk_loads (hx : SubtourFeasible x) (f : Fin (3*q) → V → V → ℕ)
    (hc : ∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g))
    (hb : ∀ u v, ((∑ j, f j u v : ℕ) : ℝ) ≤ 4 * q * x u v)
    (S : Finset V) (hs : IsTightCut x S) :
    let C := fun j => railCut (f j) (fun v => decide (v ∈ S))
    (∑ j, C j) ≤ 8*q ∧
    (∑ j, (C j - 2) / 2) ≤ q ∧ (univ.filter fun j => 4 ≤ C j).card ≤ q ∧
    (∑ j, ∑ u ∈ S, ∑ v ∈ S, f j u v) ≤ 8*q*(S.card - 1) := by
  intro C
  have hsum (T : Finset V) :
      ((∑ j, ∑ u ∈ S, ∑ v ∈ T, f j u v : ℕ) : ℝ) ≤ 4*q*crossWeight x S T := by
    rw [sum_comm]
    simp only [crossWeight,mul_sum,Nat.cast_sum]
    refine sum_le_sum fun u _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun v _ => by simpa using hb u v
  have hC : (∑ j, C j) ≤ 8*q := by
    have ht : univ.filter (fun v => decide (v ∈ S) = true) = S := by ext; simp
    have hf : univ.filter (fun v => decide (v ∈ S) = false) = Sᶜ := by ext; simp
    have h := hsum Sᶜ
    rw [← cutWeight, hs.2.2, show 4*(q:ℝ)*2 = 8*q by ring] at h
    simp only [C,railCut,ht,hf]
    exact_mod_cast h
  refine ⟨hC,?_⟩
  rw [and_assoc.symm]
  constructor
  · obtain ⟨u,hu⟩ := hs.1
    obtain ⟨v,hv⟩ : ∃ v, v ∉ S := by
      by_contra! h
      exact hs.2.1 (eq_univ_of_forall h)
    have hn : PathSubtour.Nonconstant (fun w => decide (w ∈ S)) :=
      ⟨u,v,by simp [hu,hv]⟩
    have hp (j) : 2 + 2 * ((C j - 2) / 2) = C j := by
      have h2 : 2 ≤ C j := (hc j _ hn).1
      obtain ⟨a,ha⟩ : Even (C j) := (hc j _ hn).2
      omega
    have h' := (sum_congr (s₁ := univ) rfl fun j _ => hp j).trans_le hC
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h'
    have hl : ∑ j, (C j - 2) / 2 ≤ q := by omega
    refine ⟨hl,?_⟩
    rw [card_filter]
    exact (sum_le_sum fun j _ => by split <;> omega).trans hl
  · have ht := cutWeight_eq_two_mul_card_sub hx.row_sum S
    rw [hs.2.2] at ht
    have h := hsum S
    rw [show crossWeight x S S = 2 * ((S.card - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (card_pos.mpr hs.1), Nat.cast_one]; linarith,
      show 4*(q:ℝ)*(2*((S.card-1:ℕ):ℝ)) = 8*q*((S.card-1:ℕ):ℝ) by ring] at h
    exact_mod_cast h

#print axioms tight_walk_loads
end RailBridge.Subdivision
