import TriangleMeasure
import Mathlib.Tactic

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def tipCharge (A N : Finset V) (a b c : V) : ℝ :=
  if hits A a b c = 3 ∧ hits N a b c = 2 then 2
  else if 2 ≤ hits A a b c ∧ hits N a b c < 2 then 1 else 0

omit [Fintype V] in
private theorem not_both_mem {N : Finset V} (hN : N.card ≤ 1)
    {a b : V} (hab : a ≠ b) : ¬(a ∈ N ∧ b ∈ N) := by
  rintro ⟨ha, hb⟩
  have hsub : {a, b} ⊆ N := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  have hcard := card_le_card hsub
  rw [card_pair hab] at hcard
  omega

private theorem charge_small (A N : Finset V) (hN : N.card ≤ 1)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    contained A a b c + sends Aᶜ a b c ≤ tipCharge A N a b c := by
  have hnab := not_both_mem hN hab
  have hnac := not_both_mem hN hac
  have hnbc := not_both_mem hN hbc
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> by_cases hcA : c ∈ A <;>
    by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N <;> by_cases hcN : c ∈ N <;>
    simp_all [tipCharge, contained, sends, hits]

omit [Fintype V] in
private theorem charge_difference (A N : Finset V)
    (a b c : V) :
    contained A a b c - contained N a b c ≤ tipCharge A N a b c := by
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> by_cases hcA : c ∈ A <;>
    by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N <;> by_cases hcN : c ∈ N <;>
    simp_all [tipCharge, contained, hits]

omit [Fintype V] in
private theorem charge_double (A N : Finset V) (v : V)
    (hsub : N ⊆ A) (hAN : A \ N = {v})
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 * (contained A a b c - contained N a b c) ≤ tipCharge A N a b c := by
  have hvset : v ∈ A \ N := by rw [hAN]; simp
  have hvA : v ∈ A := (mem_sdiff.mp hvset).1
  have hvN : v ∉ N := (mem_sdiff.mp hvset).2
  have hmem (u : V) : u ∈ A ↔ u ∈ N ∨ u = v := by
    constructor
    · intro hu
      by_cases hn : u ∈ N
      · exact Or.inl hn
      · have : u ∈ A \ N := by simp [hu, hn]
        have huv : u = v := by simpa [hAN] using this
        exact Or.inr huv
    · rintro (hu | huv)
      · exact hsub hu
      · simpa [huv] using hvA
  by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N <;> by_cases hcN : c ∈ N <;>
    by_cases hav : a = v <;> by_cases hbv : b = v <;> by_cases hcv : c = v <;>
    simp_all [tipCharge, contained, hits, hmem]

omit [Fintype V] in
private theorem charge_tip (A N : Finset V) (v : V)
    (hsub : N ⊆ A) (hAN : A \ N = {v})
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    contained A a b c - contained N a b c + hits {v} a b c - sends A a b c ≤
      tipCharge A N a b c := by
  have hvset : v ∈ A \ N := by rw [hAN]; simp
  have hvA : v ∈ A := (mem_sdiff.mp hvset).1
  have hvN : v ∉ N := (mem_sdiff.mp hvset).2
  have hmem (u : V) : u ∈ A ↔ u ∈ N ∨ u = v := by
    constructor
    · intro hu
      by_cases hn : u ∈ N
      · exact Or.inl hn
      · have : u ∈ A \ N := by simp [hu, hn]
        have huv : u = v := by simpa [hAN] using this
        exact Or.inr huv
    · rintro (hu | huv)
      · exact hsub hu
      · simpa [huv] using hvA
  by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N <;> by_cases hcN : c ∈ N <;>
    by_cases hav : a = v <;> by_cases hbv : b = v <;> by_cases hcv : c = v <;>
    simp_all [tipCharge, contained, sends, hits, hmem] <;> norm_num

set_option maxHeartbeats 800000 in
/-- One terminal group gives the two-unit lower bound for the combined charge. -/
theorem terminal_charge {U : V → V → V → ℝ} {A N : Finset V}
    (hu : TripleWeights U) (ha : large A) (hn : N ⊂ A) :
    2 ≤ spare U A + weigh U (tipCharge A N) := by
  have hsub : N ⊆ A := hn.1
  by_cases hNsmall : N.card ≤ 1
  · have hcharge := weigh_le_distinct hu (charge_small A N hNsmall)
    change weigh U (contained A + sends Aᶜ) ≤ weigh U (tipCharge A N) at hcharge
    rw [map_add] at hcharge
    have hcontained := weigh_contained hu ha
    have hmass := hits_mass hu A
    have hAcard : (2 : ℝ) ≤ A.card := by exact_mod_cast ha.1
    unfold spare
    linarith
  · have hNtwo : 2 ≤ N.card := by omega
    have hNlarge : large N := by
      refine ⟨hNtwo, ?_⟩
      have hcomp : Aᶜ ⊆ Nᶜ := by
        intro v hv
        simp only [mem_compl] at hv ⊢
        exact fun hnv => hv (hsub hnv)
      exact ha.2.trans (card_le_card hcomp)
    by_cases hgap : N.card + 2 ≤ A.card
    · have hcharge := weigh_le hu (charge_difference A N)
      change weigh U (contained A - contained N) ≤ weigh U (tipCharge A N) at hcharge
      rw [map_sub] at hcharge
      have hNcontained := weigh_contained hu hNlarge
      have hmass := hits_mass hu A
      have hlower := sends_lower hu ha
      have hgap_real : (N.card : ℝ) + 2 ≤ A.card := by exact_mod_cast hgap
      unfold spare at hlower ⊢
      linarith
    · have hcard : A.card = N.card + 1 := by
        have hlt := card_lt_card hn
        omega
      have hsdiff_card : (A \ N).card = 1 := by
        rw [card_sdiff hsub, hcard]
        omega
      obtain ⟨v, hv⟩ := card_eq_one.mp hsdiff_card
      have hdouble := weigh_le_distinct hu (charge_double A N v hsub hv)
      have htip := weigh_le_distinct hu (charge_tip A N v hsub hv)
      have hfunD : (fun a b c => 2 * (contained A a b c - contained N a b c)) =
          (2 : ℝ) • (contained A - contained N) := by rfl
      have hfunT : (fun a b c => contained A a b c - contained N a b c +
          hits {v} a b c - sends A a b c) =
          (contained A - contained N) +
            (fun a b c => (hits {v} a b c : ℝ)) - sends A := by rfl
      rw [hfunD] at hdouble
      rw [hfunT] at htip
      rw [map_smul, map_sub] at hdouble
      simp only [smul_eq_mul] at hdouble
      rw [map_sub, map_add, map_sub, weigh_hits hu {v}] at htip
      simp only [card_singleton, Nat.cast_one, mul_one] at htip
      have hNcontained := weigh_contained hu hNlarge
      have hmass := hits_mass hu A
      have hcard_real : (A.card : ℝ) = N.card + 1 := by exact_mod_cast hcard
      unfold spare
      linarith

#print axioms terminal_charge

end
end HalfCuts
