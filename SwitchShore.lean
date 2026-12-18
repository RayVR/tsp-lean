import FractionalCuts

namespace FractionalCuts

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def OnShoreBalanced (S : Finset V) (x : V → V → ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      x a c + x b d = x a d + x b c

theorem eq_of_balanced_shore {x y : V → V → ℝ} (S : Finset V)
    (hx : SubtourFeasible x) (hy : SubtourFeasible y)
    (he : ∀ a ∉ S, ∀ b, x a b = y a b)
    (hsx : OnShoreBalanced S x) (hsy : OnShoreBalanced S y) :
    x = y := by
  have hrow (a : V) : ∑ b, (x a b - y a b) = 0 := by
    rw [sum_sub_distrib, hx.row_sum, hy.row_sum]
    ring
  have hcross {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
      x a b - y a b = 0 := by
    rw [hx.symm a b, hy.symm a b, he b hb a]
    ring
  have hinside (a : V) (ha : a ∈ S) :
      ∑ b ∈ S, (x a b - y a b) = 0 := by
    have hcomp : (∑ b ∈ Sᶜ, (x a b - y a b)) = 0 := by
      apply sum_eq_zero
      intro b hb
      exact hcross ha (by simpa using hb)
    have hsplit :
        (∑ b ∈ S, (x a b - y a b)) +
          (∑ b ∈ Sᶜ, (x a b - y a b)) = 0 := by
      rw [sum_add_sum_compl]
      exact hrow a
    linarith
  have hpair {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
      {c : V} (hc : c ∈ (S.erase a).erase b) :
      x a c - y a c = x b c - y b c := by
    have hconstant (d : V) (hd : d ∈ (S.erase a).erase b) :
        (x a d - y a d) - (x b d - y b d) =
          (x a c - y a c) - (x b c - y b c) := by
      rcases mem_erase.mp hc with ⟨hcb, hcaS⟩
      rcases mem_erase.mp hcaS with ⟨hca, hcS⟩
      rcases mem_erase.mp hd with ⟨hdb, hdaS⟩
      rcases mem_erase.mp hdaS with ⟨hda, hdS⟩
      by_cases hdc : d = c
      · subst d
        rfl
      · have hxbal := hsx a ha b hb d hdS c hcS hab
            (Ne.symm hda) (Ne.symm hca) (Ne.symm hdb) (Ne.symm hcb) hdc
        have hybal := hsy a ha b hb d hdS c hcS hab
            (Ne.symm hda) (Ne.symm hca) (Ne.symm hdb) (Ne.symm hcb) hdc
        linarith
    have hsum :
        (∑ d ∈ (S.erase a).erase b,
          ((x a d - y a d) - (x b d - y b d))) = 0 := by
      have hall :
          (∑ d ∈ S, ((x a d - y a d) - (x b d - y b d))) = 0 := by
        rw [sum_sub_distrib, hinside a ha, hinside b hb]
        ring
      have hba : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm hab, hb⟩
      rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ hba] at hall
      rw [hx.diag_zero a, hy.diag_zero a, hx.diag_zero b, hy.diag_zero b,
        hx.symm b a, hy.symm b a] at hall
      linarith
    have hsum_constant :
        (∑ d ∈ (S.erase a).erase b,
          ((x a d - y a d) - (x b d - y b d))) =
          (((S.erase a).erase b).card : ℝ) *
            ((x a c - y a c) - (x b c - y b c)) := by
      calc
        _ = ∑ _d ∈ (S.erase a).erase b,
            ((x a c - y a c) - (x b c - y b c)) := by
              exact sum_congr rfl hconstant
        _ = (((S.erase a).erase b).card : ℝ) *
            ((x a c - y a c) - (x b c - y b c)) := by
              simp [nsmul_eq_mul]
              ring
    have hcard : (0 : ℝ) < ((S.erase a).erase b).card := by
      exact_mod_cast card_pos.mpr ⟨c, hc⟩
    have hprod : (((S.erase a).erase b).card : ℝ) *
        ((x a c - y a c) - (x b c - y b c)) = 0 := by
      rw [← hsum_constant]
      exact hsum
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hcard))
  funext a b
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · by_cases hab : a = b
      · subst b
        rw [hx.diag_zero, hy.diag_zero]
      · have hterm (c : V) (hc : c ∈ S.erase a) :
            x a c - y a c = x a b - y a b := by
          rcases mem_erase.mp hc with ⟨hca, hcS⟩
          by_cases hcb : c = b
          · subst c
            rfl
          · have haR : a ∈ (S.erase b).erase c :=
              mem_erase.mpr ⟨Ne.symm hca, mem_erase.mpr ⟨hab, ha⟩⟩
            have hp := hpair hb hcS (Ne.symm hcb) haR
            calc
              x a c - y a c = x c a - y c a := by
                rw [hx.symm a c, hy.symm a c]
              _ = x b a - y b a := hp.symm
              _ = x a b - y a b := by
                rw [hx.symm b a, hy.symm b a]
        have herase : (∑ c ∈ S.erase a, (x a c - y a c)) =
            ((S.erase a).card : ℝ) * (x a b - y a b) := by
          calc
            _ = ∑ _c ∈ S.erase a, (x a b - y a b) := sum_congr rfl hterm
            _ = ((S.erase a).card : ℝ) * (x a b - y a b) := by
              simp [nsmul_eq_mul]
              ring
        have hzero : (∑ c ∈ S.erase a, (x a c - y a c)) = 0 := by
          rw [← hinside a ha, ← sum_erase_add _ _ ha,
            hx.diag_zero, hy.diag_zero]
          simp
        have hcard : (0 : ℝ) < (S.erase a).card := by
          exact_mod_cast card_pos.mpr ⟨b, mem_erase.mpr ⟨Ne.symm hab, hb⟩⟩
        have hprod : ((S.erase a).card : ℝ) * (x a b - y a b) = 0 := by
          rw [← herase]
          exact hzero
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hcard))
    · exact sub_eq_zero.mp (hcross ha hb)
  · by_cases hb : b ∈ S
    · rw [hx.symm, hy.symm]
      exact sub_eq_zero.mp (hcross hb ha)
    · exact he a ha b

omit [Fintype V] in
theorem onShoreBalanced_three (S : Finset V) (x : V → V → ℝ)
    (hcard : S.card = 3) : OnShoreBalanced S x := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd
  have hsub : {a, b, c, d} ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with h | h | h | h <;> subst z <;> assumption
  have hle := card_le_card hsub
  have hfour : ({a, b, c, d} : Finset V).card = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd,
      Ne.symm hab, Ne.symm hac, Ne.symm had,
      Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  rw [hfour, hcard] at hle
  omega

theorem onShoreBalanced_except {v : V} (S : Finset V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hs : ∀ a ∈ S.erase v, ∀ b ∈ S.erase v, ∀ c,
      c ≠ a → c ≠ b → x a c = x b c) :
    OnShoreBalanced S x := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd
  by_cases hav : a = v
  · have hcv : c ≠ v := fun h => hac (hav.trans h.symm)
    have hdv : d ≠ v := fun h => had (hav.trans h.symm)
    have hcvS : c ∈ S.erase v := mem_erase.mpr ⟨hcv, hc⟩
    have hdvS : d ∈ S.erase v := mem_erase.mpr ⟨hdv, hd⟩
    have hcb := hs c hcvS d hdvS b hbc hbd
    have hca := hs c hcvS d hdvS a hac had
    rw [hx.symm b c, hx.symm b d, hx.symm a c, hx.symm a d]
    linarith
  · by_cases hbv : b = v
    · have hcv : c ≠ v := fun h => hbc (hbv.trans h.symm)
      have hdv : d ≠ v := fun h => hbd (hbv.trans h.symm)
      have hcvS : c ∈ S.erase v := mem_erase.mpr ⟨hcv, hc⟩
      have hdvS : d ∈ S.erase v := mem_erase.mpr ⟨hdv, hd⟩
      have hca := hs c hcvS d hdvS a hac had
      have hcb := hs c hcvS d hdvS b hbc hbd
      rw [hx.symm a c, hx.symm a d, hx.symm b c, hx.symm b d]
      linarith
    · have haS : a ∈ S.erase v := mem_erase.mpr ⟨hav, ha⟩
      have hbS : b ∈ S.erase v := mem_erase.mpr ⟨hbv, hb⟩
      have h1 := hs a haS b hbS c (Ne.symm hac) (Ne.symm hbc)
      have h2 := hs a haS b hbS d (Ne.symm had) (Ne.symm hbd)
      linarith

#print axioms eq_of_balanced_shore
#print axioms onShoreBalanced_three
#print axioms onShoreBalanced_except

end FractionalCuts
