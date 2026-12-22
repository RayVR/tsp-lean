import SplitAnchor
import PartRoot

/-!
# A charge from three edge colors

The charge records the parity of edges with the symbol `true,true`.
The three even color rows make all four symbol counts have the same parity.
-/

namespace RailBridge.Paired

open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : Fin 3 → E → Bool}

private def symbolCount (g : E → V × V) (x : Fin 3 → E → Bool)
    (v : V) (a b : Bool) : ℕ :=
  ∑ e ∈ star g v, if x 0 e = a ∧ x 1 e = b then 1 else 0

omit [Fintype V] [DecidableEq E] in
private theorem split_count_two (hg : Quartic g) {y : E → Bool} (hy : Parity g y)
    {v : V} (hboth : ∀ c, ∃ e ∈ star g v, y e = c) :
    (∑ e ∈ star g v, (y e).toNat) = 2 := by
  obtain ⟨k,hk⟩ := hy v
  obtain ⟨et,het,hyt⟩ := hboth true
  obtain ⟨ef,hef,hyf⟩ := hboth false
  have hpos : 0 < ∑ e ∈ star g v, (y e).toNat := by
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨et,het,by simp [hyt]⟩
  have hlt : (∑ e ∈ star g v, (y e).toNat) < 4 := by
    have hsum : (∑ e ∈ star g v, (y e).toNat) < ∑ _e ∈ star g v, 1 :=
      sum_lt_sum (s := star g v) (fun e _ => by cases y e <;> decide)
        ⟨ef,hef,by simp [hyf]⟩
    simpa [sum_const,hg.degree v] using hsum
  omega

omit [Fintype V] [DecidableEq E] in
private theorem symbol_total (hg : Quartic g) (v : V) :
    symbolCount g x v false false + symbolCount g x v false true +
      symbolCount g x v true false + symbolCount g x v true true = 4 := by
  unfold symbolCount
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  calc
    (∑ e ∈ star g v,
      ((((if x 0 e = false ∧ x 1 e = false then 1 else 0) +
        (if x 0 e = false ∧ x 1 e = true then 1 else 0)) +
        (if x 0 e = true ∧ x 1 e = false then 1 else 0)) +
        (if x 0 e = true ∧ x 1 e = true then 1 else 0))) =
        ∑ e ∈ star g v, 1 := by
          apply sum_congr rfl
          intro e _
          cases x 0 e <;> cases x 1 e <;> decide
    _ = 4 := by simp [hg.degree v]

omit [Fintype V] [DecidableEq E] in
private theorem symbol_row_zero (hx : ∀ i, Parity g (x i)) (v : V) :
    ((symbolCount g x v true false + symbolCount g x v true true : ℕ) : ZMod 2) = 0 := by
  have hrow : symbolCount g x v true false + symbolCount g x v true true =
      ∑ e ∈ star g v, (x 0 e).toNat := by
    unfold symbolCount
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases x 0 e <;> cases x 1 e <;> decide
  obtain ⟨k,hk⟩ := hx 0 v
  rw [hrow,hk,Nat.cast_add]
  exact (show ∀ q : ZMod 2, q + q = 0 by decide) k

omit [Fintype V] [DecidableEq E] in
private theorem symbol_column_zero (hx : ∀ i, Parity g (x i)) (v : V) :
    ((symbolCount g x v false true + symbolCount g x v true true : ℕ) : ZMod 2) = 0 := by
  have hrow : symbolCount g x v false true + symbolCount g x v true true =
      ∑ e ∈ star g v, (x 1 e).toNat := by
    unfold symbolCount
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases x 0 e <;> cases x 1 e <;> decide
  obtain ⟨k,hk⟩ := hx 1 v
  rw [hrow,hk,Nat.cast_add]
  exact (show ∀ q : ZMod 2, q + q = 0 by decide) k

omit [Fintype V] [DecidableEq E] in
private theorem symbol_parity (hg : Quartic g) (hx : ∀ i, Parity g (x i))
    (v : V) (a b : Bool) :
    (symbolCount g x v a b : ZMod 2) = symbolCount g x v true true := by
  have hr := symbol_row_zero hx v
  have hc := symbol_column_zero hx v
  have ht := congrArg (fun n : ℕ => (n : ZMod 2)) (symbol_total (x := x) hg v)
  push_cast at hr hc ht
  have er : (symbolCount g x v true false : ZMod 2) = symbolCount g x v true true := by
    simpa only [CharTwo.neg_eq] using (add_eq_zero_iff_eq_neg.mp hr)
  have ec : (symbolCount g x v false true : ZMod 2) = symbolCount g x v true true := by
    simpa only [CharTwo.neg_eq] using (add_eq_zero_iff_eq_neg.mp hc)
  rw [ec,er] at ht
  have e00 : (symbolCount g x v false false : ZMod 2) = symbolCount g x v true true := by
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at ht
    simpa only [CharTwo.neg_eq] using (add_eq_zero_iff_eq_neg.mp ht)
  cases a <;> cases b
  · exact e00
  · exact ec
  · exact er
  · rfl

omit [DecidableEq E] in
private theorem symbol_dot_zero (hg : Quartic g) (hx : ∀ i, Parity g (x i))
    (a b : Bool) (i : Fin 3) (c : Bool)
    (hcolor : ∀ e, x 0 e = a → x 1 e = b → x i e = c)
    (f : V → ZMod 2) (hflat : PairRank.Flat g (color (x i) c) f) :
    ∑ v, (symbolCount g x v true true : ZMod 2) * f v = 0 := by
  have heq (v : V) : (symbolCount g x v true true : ZMod 2) =
      symbolCount g x v a b := (symbol_parity hg hx v a b).symm
  simp_rw [heq]
  have hsum :
      (∑ v, (symbolCount g x v a b : ZMod 2) * f v) =
        ∑ e, (if x 0 e = a ∧ x 1 e = b then 1 else 0) *
          (f (g e).1 + f (g e).2) := by
    unfold symbolCount
    simp_rw [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
    simp only [star,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [edge_sum_star]
    simp only [mul_sum]
    apply sum_congr rfl
    intro v _
    by_cases hstar : decide ((g e).1 = v) ≠ decide ((g e).2 = v) <;>
      simp [hstar]
  rw [hsum]
  apply sum_eq_zero
  intro e _
  by_cases he : x 0 e = a ∧ x 1 e = b
  · have hxe : x i e = c := hcolor e he.1 he.2
    have hmem : e ∈ color (x i) c := by simp [color,hxe]
    rw [if_pos he,hflat e hmem]
    simp only [one_mul]
    exact (show ∀ q : ZMod 2, q + q = 0 by decide) _
  · simp [he]

/-- The three parity rows give a charge orthogonal to each flat color label. -/
theorem rainbow_charge
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : Fin 3 → E → Bool}
    (hg : Quartic g) (hx : ∀ i, Parity g (x i))
    (hxor : ∀ e, x 2 e = (x 0 e ^^ x 1 e)) :
    ∃ w : V → ZMod 2,
      (∀ v, w v = ((∑ e ∈ star g v, if x 0 e = true ∧ x 1 e = true then 1 else 0 : ℕ) : ZMod 2)) ∧
      (∀ v, (∀ i c, ∃ e ∈ star g v, x i e = c) → w v = 1) ∧
      (∀ v, (∃ i c, ∀ e ∈ star g v, x i e = c) → w v = 0) ∧
      ∀ (j : Fin 3 × Bool) (f : V → ZMod 2),
        PairRank.Flat g (color (x j.1) j.2) f → ∑ v, w v * f v = 0 := by
  let w : V → ZMod 2 := fun v => symbolCount g x v true true
  refine ⟨w,fun _ => rfl,?_,?_,?_⟩
  · intro v hall
    have h₀ := split_count_two hg (hx 0) (fun c => hall 0 c)
    have h₁ := split_count_two hg (hx 1) (fun c => hall 1 c)
    have h₂ := split_count_two hg (hx 2) (fun c => hall 2 c)
    have h01 : symbolCount g x v true false + symbolCount g x v true true = 2 := by
      calc
        _ = ∑ e ∈ star g v, (x 0 e).toNat := by
          unfold symbolCount
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro e _
          cases x 0 e <;> cases x 1 e <;> decide
        _ = 2 := h₀
    have h10 : symbolCount g x v false true + symbolCount g x v true true = 2 := by
      calc
        _ = ∑ e ∈ star g v, (x 1 e).toNat := by
          unfold symbolCount
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro e _
          cases x 0 e <;> cases x 1 e <;> decide
        _ = 2 := h₁
    have hxor' : symbolCount g x v false true + symbolCount g x v true false = 2 := by
      calc
        _ = ∑ e ∈ star g v, (x 2 e).toNat := by
          unfold symbolCount
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro e _
          rw [hxor e]
          cases x 0 e <;> cases x 1 e <;> decide
        _ = 2 := h₂
    have ht := symbol_total (x := x) hg v
    have hw : symbolCount g x v true true = 1 := by omega
    change (symbolCount g x v true true : ZMod 2) = 1
    simp [hw]
  · intro v ⟨i,c,hc⟩
    change (symbolCount g x v true true : ZMod 2) = 0
    have hz (a b : Bool)
        (hab : ∀ e ∈ star g v, ¬(x 0 e = a ∧ x 1 e = b)) :
        (symbolCount g x v a b : ZMod 2) = 0 := by
      unfold symbolCount
      rw [Nat.cast_sum]
      apply sum_eq_zero
      intro e he
      simp [hab e he]
    fin_cases i <;> cases c
    · rw [← symbol_parity hg hx v true false]
      exact hz true false (fun e he h => by simpa [h.1] using hc e he)
    · rw [← symbol_parity hg hx v false false]
      exact hz false false (fun e he h => by simpa [h.1] using hc e he)
    · rw [← symbol_parity hg hx v false true]
      exact hz false true (fun e he h => by simpa [h.2] using hc e he)
    · rw [← symbol_parity hg hx v false false]
      exact hz false false (fun e he h => by simpa [h.2] using hc e he)
    · rw [← symbol_parity hg hx v false true]
      exact hz false true (fun e he h => by
        have hh := hc e he
        change x 2 e = false at hh
        rw [hxor e,h.1,h.2] at hh
        simp at hh)
    · rw [← symbol_parity hg hx v false false]
      exact hz false false (fun e he h => by
        have hh := hc e he
        change x 2 e = true at hh
        rw [hxor e,h.1,h.2] at hh
        simp at hh)
  · intro j f hflat
    rcases j with ⟨i,c⟩
    fin_cases i <;> cases c
    · exact symbol_dot_zero hg hx false false 0 false (fun _ h _ => h) f hflat
    · exact symbol_dot_zero hg hx true false 0 true (fun _ h _ => h) f hflat
    · exact symbol_dot_zero hg hx false false 1 false (fun _ _ h => h) f hflat
    · exact symbol_dot_zero hg hx false true 1 true (fun _ _ h => h) f hflat
    · exact symbol_dot_zero hg hx false false 2 false (fun e h₀ h₁ => by
        rw [hxor e,h₀,h₁]
        rfl) f hflat
    · exact symbol_dot_zero hg hx false true 2 true (fun e h₀ h₁ => by
        rw [hxor e,h₀,h₁]
        rfl) f hflat

#print axioms rainbow_charge

end
end RailBridge.Paired
