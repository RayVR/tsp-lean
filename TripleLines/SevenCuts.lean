import TripleLines.Passage

/-!
# The union of three cuts
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V E I Y : Type} [Fintype E] [DecidableEq Y] {g : E → V × V}

private theorem seven_jumps (a b c u v w : Bool) :
    jump a u + jump b v + jump c w +
      jump (a ^^ b) (u ^^ v) + jump (a ^^ c) (u ^^ w) + jump (b ^^ c) (v ^^ w) +
      jump (Bool.xor (a ^^ b) c) (Bool.xor (u ^^ v) w) ≤ 4 ∧
    jump a u + jump b v + jump c w ≤ 2 + jump (Bool.xor (a ^^ b) c) (Bool.xor (u ^^ v) w) := by
  revert a b c u v w
  decide

private theorem seven_cuts (g : E → V × V) (F : V → Y) (x y z : V → Bool)
    (hx : ∀ u v, F u = F v → x u = x v)
    (hy : ∀ u v, F u = F v → y u = y v)
    (hz : ∀ u v, F u = F v → z u = z v) :
    boundary g x + boundary g y + boundary g z +
      boundary g (fun v => x v ^^ y v) + boundary g (fun v => x v ^^ z v) +
      boundary g (fun v => y v ^^ z v) + boundary g (fun v => Bool.xor (x v ^^ y v) (z v)) ≤
      4 * (changes g F).card ∧
    boundary g x + boundary g y + boundary g z ≤
      2 * (changes g F).card + boundary g (fun v => Bool.xor (x v ^^ y v) (z v)) := by
  simp only [boundary,changes,card_filter,mul_sum,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun e _ => ?_
    by_cases h : F (g e).1 = F (g e).2
    · simp [hx _ _ h,hy _ _ h,hz _ _ h,jump]
    simpa only [if_pos h,mul_one] using
      (seven_jumps (x (g e).1) (y (g e).1) (z (g e).1) (x (g e).2) (y (g e).2) (z (g e).2)).1
  refine sum_le_sum fun e _ => ?_
  by_cases h : F (g e).1 = F (g e).2
  · simp [hx _ _ h,hy _ _ h,hz _ _ h,jump]
  rw [if_pos h,mul_one]
  exact (seven_jumps _ _ _ _ _ _).2

/-- The seven binary sums charge a changed edge four times.
Three wide cuts and their pairwise differences use twelve or more edges. -/
theorem cut_union (h4 : ∀ b, PathSubtour.Nonconstant b → 4 ≤ boundary g b)
    (F : V → Y) (B : Finset I) (b : I → V → Bool) (hne : 0 < B.card) (hm : B.card ≤ 3)
    (hh : ∀ i ∈ B, ∀ u v, F u = F v → b i u = b i v)
    (hw : ∀ i ∈ B, 8 ≤ boundary g (b i))
    (hd : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 6 ≤ boundary g (fun v => b i v ^^ b j v)) :
    2 * B.card + 6 ≤ (changes g F).card := by
  by_cases h : B.card = 1
  · obtain ⟨i,hi⟩ := card_pos.mp hne
    have hc : boundary g (b i) ≤ (changes g F).card := by
      simp only [boundary,changes,card_filter]
      refine sum_le_sum fun e _ => ?_
      by_cases h : F (g e).1 = F (g e).2
      · simp [hh i hi _ _ h,jump]
      simp [h,jump]
      split <;> decide
    have := hw i hi
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have hi' := hw i hi
  have hj' := hw j hj
  have hij' := hd i hi j hj hij
  by_cases h₂ : B.card = 2
  · have ha := (seven_cuts g F (b i) (b j) (fun _ => false) (hh i hi) (hh j hj)
      (fun _ _ _ => rfl)).1
    simp only [Bool.xor_false,show (fun v => b i v) = b i from rfl,
      show (fun v => b j v) = b j from rfl] at ha
    omega
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp (show 2 < B.card by omega)
  obtain ⟨ha,hb⟩ := seven_cuts g F (b i) (b j) (b k) (hh i hi) (hh j hj) (hh k hk)
  have h₁ := hw i hi
  have h₂ := hw j hj
  have h₃ := hw k hk
  let f v := Bool.xor (b i v ^^ b j v) (b k v)
  by_cases hn : PathSubtour.Nonconstant f
  · have h₄ := hd i hi j hj hij
    have h₅ := hd i hi k hk hik
    have h₆ := hd j hj k hk hjk
    have h₇ := h4 f hn
    unfold f at h₇
    omega
  have hz : boundary g f = 0 :=
    sum_eq_zero fun _ _ => if_pos (by exact Classical.byContradiction fun h => hn ⟨_,_,h⟩)
  unfold f at hz
  omega

#print axioms cut_union

end
end RailBridge.PairRank
