import RailOdd

/-!
# The support of a uniform rail expansion

The degree equations count a unit edge once and a cap edge by one half.
A cost of two on each cap edge gives the size of the support.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture RailBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n} {x : City I n → City I n → ℝ}

omit [Fintype I] [DecidableEq I] in
private theorem tip_injective (hn : 1 ≤ n) : Function.Injective (tip n : I × Bool → City I n) := by
  let s : I → Fin n := fun _ ↦ ⟨0, by omega⟩
  exact Function.LeftInverse.injective (endOf_tip s)

omit [Fintype I] [DecidableEq I] in
private theorem no_two_cycle (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) : R (R p) ≠ p := by
  intro h
  have hp := congrArg R h
  rw [htri p] at hp
  exact hR p (congrArg Prod.fst hp)

private theorem cap_sum_one (hn : 1 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) :
    portSum r (rails n) R (edgeInd (tip n p) (tip n (R p))) = 1 := by
  have hinj := tip_injective (I := I) hn
  have htip : tip n p ≠ tip n (R p) := by
    intro h
    exact hR p (congrArg (fun z ↦ z.1) h)
  unfold portSum
  simp only [portCity_rails]
  rw [sum_eq_single p]
  · simp [edgeInd, htip]
  · intro q _ hqp
    have hfirst : ¬ (tip n q = tip n p ∧ tip n (R q) = tip n (R p)) := by
      rintro ⟨h, _⟩
      exact hqp (hinj h)
    have hsecond : ¬ (tip n q = tip n (R p) ∧ tip n (R q) = tip n p) := by
      rintro ⟨h₁, h₂⟩
      have hq : q = R p := hinj h₁
      have hrq : R q = p := hinj h₂
      subst q
      exact no_two_cycle hR htri p hrq
    simp [edgeInd, hfirst, hsecond]
  · intro h
    exact (h (mem_univ p)).elim

theorem port_arc_half (hn : 1 ≤ n) (hx : SubtourFeasible x) (hv : Value r R x)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) :
    x (tip n p) (tip n (R p)) = 1 / 2 := by
  rw [← CutObjectives.objective_edge_value hx.symm, hv _ (edgeInd_symm _ _),
    cap_sum_one hn hR htri p]
  suffices (∑ i, line (edgeInd (tip n p) (tip n (R p))) (rails n i)) = 0 by
    rw [this, zero_add]
  apply sum_eq_zero
  intro i _
  rw [rails, line_ofFn]
  apply sum_eq_zero
  intro s _
  by_cases e : i = p.1
  · subst i
    simp [edgeInd, tip, hR p]
  · simp [edgeInd, tip, e]

/-- Two cities on one rail can have positive weight only on a unit step. -/
theorem rail_neighbor (hx : SubtourFeasible x) (hv : Value r R x)
    (hR : ∀ p, p.1 ≠ (R p).1) {i : I} {a b : Fin (n + 1)}
    (h : 0 < x (i, a) (i, b)) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  by_contra! he
  have hv' := hv _ (edgeInd_symm (i, a) (i, b))
  rw [CutObjectives.objective_edge_value hx.symm] at hv'
  have hl (j : I) : line (edgeInd (i, a) (i, b)) (rails n j) = 0 := by
    rw [rails, line_ofFn]
    apply sum_eq_zero
    intro s _
    have ha : ¬ (s.castSucc = a ∧ s.succ = b) := by
      rintro ⟨rfl, rfl⟩
      exact he.1 rfl
    have hb : ¬ (s.castSucc = b ∧ s.succ = a) := by
      rintro ⟨rfl, rfl⟩
      exact he.2 rfl
    by_cases e : j = i <;> simp [edgeInd, e, ha, hb]
  have hp (p : I × Bool) : edgeInd (i, a) (i, b) (tip n p) (tip n (R p)) = 0 := by
    by_cases e : p.1 = i
    · subst i
      simp [edgeInd, tip, (hR p).symm]
    · simp [edgeInd, tip, e]
  simp only [hl, sum_const_zero, portSum, portCity_rails, hp, zero_div, zero_add] at hv'
  exact h.ne' hv'

theorem rail_edge_count (hn : 1 ≤ n) (hs : 3 ≤ Fintype.card (City I n))
    (hx : SubtourFeasible x) (hv : Value r R x)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p) :
    (univ.filter fun ab : City I n × City I n => 0 < x ab.1 ab.2).card =
      2 * (Fintype.card (City I n) + Fintype.card I) := by
  let c := fun a b => if x a b = 1/2 then (2 : ℝ) else 1
  have hc (a b) : c a b = c b a := by simp only [c, hx.symm a b]
  have hf (a b) : c a b * x a b = if 0 < x a b then 1 else 0 := by
    rcases rail_entries hs hx hv a b with h | h | ⟨h, _⟩ <;> norm_num [c, h]
  have hl (i : I) : line c (rails n i) = n := by
    have hstep (a b : Fin (n + 1)) : c (i, a) (i, b) = 1 := by
      refine if_neg ?_
      intro he
      rcases rail_entries hs hx hv (i, a) (i, b) with h | h | ⟨_, p, hp⟩
      · linarith
      · linarith
      simp only [tip, Prod.mk.injEq] at hp
      rcases hp with h | h
      · exact hR p (h.1.1.symm.trans h.2.1)
      · exact hR p (h.2.1.symm.trans h.1.1)
    rw [rails, line_ofFn]
    simp [hstep]
  have hp (p) : c (tip n p) (tip n (R p)) = 2 := by
    simp [c, port_arc_half hn hx hv hR htri]
  have hw := hv c hc
  unfold objective at hw
  rw [← Fintype.sum_prod_type' (fun a b => c a b * x a b)] at hw
  simp only [hf, sum_boole, hl, portSum, portCity_rails, hp, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool] at hw
  apply Nat.cast_injective (R := ℝ)
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast at hw ⊢
  linarith

#print axioms rail_edge_count

end
end RailBridge.Subdivision
