import AffordableTest

/-!
# The cost of separation from an actual repair

A positive excess restricts each distribution that meets the edge
budget. Charge each row for its own repair. A change can replace
a repeated split at the root by the other permitted split.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4} {e f : E}
    {w : E → ℝ} {c : (E → Bool) → ℝ} {γ δ d : ℝ}
    {q : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

/-- For more than one third of the mass even the actual repair price
plus d does not suffice. The starting repairs need no minimality. -/
theorem TestFloor.costly_separation
    (h : TestFloor g u r s w (fun y => c y + γ * (2 - 3 * diff (y e) (y f))) δ)
    (b : AffordableTest g u r s q x H) (hγ : 0 < γ)
    (hd : 0 < d) (hc : (∑ i, q i * c (x i)) + d ≤ δ) :
    ∃ M : Finset I, γ ≤ (3 * γ - d) * (∑ i ∈ M, q i) ∧ 1/3 < ∑ i ∈ M, q i ∧
      ∀ i ∈ M, x i e = x i f ∧
        ∀ y F, Parity g y → (∀ a, Away g u (color y a ∪ F)) →
          (cutState (y ∘ r) = cutState (x i ∘ r) ∨
            s ≠ 0 ∧ cutState (x i ∘ r) ≠ 0 ∧ cutState (y ∘ r) ≠ 0 ∧ cutState (y ∘ r) ≠ s) →
          y e ≠ y f → 6 * (∑ j ∈ H i, w j) + c (x i) + d < 6 * (∑ j ∈ F, w j) + c y := by
  classical
  let S (i) (y : E → Bool) := cutState (y ∘ r) = cutState (x i ∘ r) ∨
    s ≠ 0 ∧ cutState (x i ∘ r) ≠ 0 ∧ cutState (y ∘ r) ≠ 0 ∧ cutState (y ∘ r) ≠ s
  let A (y : E → Bool) (F : Finset E) := 6 * (∑ j ∈ F, w j) + c y
  let M := univ.filter fun i => ∀ y F, Parity g y → (∀ a, Away g u (color y a ∪ F)) →
    S i y → y e ≠ y f → A (x i) (H i) + d < A y F
  have hm (i) : i ∈ M ↔ ∀ y F, Parity g y → (∀ a, Away g u (color y a ∪ F)) →
      S i y → y e ≠ y f → A (x i) (H i) + d < A y F := by simp [M]
  have he (i) (hi : i ∈ M) : x i e = x i f := by
    by_contra hn
    have := (hm i).mp hi _ _ (b.even i) (b.away i) (.inl rfl) hn
    linarith only [hd,this]
  have hrow (i) : ∃ y F, Parity g y ∧ (∀ a, Away g u (color y a ∪ F)) ∧ S i y ∧
      A y F + γ * (2 - 3 * diff (y e) (y f)) ≤
      A (x i) (H i) + (d - γ) + (if i ∈ M then 3 * γ - d else 0) := by
    by_cases hi : i ∈ M
    · refine ⟨_,_,b.even i,b.away i,.inl rfl,?_⟩
      rw [if_pos hi,diff,if_pos (he i hi)]
      linarith
    rw [hm] at hi
    push_neg at hi
    obtain ⟨y,F,hy,hF,hs,hn,hle⟩ := hi
    refine ⟨y,F,hy,hF,hs,?_⟩
    have hi : i ∉ M := fun hi => (not_lt_of_ge hle) ((hm i).mp hi y F hy hF hs hn)
    rw [if_neg hi,diff,if_neg hn]
    linarith only [hle]
  choose y F hy hF hs hcost using hrow
  have hr : RootMass s q (fun i => cutState (y i ∘ r)) := by
    constructor
    · intro i hi
      rcases hs i with h|h
      · exact b.root.1 i (h.symm.trans hi)
      exact (h.2.2.2 hi).elim
    intro j hj
    rw [← b.root.2 j hj]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rcases hs i with h|⟨hn,hx',hy',_⟩
    · rw [h]
    rcases hj with h|⟨_,rfl⟩
    · exact (hn h.1).elim
    rw [if_neg hy',if_neg hx']
  have ha := h.alternative b.mass hy hr hF
  have hle := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hcost i) (b.mass.1 i)
  simp only [A,mul_add,mul_ite,mul_zero,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,← sum_mul,b.mass.2,one_mul] at hle
  simp only [mul_add,sum_add_distrib] at ha
  have hb := b.price h.nonneg
  simp only [mul_sum] at hb ha
  have hmul (x : ℝ) (i) : q i * (6 * x) = 6 * (q i * x) := by ring
  simp only [hmul,mul_sum] at hle
  have hh : γ ≤ (3 * γ - d) * (∑ i ∈ M, q i) := by
    rw [mul_comm]
    linarith only [ha,hb,hle,hc]
  refine ⟨M,hh,?_,fun i hi => ⟨he i hi,(hm i).mp hi⟩⟩
  have hq : 0 ≤ ∑ i ∈ M, q i := sum_nonneg fun i _ => b.mass.1 i
  have hpos : 0 < 3 * γ - d := pos_of_mul_pos_left (hγ.trans_le hh) hq
  exact lt_of_mul_lt_mul_left (by linarith only [hd,hh] :
    (3 * γ - d) * (1/3) < (3 * γ - d) * (∑ i ∈ M, q i)) hpos.le

#print axioms TestFloor.costly_separation
end
end RailBridge.Paired
