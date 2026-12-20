import OpenShore

/-!
# A root with four edges

The pair law at corner 0 puts one copy on each root edge with mean `1 / 2`.
A minimum selection thus decreases the root cost by `1 / 6`.
-/
namespace CutParityLaw

open Finset

noncomputable section

open RailBridge

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

/-- Add the root and its incident edges to a shore. -/
def close {P : Type} (g : E → V × V) (a : P → V) : E ⊕ P → Option V × Option V
  | .inl e => (some (g e).1, some (g e).2)
  | .inr j => (some (a j), none)

/-- Corner 0 has one response for each pattern with value more than zero and maximum mean cost `2 / 3`. -/
def Terminal (g : E → V × V) (a : Fin 4 → V) : Prop :=
  ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
    ∃ m : Pattern → E → ℕ,
      (∀ p, 0 < corner 0 p.1 p.2 → Fills g a p (m p)) ∧
      mean (corner 0) (fun p => price c (m p)) ≤ (2/3) * ∑ e, c e

/-- Each shore obeys the `Terminal` condition. -/
theorem Shore.terminal (h : Shore g a) : Terminal g a := by
  intro c hc
  obtain ⟨m,hm,hcost⟩ := h c hc
  exact ⟨m,fun p _ => hm p,hcost 0⟩

private def closedCopies (m : E → ℕ) (p : Pattern) : E ⊕ Fin 4 → ℕ
  | .inl e => m e
  | .inr j => (parity p j).toNat

private theorem Fills.close_even {p : Pattern} {m : E → ℕ} (hm : Fills g a p m)
    (z : Option V → Bool) : Even (crossing (close g a) (closedCopies m p) z) := by
  let f (v : V) := z (some v) ^^ z none
  have h (x y b : Bool) : ((x ^^ b) ≠ (y ^^ b)) ↔ x ≠ y := by
    cases x <;> cases y <;> cases b <;> decide
  have hd (x y : Bool) : (x ^^ y) = true ↔ x ≠ y := by
    cases x <;> cases y <;> decide
  rw [crossing,Fintype.sum_sum_type]
  simpa only [close,closedCopies,crossing,pins,Function.comp_def,f,h,hd] using hm.even f

private theorem Fills.close_connected {p : Pattern} {m : E → ℕ} (hm : Fills g a p m)
    (hp : 0 < corner 0 p.1 p.2) :
    Connected (close g a) (univ.filter fun e => 0 < closedCopies m p e) := by
  have hne : p.1 ≠ 3 := by
    intro he
    simp +decide [he,corner] at hp
  have hx : ∀ q : Pattern, q.1 ≠ 3 → ∃ j, parity q j = true := by decide
  obtain ⟨j,hj⟩ := hx p hne
  intro z hz i k
  have hroot : z (some (a j)) = z none :=
    hz (.inr j) (mem_filter.mpr ⟨mem_univ _,by simp [closedCopies,hj]⟩)
  have hs (v : Option V) : z v = z none := by
    cases v with
    | none => rfl
    | some v =>
      apply Eq.trans _ hroot
      apply hm.connected (fun w => z (some w)) _ v (a j)
      intro e he
      exact hz (.inl e) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
  exact (hs i).trans (hs k).symm

theorem mean_bit (k : Fin 3) (j : Fin 4) :
    mean (corner k) (fun p => ((parity p j).toNat : ℝ)) = 1 / 2 := by
  have h := (feasibleRegion_iff_moments.mp
    ⟨(corner_valid k).1, (corner_valid k).2.1⟩).2.1 j
  rw [← h, bitMass, mean, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_
  cases hb : stateBit s b j <;> simp [parity, hb]

theorem corner_choice (k : Fin 3) (f : Pattern → ℝ) :
    ∃ p, 0 < corner k p.1 p.2 ∧ f p ≤ mean (corner k) f := by
  have h := (corner_valid k).2.1.1
  have ht : ∑ p : Pattern, corner k p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact h.2
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  by_contra! hn
  have hlt : (∑ p : Pattern, corner k p.1 p.2 * mean (corner k) f) <
      mean (corner k) f := by
    apply sum_lt_sum
    · intro q _
      rcases (h.1 q.1 q.2).eq_or_lt with he | he
      · rw [← he, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (hn q he).le he.le
    have hh := (h.1 p.1 p.2).lt_of_ne hp.symm
    exact ⟨p, mem_univ _, mul_lt_mul_of_pos_left (hn p hh) hh⟩
  rw [← sum_mul, ht, one_mul] at hlt
  exact lt_irrefl _ hlt

private theorem mean_root_price (c : Fin 4 → ℝ) :
    mean (corner 0) (fun p => ∑ j, c j * (parity p j).toNat) = (1/2) * ∑ j, c j := by
  unfold mean
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mean_bit 0 j, mean, sum_mul]
  exact sum_congr rfl fun p _ => by ring

/-- A `Terminal` graph gives a connected even walk with maximum cost `2 / 3` on internal edges and `1 / 2` on root edges. -/
theorem Terminal.close_walk (ht : Terminal g a)
    (c : E ⊕ Fin 4 → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ m, Connected (close g a) (univ.filter fun e => 0 < m e) ∧
      (∀ z, Even (crossing (close g a) m z)) ∧
      price c m ≤ (2/3) * ∑ e, c e - (1/6) * ∑ j, c (.inr j) := by
  let d := fun e => c (.inl e)
  obtain ⟨m,hm,hcost⟩ := ht d (fun e => hc _)
  obtain ⟨p,hp,hle⟩ := corner_choice 0 (fun q => price c (closedCopies (m q) q))
  refine ⟨_,(hm p hp).close_connected hp,(hm p hp).close_even,hle.trans ?_⟩
  have he (q) : price c (closedCopies (m q) q) = price d (m q) +
      ∑ j, c (.inr j) * (parity q j).toNat := by
    rw [price,Fintype.sum_sum_type]
    rfl
  simp_rw [he]
  simp only [mean,mul_add,sum_add_distrib]
  rw [show (∑ q : Pattern, corner 0 q.1 q.2 * ∑ j, c (.inr j) * (parity q j).toNat) = _
    from mean_root_price (fun j => c (.inr j)),Fintype.sum_sum_type c]
  unfold mean at hcost
  dsimp [d] at hcost ⊢
  linarith

#print axioms mean_bit
#print axioms corner_choice
#print axioms Shore.terminal
#print axioms Terminal.close_walk

end
end CutParityLaw
