import OpenShore

/-!
# A root with four edges

The uniform pair law has one copy of each root edge with probability one half.
A minimum choice thus saves one sixth of the root cost.
-/
namespace CutParityLaw

open Finset

noncomputable section

open RailBridge

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

/-- Add the root and its four edges to a shore. -/
def close (g : E → V × V) (a : Fin 4 → V) : E ⊕ Fin 4 → Option V × Option V
  | .inl e => (some (g e).1, some (g e).2)
  | .inr j => (some (a j), none)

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

private theorem mean_root_price (c : Fin 4 → ℝ) :
    mean (corner 0) (fun p => ∑ j, c j * (parity p j).toNat) = (1/2) * ∑ j, c j := by
  unfold mean
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h := (feasibleRegion_iff_moments.mp
    ⟨(corner_valid 0).1,(corner_valid 0).2.1⟩).2.1 j
  rw [← h,bitMass,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  cases hb : stateBit s b j <;> simp [parity,hb]

private theorem pair_choice (f : Pattern → ℝ) :
    ∃ p, 0 < corner 0 p.1 p.2 ∧ f p ≤ mean (corner 0) f := by
  have h := (corner_valid 0).2.1.1
  have ht : ∑ p : Pattern, corner 0 p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact h.2
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  by_contra! hn
  have hlt : (∑ p : Pattern, corner 0 p.1 p.2 * mean (corner 0) f) <
      mean (corner 0) f := by
    apply sum_lt_sum
    · intro q _
      rcases (h.1 q.1 q.2).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hn q he).le he.le
    have hh := (h.1 p.1 p.2).lt_of_ne hp.symm
    exact ⟨p,mem_univ _,mul_lt_mul_of_pos_left (hn p hh) hh⟩
  rw [← sum_mul,ht,one_mul] at hlt
  exact (lt_irrefl _ hlt)

/-- A connected even walk costs at most two thirds on internal edges and one half at the root. -/
theorem Shore.close_walk (hs : Shore g a)
    (c : E ⊕ Fin 4 → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ m, Connected (close g a) (univ.filter fun e => 0 < m e) ∧
      (∀ z, Even (crossing (close g a) m z)) ∧
      price c m ≤ (2/3) * ∑ e, c e - (1/6) * ∑ j, c (.inr j) := by
  let d := fun e => c (.inl e)
  obtain ⟨m,hm,hcost⟩ := hs d (fun e => hc _)
  obtain ⟨p,hp,hle⟩ := pair_choice (fun q => price c (closedCopies (m q) q))
  refine ⟨_,(hm p).close_connected hp,(hm p).close_even,hle.trans ?_⟩
  have he (q) : price c (closedCopies (m q) q) = price d (m q) +
      ∑ j, c (.inr j) * (parity q j).toNat := by
    rw [price,Fintype.sum_sum_type]
    rfl
  simp_rw [he]
  simp only [mean,mul_add,sum_add_distrib]
  rw [show (∑ q : Pattern, corner 0 q.1 q.2 * ∑ j, c (.inr j) * (parity q j).toNat) = _
    from mean_root_price (fun j => c (.inr j)),Fintype.sum_sum_type c]
  have h := hcost 0
  unfold mean at h
  dsimp [d] at h ⊢
  linarith

#print axioms Shore.close_walk

end
end CutParityLaw
