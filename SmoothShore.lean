import ShoreRoot

/-!
# Two new edges across a shore

A corner distribution with the same parity on two pairs removes the root vertex.
Two new edges replace the four boundary edges with mean cost `1 / 2` for each edge.
-/
namespace CutParityLaw

open Finset

noncomputable section

open RailBridge

section Endpoints

variable {V E : Type} {g : E → V × V} {a : Fin 4 → V}

/-- Add two new edges between two pairs of attachment vertices of a shore. -/
def smooth (g : E → V × V) (a : Fin 4 → V) (σ : Equiv.Perm (Fin 4)) : E ⊕ Bool → V × V
  | .inl e => g e
  | .inr false => (a (σ 0), a (σ 1))
  | .inr true => (a (σ 2), a (σ 3))

/-- The permutation for the pairs `(0, 2)` and `(1, 3)`. -/
def pair02_13 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- The permutation for the pairs `(0, 3)` and `(1, 2)`. -/
def pair03_12 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3

theorem smooth_pair02_13_false : smooth g a pair02_13 (.inr false) = (a 0, a 2) := by
  simp +decide [smooth, pair02_13, Equiv.swap_apply_def]

theorem smooth_pair02_13_true : smooth g a pair02_13 (.inr true) = (a 1, a 3) := by
  simp +decide [smooth, pair02_13, Equiv.swap_apply_def]

theorem smooth_pair03_12_false : smooth g a pair03_12 (.inr false) = (a 0, a 3) := by
  simp +decide [smooth, pair03_12, Equiv.swap_apply_def]

theorem smooth_pair03_12_true : smooth g a pair03_12 (.inr true) = (a 1, a 2) := by
  simp +decide [smooth, pair03_12, Equiv.swap_apply_def]

end Endpoints

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

private def smoothCopies (σ : Equiv.Perm (Fin 4)) (m : E → ℕ) (p : Pattern) : E ⊕ Bool → ℕ
  | .inl e => m e
  | .inr false => (parity p (σ 0)).toNat
  | .inr true => (parity p (σ 2)).toNat

private theorem Fills.smooth_connected {σ : Equiv.Perm (Fin 4)} {p : Pattern} {m : E → ℕ}
    (hm : Fills g a p m) :
    Connected (smooth g a σ) (univ.filter fun e => 0 < smoothCopies σ m p e) := by
  intro z hz i j
  apply hm.connected z _ i j
  intro e he
  exact hz (.inl e) (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)

private theorem Fills.smooth_even {σ : Equiv.Perm (Fin 4)} {p : Pattern} {m : E → ℕ}
    (hm : Fills g a p m)
    (hp : parity p (σ 0) = parity p (σ 1) ∧ parity p (σ 2) = parity p (σ 3))
    (z : V → Bool) : Even (crossing (smooth g a σ) (smoothCopies σ m p) z) := by
  have hpair (x y b : Bool) :
      (if x ≠ y then b.toNat else 0) % 2 =
        ((if x then b.toNat else 0) + (if y then b.toNat else 0)) % 2 := by
    cases x <;> cases y <;> cases b <;> decide
  have hpins : pins p (z ∘ a) =
      ((if z (a (σ 0)) then (parity p (σ 0)).toNat else 0) +
       (if z (a (σ 1)) then (parity p (σ 1)).toNat else 0)) +
      ((if z (a (σ 2)) then (parity p (σ 2)).toNat else 0) +
       (if z (a (σ 3)) then (parity p (σ 3)).toNat else 0)) := by
    unfold pins
    rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
    simp only [Function.comp_apply]
    omega
  have hcross : crossing (smooth g a σ) (smoothCopies σ m p) z =
      crossing g m z +
        (if z (a (σ 0)) ≠ z (a (σ 1)) then (parity p (σ 0)).toNat else 0) +
        (if z (a (σ 2)) ≠ z (a (σ 3)) then (parity p (σ 2)).toNat else 0) := by
    rw [crossing, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [smooth, smoothCopies, crossing]
    omega
  have hev := Nat.even_iff.mp (hm.even z)
  rw [Nat.even_iff, hcross]
  rw [hpins, ← hp.1, ← hp.2] at hev
  have h1 := hpair (z (a (σ 0))) (z (a (σ 1))) (parity p (σ 0))
  have h2 := hpair (z (a (σ 2))) (z (a (σ 3))) (parity p (σ 2))
  omega

/-- A shore with the same parity on each pair at `corner k` gives a connected even walk. Its maximum cost is `2 / 3` on internal edges and `1 / 2` on the two new edges. -/
theorem Shore.smooth_walk (hs : Shore g a) (σ : Equiv.Perm (Fin 4)) (k : Fin 3)
    (hp : ∀ p : Pattern, 0 < corner k p.1 p.2 →
      parity p (σ 0) = parity p (σ 1) ∧ parity p (σ 2) = parity p (σ 3))
    (c : E ⊕ Bool → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ m, Connected (smooth g a σ) (univ.filter fun e => 0 < m e) ∧
      (∀ z, Even (crossing (smooth g a σ) m z)) ∧
      price c m ≤ (2 / 3) * ∑ e, c e - (1 / 6) * (c (.inr false) + c (.inr true)) := by
  let d := fun e => c (.inl e)
  obtain ⟨m, hm, hcost⟩ := hs d (fun e => hc _)
  obtain ⟨p, hpk, hle⟩ := corner_choice k (fun q => price c (smoothCopies σ (m q) q))
  refine ⟨smoothCopies σ (m p) p, (hm p).smooth_connected, (hm p).smooth_even (hp p hpk),
    hle.trans ?_⟩
  have he (q : Pattern) : price c (smoothCopies σ (m q) q) = price d (m q) +
      c (.inr false) * (parity q (σ 0)).toNat +
      c (.inr true) * (parity q (σ 2)).toNat := by
    rw [price, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [smoothCopies, price, d]
    ring
  have hmean : mean (corner k) (fun q => price c (smoothCopies σ (m q) q)) =
      mean (corner k) (fun q => price d (m q)) +
        c (.inr false) * mean (corner k) (fun q => ((parity q (σ 0)).toNat : ℝ)) +
        c (.inr true) * mean (corner k) (fun q => ((parity q (σ 2)).toNat : ℝ)) := by
    simp_rw [he]
    simp only [mean, mul_add, sum_add_distrib, mul_sum]
    congr 1
    · congr 1
      refine sum_congr rfl fun q _ => ?_
      ring
    · refine sum_congr rfl fun q _ => ?_
      ring
  rw [hmean, mean_bit k (σ 0), mean_bit k (σ 2), Fintype.sum_sum_type c, Fintype.sum_bool]
  have hk := hcost k
  dsimp [d] at hk ⊢
  linarith

/-- Each pattern with value more than zero at `corner 1` has the same parity on `(0, 2)` and on `(1, 3)`. -/
theorem corner1_pair02_13 (p : Pattern) (hp : 0 < corner 1 p.1 p.2) :
    parity p (pair02_13 0) = parity p (pair02_13 1) ∧
      parity p (pair02_13 2) = parity p (pair02_13 3) := by
  rcases p with ⟨s, b⟩
  fin_cases s <;> cases b <;>
    simp +decide [corner, pair02_13, parity, stateBit, baseBit] at hp ⊢

/-- Each pattern with value more than zero at `corner 2` has the same parity on `(0, 3)` and on `(1, 2)`. -/
theorem corner2_pair03_12 (p : Pattern) (hp : 0 < corner 2 p.1 p.2) :
    parity p (pair03_12 0) = parity p (pair03_12 1) ∧
      parity p (pair03_12 2) = parity p (pair03_12 3) := by
  rcases p with ⟨s, b⟩
  fin_cases s <;> cases b <;>
    simp +decide [corner, pair03_12, parity, stateBit, baseBit] at hp ⊢

/-- A shore gives a connected even walk on the pairs `(0, 2)` and `(1, 3)` from `corner 1`. -/
theorem Shore.smooth_walk_02_13 (hs : Shore g a)
    (c : E ⊕ Bool → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ m, Connected (smooth g a pair02_13) (univ.filter fun e => 0 < m e) ∧
      (∀ z, Even (crossing (smooth g a pair02_13) m z)) ∧
      price c m ≤ (2 / 3) * ∑ e, c e - (1 / 6) * (c (.inr false) + c (.inr true)) :=
  hs.smooth_walk pair02_13 1 corner1_pair02_13 c hc

/-- A shore gives a connected even walk on the pairs `(0, 3)` and `(1, 2)` from `corner 2`. -/
theorem Shore.smooth_walk_03_12 (hs : Shore g a)
    (c : E ⊕ Bool → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ m, Connected (smooth g a pair03_12) (univ.filter fun e => 0 < m e) ∧
      (∀ z, Even (crossing (smooth g a pair03_12) m z)) ∧
      price c m ≤ (2 / 3) * ∑ e, c e - (1 / 6) * (c (.inr false) + c (.inr true)) :=
  hs.smooth_walk pair03_12 2 corner2_pair03_12 c hc

#print axioms Shore.smooth_walk
#print axioms corner1_pair02_13
#print axioms corner2_pair03_12
#print axioms Shore.smooth_walk_02_13
#print axioms Shore.smooth_walk_03_12

end
end CutParityLaw
