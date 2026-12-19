import SquareChain
import SquarePorts

/-!
# Interval cuts on subdivided square rails

Interval cuts determine each alternating value on the square caps.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {B : Type} [Fintype B] [DecidableEq B]

private def intervalColor {n : ℕ} (b : B) (l r : Fin n)
    (p : (B × Fin n) × Bool) : Bool :=
  decide (p.1.1 = b ∧
    if p.2 then l.val ≤ p.1.2.val ∧ p.1.2.val < r.val
    else l.val < p.1.2.val ∧ p.1.2.val ≤ r.val)

private theorem interval_toggle_fin {n : ℕ} (l k r : Fin n) (hlr : l < r) :
    ¬((decide (l < k) && decide (k ≤ r)) =
      (decide (l ≤ k) && decide (k < r))) ↔ k = l ∨ k = r := by
  by_cases h₁ : l < k <;> by_cases h₂ : k ≤ r <;>
    by_cases h₃ : l ≤ k <;> by_cases h₄ : k < r <;>
    simp [h₁, h₂, h₃, h₄] <;> omega

private theorem interval_toggle_fin_rev {n : ℕ} (l k r : Fin n) (hlr : l < r) :
    ¬((decide (l ≤ k) && decide (k < r)) =
      (decide (l < k) && decide (k ≤ r))) ↔ k = l ∨ k = r := by
  constructor
  · intro h
    exact (interval_toggle_fin l k r hlr).mp (fun he => h he.symm)
  · intro h he
    exact (interval_toggle_fin l k r hlr).mpr h he.symm

private theorem interval_boundary {n : ℕ} (b : B) (l r : Fin n)
    (hlr : l < r) :
    univ.filter (fun p : (B × Fin n) × Bool =>
      intervalColor b l r p ≠ intervalColor b l r (twin p)) =
      {((b, l), false), ((b, l), true),
        ((b, r), false), ((b, r), true)} := by
  ext p
  obtain ⟨⟨c, k⟩, bit⟩ := p
  cases bit <;> by_cases hcb : c = b
  all_goals simp [intervalColor, twin, hcb,
    interval_toggle_fin l k r hlr, interval_toggle_fin_rev l k r hlr]

private theorem sidePort_value {P : Type} (a : Equiv.Perm (P × Bool))
    (t : P × Bool → Bool) (F : P × Bool → Bool)
    (hF : ∀ p, F (a p) = F p) (p : P × Bool) (k : Bool) :
    F (sidePort a t p k).1 = F p := by
  cases k <;> cases ht : t p <;> simp [sidePort, ht, hF]

private theorem crossing_image {P : Type} [Fintype P] [DecidableEq P]
    (a : Equiv.Perm (P × Bool)) (t : P × Bool → Bool)
    (F : P × Bool → Bool) (hF : ∀ p, F (a p) = F p) :
    univ.filter (fun z : ((P × Bool) × Bool) =>
      F z.1 ≠ F (squareCaps a t z).1) =
      (univ.filter fun p : P × Bool => F p ≠ F (twin p)).image
        (fun p => sidePort a t p true) := by
  ext z
  obtain ⟨p, k, rfl⟩ := sidePort_cases a t z
  have hs (q : P × Bool) (b : Bool) :
      F (sidePort a t q b).1 = F q := sidePort_value a t F hF q b
  cases k
  · simp only [mem_filter, mem_univ, true_and, squareCaps_left]
    rw [hs p false, hs p true]
    simp only [ne_eq, not_true_eq_false, mem_image]
    constructor
    · intro h
      contradiction
    · rintro ⟨q, _, hq⟩
      have hq' : squareSlots a t (q.1, true, q.2) =
          squareSlots a t (p.1, false, p.2) := by
        simpa [squareSlots_apply] using hq
      have hslot := (squareSlots a t).injective hq'
      simp [squareSlots_apply] at hslot
  · simp only [mem_filter, mem_univ, true_and, squareCaps_right]
    rw [hs p true, hs (twin p) false]
    simp only [mem_image]
    constructor
    · intro hp
      exact ⟨p, by simpa using hp, rfl⟩
    · rintro ⟨q, hq, heq⟩
      have heq' : squareSlots a t (q.1, true, q.2) =
          squareSlots a t (p.1, true, p.2) := by
        simpa [squareSlots_apply] using heq
      have hslot := (squareSlots a t).injective heq'
      simp [squareSlots_apply] at hslot
      have hqp : q = p := by
        apply Prod.ext
        · exact hslot.1
        · exact hslot.2
      simpa [hqp] using hq

omit [Fintype B] in
private theorem interval_invariant {n : ℕ} (hn : 2 ≤ n)
    (R : Equiv.Perm (B × Bool))
    (a : Equiv.Perm ((B × Fin n) × Bool))
    (ha : ∀ p, a (chainEnd hn p) = chainEnd hn (R p))
    (hd : ∀ (b : B) (s : ℕ) (h : s + 1 < n),
      a ((b, ⟨s, by omega⟩), true) = ((b, ⟨s + 1, h⟩), false) ∧
      a ((b, ⟨s + 1, h⟩), false) = ((b, ⟨s, by omega⟩), true))
    (b : B) (l r : Fin n) :
    ∀ p, intervalColor b l r (a p) = intervalColor b l r p := by
  rintro ⟨⟨c, k⟩, bit⟩
  cases bit
  · by_cases hk : k.val = 0
    · have hp : ((c, k), false) = chainEnd hn (c, false) := by
        simp [chainEnd]
        exact Fin.ext hk
      rw [hp, ha]
      obtain ⟨e, bit⟩ := R (c, false)
      cases bit
      · simp [intervalColor, chainEnd]
      · simp [intervalColor, chainEnd]
        omega
    · let s := k.val - 1
      have hs : s + 1 < n := by simp [s]; omega
      have hp : ((c, k), false) = ((c, ⟨s + 1, hs⟩), false) := by
        congr 2
        apply Fin.ext
        simp [s]
        omega
      rw [hp, (hd c s hs).2]
      simp only [intervalColor]
      rw [decide_eq_decide]
      by_cases hcb : c = b <;> simp [hcb, s]
      omega
  · by_cases hk : k.val + 1 = n
    · have hk' : k = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        simp
        omega
      rw [hk']
      change intervalColor b l r (a (chainEnd hn (c, true))) =
        intervalColor b l r (chainEnd hn (c, true))
      rw [ha]
      obtain ⟨e, bit⟩ := R (c, true)
      have hlast : ¬n - 1 < r.val := by
        have hr := r.isLt
        omega
      cases bit <;> simp [intervalColor, chainEnd, hlast]
    · have hs : k.val + 1 < n := by omega
      have hp : ((c, k), true) = ((c, ⟨k.val, by omega⟩), true) := by
        congr
      rw [hp, (hd c k.val hs).1]
      simp only [intervalColor]
      rw [decide_eq_decide]
      by_cases hcb : c = b <;> simp [hcb]
      omega

private theorem sidePort_true_injective {P : Type}
    (a : Equiv.Perm (P × Bool)) (t : P × Bool → Bool) :
    Function.Injective (fun p => sidePort a t p true) := by
  intro p q hpq
  have hslot : squareSlots a t (p.1, true, p.2) =
      squareSlots a t (q.1, true, q.2) := by
    simpa [squareSlots_apply] using hpq
  have h := (squareSlots a t).injective hslot
  apply Prod.ext
  · exact congrArg (fun x => x.1) h
  · exact congrArg (fun x => x.2.2) h

private theorem opposite_value {P : Type} (a : Equiv.Perm (P × Bool))
    (t : P × Bool → Bool) (d : ((P × Bool) × Bool) → ℝ)
    (halt : ∀ p, d (squareCaps a t p) = -d p) (p : P × Bool) :
    d (sidePort a t (twin p) true) = d (sidePort a t p true) := by
  calc
    d (sidePort a t (twin p) true) =
        d (squareCaps a t (squareCaps a t (sidePort a t p true))) := by
          simp
    _ = d (sidePort a t p true) := by rw [halt, halt]; ring

private theorem interval_relation {n : ℕ} (hn : 2 ≤ n)
    (R : Equiv.Perm (B × Bool))
    (a : Equiv.Perm ((B × Fin n) × Bool))
    (ha : ∀ p, a (chainEnd hn p) = chainEnd hn (R p))
    (hd : ∀ (b : B) (s : ℕ) (h : s + 1 < n),
      a ((b, ⟨s, by omega⟩), true) = ((b, ⟨s + 1, h⟩), false) ∧
      a ((b, ⟨s + 1, h⟩), false) = ((b, ⟨s, by omega⟩), true))
    (t : (B × Fin n) × Bool → Bool)
    (d : (((B × Fin n) × Bool) × Bool) → ℝ)
    (halt : ∀ p, d (squareCaps a t p) = -d p)
    (hzero : ∀ f : (B × Fin n) × Bool → Bool,
      (univ.filter fun p => f p.1 ≠ f (squareCaps a t p).1).card = 4 →
      ∑ p ∈ univ.filter (fun p => f p.1 ≠ f (squareCaps a t p).1), d p = 0)
    (b : B) (l r : Fin n) (hlr : l < r) :
    d (sidePort a t ((b, l), true) true) +
      d (sidePort a t ((b, r), true) true) = 0 := by
  let F := intervalColor b l r
  let S := univ.filter fun p : (B × Fin n) × Bool => F p ≠ F (twin p)
  let X := univ.filter fun p : (((B × Fin n) × Bool) × Bool) =>
    F p.1 ≠ F (squareCaps a t p).1
  have hF : ∀ p, F (a p) = F p := interval_invariant hn R a ha hd b l r
  have hX : X = S.image (fun p => sidePort a t p true) :=
    crossing_image a t F hF
  have hS : S = {((b, l), false), ((b, l), true),
      ((b, r), false), ((b, r), true)} := interval_boundary b l r hlr
  have hScard : S.card = 4 := by
    rw [hS]
    simp [hlr.ne]
  have hXcard : X.card = 4 := by
    rw [hX, card_image_of_injective _ (sidePort_true_injective a t), hScard]
  have hz := hzero F (by simpa [X] using hXcard)
  have hsum : ∑ p ∈ S, d (sidePort a t p true) = 0 := by
    rw [← sum_image (fun _ _ _ _ h => sidePort_true_injective a t h), ← hX]
    simpa [X] using hz
  rw [hS] at hsum
  have hl := opposite_value a t d halt ((b, l), true)
  have hr := opposite_value a t d halt ((b, r), true)
  have hl' : d (sidePort a t ((b, l), false) true) =
      d (sidePort a t ((b, l), true) true) := by simpa [twin] using hl
  have hr' : d (sidePort a t ((b, r), false) true) =
      d (sidePort a t ((b, r), true) true) := by simpa [twin] using hr
  simp [hlr.ne] at hsum
  linarith

/-- Each alternating cap value vanishes when all four-crossing cuts have zero sum. -/
theorem square_chain_intervals {n : ℕ} (hn : 3 ≤ n)
    (R : Equiv.Perm (B × Bool))
    (a : Equiv.Perm ((B × Fin n) × Bool))
    (ha : ∀ p, a (chainEnd (by omega) p) = chainEnd (by omega) (R p))
    (hd : ∀ (b : B) (s : ℕ) (h : s + 1 < n),
      a ((b, ⟨s, by omega⟩), true) = ((b, ⟨s + 1, h⟩), false) ∧
      a ((b, ⟨s + 1, h⟩), false) = ((b, ⟨s, by omega⟩), true))
    (t : (B × Fin n) × Bool → Bool)
    (d : (((B × Fin n) × Bool) × Bool) → ℝ)
    (halt : ∀ p, d (squareCaps a t p) = -d p)
    (hzero : ∀ f : (B × Fin n) × Bool → Bool,
      (univ.filter fun p => f p.1 ≠ f (squareCaps a t p).1).card = 4 →
      ∑ p ∈ univ.filter (fun p => f p.1 ≠ f (squareCaps a t p).1), d p = 0) :
    ∀ p, d p = 0 := by
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨1, by omega⟩
  let z₂ : Fin n := ⟨2, by omega⟩
  have rel (b : B) (l r : Fin n) (h : l < r) :=
    interval_relation (by omega) R a ha hd t d halt hzero b l r h
  have base (b : B) : d (sidePort a t ((b, z₀), true) true) = 0 := by
    have h01 := rel b z₀ z₁ (by simp [z₀, z₁])
    have h02 := rel b z₀ z₂ (by simp [z₀, z₂])
    have h12 := rel b z₁ z₂ (by simp [z₁, z₂])
    linarith
  have allTrue (b : B) (k : Fin n) :
      d (sidePort a t ((b, k), true) true) = 0 := by
    by_cases hk : k = z₀
    · simpa [hk] using base b
    · have hkpos : z₀ < k := by
        have hkval : k.val ≠ 0 := by
          intro hval
          apply hk
          apply Fin.ext
          simpa [z₀] using hval
        simpa [z₀] using Nat.pos_of_ne_zero hkval
      have h := rel b z₀ k hkpos
      linarith [base b]
  have allPort (p : (B × Fin n) × Bool) :
      d (sidePort a t p true) = 0 := by
    obtain ⟨⟨b, k⟩, bit⟩ := p
    cases bit
    · have h := opposite_value a t d halt ((b, k), true)
      simpa [twin, allTrue b k] using h
    · exact allTrue b k
  intro p
  obtain ⟨q, bit, rfl⟩ := sidePort_cases a t p
  cases bit
  · have h := halt (sidePort a t q false)
    rw [squareCaps_left, allPort q] at h
    linarith
  · exact allPort q

#print axioms square_chain_intervals

end

end RailBridge.Subdivision
