import SmallDegreeConnector
import PinIncidence
import PathSubtour

/-!
# Long cuts on four-port blocks

Each corner-zero pattern has two active ports and two inactive ports.
A cut with no selected edge has twelve or more outlet edges.
-/

namespace CutParityLaw

open Finset

noncomputable section

variable {I B : Type} [Fintype I] [Fintype B]

/-- Each nonconstant cut has a minimum of twelve outlet edges or has more edges than a side limit. -/
def LongCuts (g : B → I × I) (a : Fin 4 → I) : Prop :=
  ∀ z : I → Bool, PathSubtour.Nonconstant z →
    12 ≤ outlet g a z ∨
    2 * (univ.filter fun i => z i = true).card < outlet g a z ∨
    2 * ((univ.filter fun i => z i = false).card + 1) < outlet g a z

private theorem corner0_bit_count (q : Pattern) (hq : 0 < corner 0 q.1 q.2) (b : Bool) :
    (∑ j : Fin 4, if parity q j = b then 1 else 0) = 2 := by
  rw [Fin.sum_univ_four]
  rcases q with ⟨s, c⟩
  fin_cases s <;> cases c <;> cases b <;>
    simp_all [corner, parity, stateBit, baseBit]

omit [Fintype I] in
private theorem crossing_not (g : B → I × I) (w : I → Bool) :
    crossing g (fun _ => 1) (fun i => !w i) = crossing g (fun _ => 1) w := by
  apply sum_congr rfl
  intro b _
  dsimp only
  cases w (g b).1 <;> cases w (g b).2 <;> rfl

private theorem crossing_add_unused_le [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    {p : Pattern} {t : I → Pattern} (ht : ∀ i, 0 < corner 0 (t i).1 (t i).2)
    {S : Finset B}
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (w : I → Bool) (hw : ∀ b ∈ S, w (lower e b).1 = w (lower e b).2) :
    crossing (lower e) (fun _ => 1) w +
      (∑ j : Fin 4, if w (u j).1 = true ∧ parity p j = false then 1 else 0) ≤
      2 * (univ.filter fun i => w i = true).card := by
  let d (q : I × Fin 4) : ℕ :=
    if w q.1 = true ∧ parity (t q.1) q.2 = false then 1 else 0
  have htot := pin_total hu d
  have hlhs : (∑ i, ∑ j, d (i, j)) = 2 * (univ.filter fun i => w i = true).card := by
    have hinner (i : I) : (∑ j, d (i, j)) = if w i = true then 2 else 0 := by
      cases h : w i <;> simp [d, h, corner0_bit_count (t i) (ht i) false]
    simp [hinner, sum_ite, Nat.mul_comm]
  have hroot : (∑ j, d (u j)) =
      ∑ j : Fin 4, if w (u j).1 = true ∧ parity p j = false then 1 else 0 :=
    sum_congr rfl fun j _ => by simp [d, hr j]
  have hedge : crossing (lower e) (fun _ => 1) w ≤ ∑ b, (d (e b).2 + d (e b).1) := by
    refine sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ S
    · simp [hw b hb]
    · have h1 : parity (t (e b).1.1) (e b).1.2 = false :=
        Bool.eq_false_iff.mpr (mt (he b).1.mp hb)
      have h2 : parity (t (e b).2.1) (e b).2.2 = false :=
        Bool.eq_false_iff.mpr (mt (he b).2.mp hb)
      simp only [lower, d, h1, h2, and_true]
      cases w (e b).1.1 <;> cases w (e b).2.1 <;> decide
  omega

private theorem root_pins_le_two_of_zero
    {p : Pattern} (hp : 0 < corner 0 p.1 p.2) {f : Fin 4 → Bool}
    (hf0 : pins p f = 0) :
    (∀ j, f j = true → parity p j = false) ∧
      (∑ j : Fin 4, (f j).toNat) ≤ 2 := by
  have hfalse : ∀ j, f j = true → parity p j = false := by
    intro j hj
    have hterm := (sum_eq_zero_iff.mp hf0) j (mem_univ j)
    cases h : parity p j <;> simp_all
  refine ⟨hfalse, (sum_le_sum fun j _ => ?_).trans_eq (corner0_bit_count p hp false)⟩
  cases hfj : f j
  · simp
  · simp [hfalse j hfj]

private theorem pair_outlet_zero [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    {p : Pattern} (hp : 0 < corner 0 p.1 p.2)
    {t : I → Pattern} (ht : ∀ i, 0 < corner 0 (t i).1 (t i).2)
    {S : Finset B}
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (w : I → Bool) (hn : PathSubtour.Nonconstant w)
    (hw : ∀ b ∈ S, w (lower e b).1 = w (lower e b).2)
    (hz0 : pins p (fun j => w (u j).1) = 0) :
    12 ≤ outlet (lower e) (Prod.fst ∘ u) w := by
  obtain ⟨hfalse, hroot2⟩ := root_pins_le_two_of_zero hp hz0
  have htrue_le : outlet (lower e) (Prod.fst ∘ u) w ≤
      2 * (univ.filter fun i => w i = true).card := by
    have h1 := crossing_add_unused_le hu ht hr he w hw
    have hroot_eq : (∑ j : Fin 4, (w (u j).1).toNat) =
        ∑ j : Fin 4, if w (u j).1 = true ∧ parity p j = false then 1 else 0 :=
      sum_congr rfl fun j _ => by cases hwj : w (u j).1 <;> simp [hfalse j, hwj]
    unfold outlet
    simpa [Function.comp_apply, hroot_eq] using h1
  have hfalse_le : outlet (lower e) (Prod.fst ∘ u) w ≤
      2 * ((univ.filter fun i => w i = false).card + 1) := by
    have h1 := crossing_add_unused_le hu ht hr he (fun i => !w i) (fun b hb => by simp [hw b hb])
    rw [crossing_not] at h1
    simp only [Bool.not_eq_true'] at h1
    unfold outlet
    simp only [Function.comp_apply]
    omega
  rcases hd w hn with h12 | hlt | hlt <;> omega

/-- A nonconstant cut without selected edges has twelve or more outlet edges. -/
theorem pair_outlet {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (p : Pattern) (hp : 0 < corner 0 p.1 p.2)
    (t : I → Pattern) (ht : ∀ i, 0 < corner 0 (t i).1 (t i).2)
    (S : Finset B)
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (z : I → Bool) (hn : PathSubtour.Nonconstant z)
    (hz : ∀ b ∈ S, z (lower e b).1 = z (lower e b).2) :
    12 ≤ outlet (lower e) (Prod.fst ∘ u) z := by
  let m (b : B) : ℕ := if b ∈ S then 1 else 0
  have hm : ∀ b, (parity (t (e b).1.1) (e b).1.2).toNat = m b % 2 ∧
      (parity (t (e b).2.1) (e b).2.2).toNat = m b % 2 := by
    intro b
    by_cases hb : b ∈ S
    · simp [m, hb, (he b).1.mpr hb, (he b).2.mpr hb]
    · simp [m, hb, Bool.eq_false_iff.mpr (mt (he b).1.mp hb),
        Bool.eq_false_iff.mpr (mt (he b).2.mp hb)]
  have hbal := pin_balance hu p t m hr hm (fun q => z q.1)
  have hchild : Even (∑ i : I, pins (t i) (fun _ => z i)) :=
    even_sum _ fun i _ => pins_constant (t i) (z i)
  have hcross : crossing e m (fun q => z q.1) = 0 := by
    refine sum_eq_zero fun b _ => ?_
    by_cases hb : b ∈ S
    · have hzb := hz b hb
      simp [lower] at hzb
      simp [hzb]
    · simp [m, hb]
  rw [hcross, zero_add] at hbal
  have heven : Even (pins p (fun j => z (u j).1)) :=
    (Nat.even_add.mp hbal).mp hchild
  have hsum : pins p (fun j => z (u j).1) + pins p (fun j => !z (u j).1) = 2 := by
    unfold pins
    rw [← sum_add_distrib, ← corner0_bit_count p hp true]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    cases z (u j).1 <;> cases parity p j <;> rfl
  obtain ⟨k, hk⟩ := heven
  have hcases : pins p (fun j => z (u j).1) = 0 ∨ pins p (fun j => !z (u j).1) = 0 := by omega
  rcases hcases with hz0 | hnz0
  · exact pair_outlet_zero hu hd hp ht hr he z hn hz hz0
  · have hnc' : PathSubtour.Nonconstant (fun i => !z i) := by
      obtain ⟨a, b, hab⟩ := hn
      exact ⟨a, b, by simpa using hab⟩
    have h12 := pair_outlet_zero hu hd hp ht hr he (fun i => !z i) hnc'
      (fun b hb => by simp [hz b hb]) hnz0
    have hle2 := (root_pins_le_two_of_zero hp hnz0).2
    have hroot4 :
        (∑ j : Fin 4, (!z (u j).1).toNat) + (∑ j : Fin 4, (z (u j).1).toNat) = 4 := by
      rw [← sum_add_distrib]
      calc
        (∑ j : Fin 4, ((!z (u j).1).toNat + (z (u j).1).toNat)) = ∑ _ : Fin 4, 1 :=
          sum_congr rfl fun j _ => by cases z (u j).1 <;> rfl
        _ = 4 := by simp
    unfold outlet at h12 ⊢
    rw [crossing_not] at h12
    simp only [Function.comp_apply] at h12 ⊢
    omega

#print axioms pair_outlet

end
end CutParityLaw
