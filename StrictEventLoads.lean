import StrictScheduledEvent

/-!
# Edge use after local changes

Each matched edge has one omission for each step and one change at each end.
Changes to different matched edges can occur in the same copy.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [DecidableEq I]
  {L : I → ℕ} {D : Finset I} {N r : ℕ}
  {R : Equiv.Perm (I × Bool)}

/-- The count on a step depends only on the event at its rail. -/
def scheduledStep (D : Finset I) (e : Option (StrictEvent L)) (i : I) (t : Fin (L i)) : ℕ :=
  if i ∈ D then if e = some (.split i t) then 0 else 2 else 1

theorem scheduledStep_sum (D : Finset I) (σ : Fin N → I → Option (StrictEvent L))
    (hone : ∀ z : StrictEvent L, z.edge ∈ D →
      (univ.filter fun s => σ s z.edge = some z).card = r)
    (i : I) (t : Fin (L i)) :
    (∑ s, scheduledStep D (σ s i) i t) = if i ∈ D then 2 * N - 2 * r else N := by
  by_cases hi : i ∈ D
  · have h : (univ.filter fun s => σ s i = some (.split i t)).card = r :=
      hone (.split i t) hi
    have he := filter_card_add_filter_neg_card_eq_card
      (s := univ) (fun s : Fin N => σ s i = some (.split i t))
    rw [h, card_univ, Fintype.card_fin] at he
    simp only [scheduledStep, hi, if_true, sum_ite, sum_const_zero,
      zero_add, sum_const, smul_eq_mul]
    omega
  simp [scheduledStep, hi]

/-- The unique matched port in the orbit of `p`. -/
def matchedPort (R : Equiv.Perm (I × Bool)) (D : Finset I) (p : I × Bool) : I × Bool :=
  if p.1 ∈ D then p else if (R p).1 ∈ D then R p else R (R p)

theorem matchedPort_mem (hD : Matching R D) (p : I × Bool) :
    (matchedPort R D p).1 ∈ D := by
  have hm := hD p
  simp only [Hits] at hm
  unfold matchedPort
  split
  next h => exact h
  next h0 =>
    split
    next h1 => exact h1
    next h1 =>
      by_contra h2
      simp only [h0, h1, h2, if_false] at hm
      omega

theorem matchedPort_same (htri : ∀ p, R (R (R p)) = p)
    (p : I × Bool) : Same R (matchedPort R D p) p := by
  unfold matchedPort
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (htri p))
  · exact Or.inr (Or.inl (htri p))

theorem matchedPort_unique (htri : ∀ p, R (R (R p)) = p) (hD : Matching R D)
    {p q : I × Bool} (hq : q.1 ∈ D) (hs : Same R q p) : q = matchedPort R D p := by
  have hm := hD p
  rcases hs with hs | hs | hs
  · subst q
    simp only [Hits] at hm
    simp [matchedPort, hq]
  · have hqp : q = R (R p) := by
      calc q = R (R (R q)) := (htri q).symm
           _ = R (R p) := by rw [hs]
    subst q
    have h0 : p.1 ∉ D := by
      intro h
      simp only [Hits, h, hq, if_pos] at hm
      omega
    have h1 : (R p).1 ∉ D := by
      intro h
      simp only [Hits, h, hq, if_pos] at hm
      omega
    simp [matchedPort, h0, h1]
  · have hqp : q = R p := by
      calc q = R (R (R q)) := (htri q).symm
           _ = R p := by rw [hs]
    subst q
    have h0 : p.1 ∉ D := by
      intro h
      simp only [Hits, h, hq, if_pos] at hm
      omega
    simp [matchedPort, h0, hq]

private theorem directCap_eq_compl (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (hD : Matching R D)
    {q p : I × Bool} (hq : q.1 ∈ D) (hs : Same R q p) :
    strictCap (L := L) R D (some (.detach q)) p = 1 - matchingCap R D p := by
  have hm := hD q
  have hq1 : (R q).1 ∉ D := by
    intro h
    simp only [Hits, hq, h, if_pos] at hm
    omega
  have hq2 : (R (R q)).1 ∉ D := by
    intro h
    simp only [Hits, hq, h, if_pos] at hm
    omega
  have hrq : R q ≠ q := fun h => hR q (congrArg Prod.fst h.symm)
  have hqr : q ≠ R q := fun h => hrq h.symm
  rcases hs with hs | hs | hs
  · subst p
    simp [strictCap, matchingCap, Same, htri, hq, hq1, hq2, hrq, hqr]
  · subst p
    simp [strictCap, matchingCap, Same, htri, hq, hq1, hq2, hrq, hqr]
  · subst p
    simp [strictCap, matchingCap, Same, htri, hq, hq1, hq2, hrq, hqr]

private theorem scheduledCap_eq (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (hD : Matching R D)
    (w : Option (StrictEvent L)) (hv : ∀ z, w = some z → z.edge ∈ D) (p : I × Bool) :
    strictCap R D w p =
      if w = some (.detach (matchedPort R D p)) then
        1 - matchingCap R D p else matchingCap R D p := by
  cases h : w with
  | none => simp [strictCap, h]
  | some e =>
      have heD := hv e h
      cases e with
      | split i t => simp [strictCap, h]
      | detach q =>
          by_cases hs : Same R q p
          · have hq := matchedPort_unique htri hD heD hs
            have hc := directCap_eq_compl (L := L) hR htri hD heD hs
            rw [hc]
            simp [h, hq]
          · have hn : ¬(q = p ∨ R q = p ∨ R (R q) = p) := by
              simpa only [Same] using hs
            have hne : q ≠ matchedPort R D p := by
              intro hq
              subst q
              exact hs (matchedPort_same (D := D) htri p)
            simp [strictCap, h, hn, hne]

theorem scheduledCap_sum (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (hD : Matching R D)
    (σ : Fin N → I → Option (StrictEvent L))
    (hv : ∀ s i z, σ s i = some z → z.edge ∈ D)
    (hone : ∀ z : StrictEvent L, z.edge ∈ D →
      (univ.filter fun s => σ s z.edge = some z).card = r)
    (p : I × Bool) :
    (∑ s, strictCap R D (σ s (matchedPort R D p).1) p) =
      if (R (R p)).1 ∈ D then r else N - r := by
  have hc : (univ.filter fun s => σ s (matchedPort R D p).1 =
      some (.detach (matchedPort R D p))).card = r :=
    hone (.detach (matchedPort R D p)) (matchedPort_mem hD p)
  have he := filter_card_add_filter_neg_card_eq_card
    (s := univ) (fun s => σ s (matchedPort R D p).1 = some (.detach (matchedPort R D p)))
  rw [hc, card_univ, Fintype.card_fin] at he
  simp_rw [fun s => scheduledCap_eq hR htri hD _ (hv s (matchedPort R D p).1) p]
  by_cases hp : (R (R p)).1 ∈ D <;>
    simp only [matchingCap, hp, if_true, if_false, Nat.sub_self, Nat.sub_zero,
      sum_ite, sum_const_zero, zero_add, add_zero, sum_const, smul_eq_mul, hc, mul_one]
  omega

theorem matching_cover_sum {k : ℕ} {D : Fin (3 * k) → Finset I} {i : I}
    (hcount : (univ.filter fun j => i ∈ D j).card = k) (a b : ℕ) :
    (∑ j, if i ∈ D j then a else b) = k * a + 2 * k * b := by
  have he := filter_card_add_filter_neg_card_eq_card
    (s := univ) (fun j => i ∈ D j)
  rw [hcount, card_univ, Fintype.card_fin] at he
  have ho : (univ.filter fun j => i ∉ D j).card = 2 * k := by omega
  rw [sum_ite, sum_const, sum_const, hcount, ho, smul_eq_mul, smul_eq_mul]

#print axioms scheduledStep_sum
#print axioms scheduledCap_sum

end

end RailBridge.Subdivision
