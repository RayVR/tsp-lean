import StrictEventSchedule
import PortDeletion

/-!
# One-event walk counts

A matching walk can omit one doubled step or detach one matched endpoint.
Each choice preserves degree parity.
-/

namespace RailBridge.Subdivision

open Finset RailBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)} {L : I → ℕ}

/-- The rail count before a possible omitted step. -/
def strictBase (D : Finset I) (e : Option (StrictEvent L)) (i : I) : ℕ :=
  match e with
  | some (.split u _) => if i = u then 0 else if i ∈ D then 2 else 1
  | _ => if i ∈ D then 2 else 1

/-- The usual matching path uses two of the three cap edges. -/
def matchingCap (R : Equiv.Perm (I × Bool)) (D : Finset I) (p : I × Bool) : ℕ :=
  if (R (R p)).1 ∈ D then 0 else 1

/-- A detached endpoint uses the edge opposite its matched port. -/
def strictCap (R : Equiv.Perm (I × Bool)) (D : Finset I)
    (e : Option (StrictEvent L)) (p : I × Bool) : ℕ :=
  match e with
  | some (.detach q) =>
      if q = p ∨ R q = p ∨ R (R q) = p then
        if p = R q then 1 else 0 else matchingCap R D p
  | _ => matchingCap R D p

omit [Fintype I] [DecidableEq I] in
private theorem orbit_ne (hR : ∀ p, p.1 ≠ (R p).1) (p : I × Bool) :
    p ≠ R p := fun h => hR p (congrArg Prod.fst h)

omit [Fintype I] [DecidableEq I] in
private theorem orbit_two_ne (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) : p ≠ R (R p) := by
  intro h
  exact hR (R (R p)) (by rw [htri]; exact congrArg Prod.fst h.symm)

omit [Fintype I] in
theorem matchingCap_connect_at (htri : ∀ p, R (R (R p)) = p)
    {D : Finset I} (hD : Matching R D) {g : I × Bool → Bool}
    (p : I × Bool)
    (hcap : ∀ u, Same R p u → 0 < matchingCap R D u → g u = g (R u)) :
    g p = g (R p) := by
  by_cases hp : (R (R p)).1 ∈ D
  · have h0 := hD p
    have h1 : p.1 ∉ D := by
      intro h
      simp only [Hits, h, hp, if_pos] at h0
      omega
    have h2 : (R p).1 ∉ D := by
      intro h
      simp only [Hits, h, hp, if_pos] at h0
      omega
    have a := hcap (R p) (Or.inr (Or.inl rfl)) (by simp [matchingCap, htri, h1])
    have b := hcap (R (R p)) (Or.inr (Or.inr rfl)) (by simp [matchingCap, htri, h2])
    rw [htri] at b
    exact b.symm.trans a.symm
  exact hcap p (Or.inl rfl) (by simp [matchingCap, hp])

omit [Fintype I] in
private theorem matching_even (htri : ∀ p, R (R (R p)) = p)
    {D : Finset I} (hD : Matching R D) (p : I × Bool) :
    Even ((if p.1 ∈ D then 2 else 1) + matchingCap R D p +
      matchingCap R D (R.symm p)) := by
  have hs : R.symm p = R (R p) := by
    apply R.injective
    rw [R.apply_symm_apply, htri]
  have hm := hD p
  rw [hs]
  simp only [Hits, matchingCap, htri] at hm ⊢
  rw [Nat.even_iff]
  split_ifs at hm ⊢ <;> omega

omit [Fintype I] in
private theorem direct_even (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) {D : Finset I} (hD : Matching R D)
    (q : I × Bool) (hq : q.1 ∈ D) (p : I × Bool) :
    Even (strictBase D (some (.detach q : StrictEvent L)) p.1 +
      strictCap (L := L) R D (some (.detach q)) p +
      strictCap (L := L) R D (some (.detach q)) (R.symm p)) := by
  have hq1 : (R q).1 ∉ D := by
    intro h
    have hm := hD q
    simp only [Hits, hq, h, if_pos] at hm
    omega
  have hq2 : (R (R q)).1 ∉ D := by
    intro h
    have hm := hD q
    simp only [Hits, hq, h, if_pos] at hm
    omega
  have hs (u : I × Bool) : R.symm u = R (R u) := by
    apply R.injective
    rw [R.apply_symm_apply, htri]
  have hrq : R q ≠ q := (orbit_ne hR q).symm
  by_cases hp : Same R q p
  · rcases hp with hp | hp | hp
    · subst p
      rw [hs]
      simp [strictBase, strictCap, Same, matchingCap, htri, hq, hq1, hq2,
        orbit_ne hR q, orbit_two_ne hR htri q, hrq]
    · subst p
      rw [hs]
      simp [strictBase, strictCap, Same, matchingCap, htri, hq, hq1, hq2,
        orbit_ne hR q, orbit_two_ne hR htri q, hrq]
    · subst p
      rw [hs]
      simp [strictBase, strictCap, Same, matchingCap, htri, hq, hq1, hq2,
        orbit_ne hR q, orbit_two_ne hR htri q, hrq]
  have hp' : ¬Same R q (R.symm p) := by
    intro h
    exact hp (same_trans htri h (Or.inr (Or.inl (R.apply_symm_apply p))))
  have hn : ¬(q = p ∨ R q = p ∨ R (R q) = p) := by simpa only [Same] using hp
  have hn' : ¬(q = R.symm p ∨ R q = R.symm p ∨ R (R q) = R.symm p) := by
    simpa only [Same] using hp'
  simpa [strictBase, strictCap, hn, hn'] using matching_even htri hD p

omit [Fintype I] in
/-- Each valid table has even degree at each port. -/
theorem strict_event_even (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (D : Finset I) (hD : Matching R D)
    (e : Option (StrictEvent L)) (he : ∀ z, e = some z → z.edge ∈ D) (p : I × Bool) :
    Even (strictBase D e p.1 + strictCap R D e p + strictCap R D e (R.symm p)) := by
  cases e with
  | none => simpa [strictBase, strictCap] using matching_even htri hD p
  | some e =>
      have heD := he e rfl
      cases e with
      | detach q => exact direct_even hR htri hD q heD p
      | split i s =>
          have hm := matching_even htri hD p
          by_cases hpi : p.1 = i
          · subst i
            have hpD : p.1 ∈ D := by simpa [StrictEvent.edge] using heD
            have hx : Even (matchingCap R D p + matchingCap R D (R.symm p)) := by
              apply (Nat.even_add.mp (by simpa [hpD, add_assoc] using hm)).mp
              decide
            simpa [strictBase, strictCap, hpD] using hx
          rw [Nat.even_iff] at hm ⊢
          simp [strictBase, strictCap, hpi] at hm ⊢
          exact hm

#print axioms strict_event_even

end

end RailBridge.Subdivision
