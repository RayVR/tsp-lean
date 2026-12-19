import StrictEventProperties

/-!
# Independent local events

Each matched rail can select one local event. Cap counts use the event at the
matched rail of their triangle.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)} {L : I → ℕ}

/-- The base rail count selected at one label. -/
def multiBase (D : Finset I) (σ : I → Option (StrictEvent L)) (i : I) : ℕ :=
  strictBase D (σ i) i

/-- The cap count selected by the matched label of its triangle. -/
def multiCap (R : Equiv.Perm (I × Bool)) (D : Finset I)
    (σ : I → Option (StrictEvent L)) (p : I × Bool) : ℕ :=
  strictCap R D (σ (matchedPort R D p).1) p

omit [Fintype I] in
private theorem strictBase_even_of_mem (D : Finset I)
    (σ : I → Option (StrictEvent L)) {i : I} (hi : i ∈ D) :
    Even (multiBase D σ i) := by
  unfold multiBase
  cases h : σ i with
  | none => simp [strictBase, h, hi]
  | some e =>
      cases e with
      | detach p => simp [strictBase, h, hi]
      | split u s =>
          by_cases hiu : i = u <;> simp [strictBase, h, hi, hiu]

omit [Fintype I] in
private theorem strictBase_eq_one_of_not_mem (D : Finset I)
    (σ : I → Option (StrictEvent L))
    (hv : ∀ i z, σ i = some z → z.edge ∈ D)
    {i : I} (hi : i ∉ D) : multiBase D σ i = 1 := by
  unfold multiBase
  cases h : σ i with
  | none => simp [strictBase, h, hi]
  | some e =>
      have he := hv i e h
      cases e with
      | detach p => simp [strictBase, h, hi]
      | split u s =>
          have hui : i ≠ u := by
            intro hiu
            subst u
            exact hi he
          simp [strictBase, h, hi, hui]

omit [Fintype I] in
private theorem matchedPort_symm (htri : ∀ p, R (R (R p)) = p)
    (D : Finset I) (hD : Matching R D) (p : I × Bool) :
    matchedPort R D (R.symm p) = matchedPort R D p := by
  apply (matchedPort_unique htri hD (matchedPort_mem hD p) ?_).symm
  apply same_trans htri (matchedPort_same (D := D) htri p)
  apply same_symm htri
  exact Or.inr (Or.inl (R.apply_symm_apply p))

omit [Fintype I] in
/-- Independent valid events preserve even degree at each port. -/
theorem multi_event_even
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (D : Finset I) (hD : Matching R D)
    (σ : I → Option (StrictEvent L))
    (hv : ∀ i z, σ i = some z → z.edge ∈ D) (p : I × Bool) :
    Even (multiBase D σ p.1 + multiCap R D σ p +
      multiCap R D σ (R.symm p)) := by
  let q := matchedPort R D p
  have hq : matchedPort R D (R.symm p) = q := matchedPort_symm htri D hD p
  have he : ∀ z, σ q.1 = some z → z.edge ∈ D := fun z hz => hv q.1 z hz
  have hold := strict_event_even hR htri D hD (σ q.1) he p
  dsimp only [multiCap]
  rw [hq]
  change Even (multiBase D σ p.1 +
    strictCap R D (σ q.1) p + strictCap R D (σ q.1) (R.symm p))
  by_cases hp : p.1 ∈ D
  · have ha := strictBase_even_of_mem (L := L) D σ hp
    have ho : Even (strictBase D (σ q.1) p.1) := by
      cases h : σ q.1 with
      | none => simp [strictBase, h, hp]
      | some e =>
          cases e with
          | detach u => simp [strictBase, h, hp]
          | split u s =>
              by_cases hpu : p.1 = u <;> simp [strictBase, h, hp, hpu]
    have hc : Even (strictCap R D (σ q.1) p +
        strictCap R D (σ q.1) (R.symm p)) :=
      (Nat.even_add.mp (by simpa [add_assoc] using hold)).mp ho
    simpa [add_assoc] using ha.add hc
  · have ha := strictBase_eq_one_of_not_mem (L := L) D σ hv hp
    have ho : strictBase D (σ q.1) p.1 = 1 := by
      cases h : σ q.1 with
      | none => simp [strictBase, h, hp]
      | some e =>
          have hev := he e h
          cases e with
          | detach u => simp [strictBase, h, hp]
          | split u s =>
              have hpu : p.1 ≠ u := by
                intro hpu
                subst u
                exact hp hev
              simp [strictBase, h, hp, hpu]
    simpa [ha, ho, hq, q, multiCap] using hold

omit [Fintype I] in
private theorem matchedPort_eq_of_same
    (htri : ∀ p, R (R (R p)) = p) (D : Finset I) (hD : Matching R D)
    {p u : I × Bool} (hpu : Same R p u) :
    matchedPort R D p = matchedPort R D u := by
  let q := matchedPort R D p
  apply matchedPort_unique htri hD (matchedPort_mem hD p)
  exact same_trans htri (matchedPort_same (D := D) htri p) hpu

omit [Fintype I] in
private theorem strictCap_eq_matching_of_ne
    (htri : ∀ p, R (R (R p)) = p) (D : Finset I) (hD : Matching R D)
    (e : Option (StrictEvent L))
    (he : ∀ z, e = some z → z.edge ∈ D) (p : I × Bool)
    (hne : e ≠ some (.detach (matchedPort R D p))) :
    strictCap R D e p = matchingCap R D p := by
  cases h : e with
  | none => simp [strictCap, h]
  | some z =>
      have hz := he z h
      cases z with
      | split i s => simp [strictCap, h]
      | detach q =>
          by_cases hs : Same R q p
          · have hq := matchedPort_unique htri hD hz hs
            subst q
            exact (hne h).elim
          · have hn : ¬(q = p ∨ R q = p ∨ R (R q) = p) := by
              simpa only [Same] using hs
            simp [strictCap, h, hn]

/-- A color changes only at a port detached by its own label. -/
def repairedColor (σ : I → Option (StrictEvent L))
    (g : I × Bool → Bool) (p : I × Bool) : Bool :=
  if σ p.1 = some (.detach p) then g (R p) else g p

omit [Fintype I] in
private theorem repairedColor_cap
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (D : Finset I) (hD : Matching R D)
    (σ : I → Option (StrictEvent L))
    (hv : ∀ i z, σ i = some z → z.edge ∈ D)
    (g : I × Bool → Bool)
    (hc : ∀ p, 0 < multiCap R D σ p → g p = g (R p)) (p : I × Bool) :
    repairedColor (R := R) σ g p = repairedColor (R := R) σ g (R p) := by
  let q := matchedPort R D p
  have hqD : q.1 ∈ D := matchedPort_mem hD p
  have hq1 : (R q).1 ∉ D := by
    intro h
    have hm := hD q
    simp only [Hits, hqD, h, if_pos] at hm
    omega
  have hq2 : (R (R q)).1 ∉ D := by
    intro h
    have hm := hD q
    simp only [Hits, hqD, h, if_pos] at hm
    omega
  have hn1 : σ (R q).1 ≠ some (.detach (R q)) := by
    intro h
    exact hq1 (hv (R q).1 (.detach (R q)) h)
  have hn2 : σ (R (R q)).1 ≠ some (.detach (R (R q))) := by
    intro h
    exact hq2 (hv (R (R q)).1 (.detach (R (R q))) h)
  have hsame : Same R q p := matchedPort_same (D := D) htri p
  by_cases hdet : σ q.1 = some (.detach q)
  · have hq0 : q ≠ R q := by
      intro h
      exact hR q (congrArg Prod.fst h)
    have hq20 : R (R q) ≠ q := by
      intro h
      have hqr : q = R q := (htri q).symm.trans (congrArg R h)
      exact hq0 hqr
    have hqfix : matchedPort R D q = q :=
      (matchedPort_unique htri hD hqD (Or.inl rfl)).symm
    have hmp1 : matchedPort R D (R q) = q := by
      exact (matchedPort_eq_of_same htri D hD
        (p := q) (u := R q) (Or.inr (Or.inl rfl))).symm.trans hqfix
    have hcap : g (R q) = g (R (R q)) := by
      apply hc (R q)
      unfold multiCap
      rw [hmp1, hdet]
      simp [strictCap, htri, hq0, hq20]
    have hrepair (u : I × Bool) (hs : Same R q u) :
        repairedColor (R := R) σ g u = g (R q) := by
      rcases hs with h | h | h
      · subst u
        simp [repairedColor, hdet]
      · subst u
        simp [repairedColor, hn1]
      · subst u
        simpa [repairedColor, hn2] using hcap.symm
    rw [hrepair p hsame]
    exact (hrepair (R p)
      (same_trans htri hsame (Or.inr (Or.inl rfl)))).symm
  · have hqfix : matchedPort R D q = q :=
      (matchedPort_unique htri hD hqD (Or.inl rfl)).symm
    have hrepair (u : I × Bool) (hs : Same R q u) :
        repairedColor (R := R) σ g u = g u := by
      unfold repairedColor
      split
      next hu =>
        have huD := hv u.1 (.detach u) hu
        have huq : u = q := by
          calc
            u = matchedPort R D q := matchedPort_unique htri hD huD (same_symm htri hs)
            _ = q := hqfix
        subst u
        exact (hdet hu).elim
      next => rfl
    have hlocal : g p = g (R p) := by
      apply matchingCap_connect_at htri hD p
      intro u hu hpos
      apply hc u
      unfold multiCap
      have hqu : Same R q u := same_trans htri hsame hu
      have hmp : matchedPort R D u = q :=
        (matchedPort_eq_of_same htri D hD hqu).symm.trans hqfix
      rw [hmp]
      rw [strictCap_eq_matching_of_ne htri D hD (σ q.1)
        (fun z hz => hv q.1 z hz) u]
      · exact hpos
      · simpa [hmp] using hdet
    rw [hrepair p hsame,
      hrepair (R p) (same_trans htri hsame (Or.inr (Or.inl rfl)))]
    exact hlocal

omit [Fintype I] in
/-- The join condition keeps the port support connected after simultaneous changes. -/
theorem multi_event_connected
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (D : Finset I) (hD : Matching R D)
    (σ : I → Option (StrictEvent L))
    (hv : ∀ i z, σ i = some z → z.edge ∈ D)
    (hjoin : ∀ f : I × Bool → Bool,
      (∀ p, f p = f (R p)) →
      (∀ i, (∀ z, σ i = some z → z.edge ≠ i) →
        f (i, false) = f (i, true)) → ∀ p q, f p = f q)
    (g : I × Bool → Bool)
    (hr : ∀ i, 0 < multiBase D σ i → g (i, false) = g (i, true))
    (hc : ∀ p, 0 < multiCap R D σ p → g p = g (R p)) :
    ∀ p q, g p = g q := by
  let f : I × Bool → Bool := repairedColor (R := R) σ g
  have hfCap : ∀ p, f p = f (R p) :=
    repairedColor_cap hR htri D hD σ hv g hc
  have hfRail : ∀ i, (∀ z, σ i = some z → z.edge ≠ i) →
      f (i, false) = f (i, true) := by
    intro i hi
    have hpos : 0 < multiBase D σ i := by
      unfold multiBase
      cases h : σ i with
      | none => by_cases hD : i ∈ D <;> simp [strictBase, h, hD]
      | some z =>
          cases z with
          | detach p => by_cases hD : i ∈ D <;> simp [strictBase, h, hD]
          | split u s =>
              have hiu : i ≠ u := by
                intro hiu
                subst u
                exact hi (.split i s) h rfl
              by_cases hD : i ∈ D <;> simp [strictBase, h, hD, hiu]
    have hg := hr i hpos
    have hfalse : f (i, false) = g (i, false) := by
      unfold f repairedColor
      split
      next h => exact (hi (.detach (i, false)) h rfl).elim
      next => rfl
    have htrue : f (i, true) = g (i, true) := by
      unfold f repairedColor
      split
      next h => exact (hi (.detach (i, true)) h rfl).elim
      next => rfl
    rw [hfalse, htrue]
    exact hg
  have hf : ∀ p q, f p = f q := hjoin f hfCap hfRail
  have hto (p : I × Bool) : g p = f (twin p) := by
    by_cases hp : σ p.1 = some (.detach p)
    · have hpD := hv p.1 (.detach p) hp
      have hiD : p.1 ∈ D := by simpa [StrictEvent.edge] using hpD
      have hrail := hr p.1 (by
        unfold multiBase
        simp [strictBase, hp, hiD])
      rcases p with ⟨i, b⟩
      cases b
      · simpa [f, repairedColor, twin, hp] using hrail
      · simpa [f, repairedColor, twin, hp] using hrail.symm
    · calc
        g p = f p := by simp [f, repairedColor, hp]
        _ = f (twin p) := hf p (twin p)
  intro p q
  exact (hto p).trans ((hf (twin p) (twin q)).trans (hto q).symm)

#print axioms multi_event_even
#print axioms multi_event_connected

end

end RailBridge.Subdivision
