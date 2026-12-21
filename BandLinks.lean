import PriceSplice

/-!
# Connectivity of the red band and the blue band

For each repaired color, a cut that avoids all its edges is constant on `[1, m]`.
-/

namespace RailBridge.Paired.CycleBand

/-- If `f` can change only at the first step and at the last step, and each of
these changes closes the cycle, then `f` is constant on `[1, m]`. -/
private theorem const_of_end_gaps {m : ℕ} (hm : 7 ≤ m) (f : ℕ → Bool)
    (hmid : ∀ k : ℕ, 2 ≤ k → k + 1 < m → f k = f (k + 1))
    (h1 : f 1 ≠ f 2 → f 1 = f m)
    (h2 : f (m - 1) ≠ f m → f 1 = f m)
    (h12 : f 1 ≠ f 2 → f (m - 1) ≠ f m → False) :
    ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → f i = f j := by
  -- `f` is constant on the interior interval `[2, m - 1]`.
  have hin : ∀ d : ℕ, d + 3 ≤ m → f 2 = f (d + 2) := by
    intro d
    induction d with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      exact (ih (by omega)).trans
        ((hmid (n + 2) (by omega) (by omega)).trans (congrArg f (by omega)))
  have h2m : f 2 = f (m - 1) :=
    (hin (m - 3) (by omega)).trans (congrArg f (by omega))
  -- The first step does not change `f`.
  have ha : f 1 = f 2 := by
    by_contra hne
    have hb : f (m - 1) = f m := by
      by_contra hne'
      exact h12 hne hne'
    exact hne ((h1 hne).trans (hb.symm.trans h2m.symm))
  -- The last step does not change `f`.
  have hb : f (m - 1) = f m := by
    by_contra hne
    exact hne (h2m.symm.trans (ha.symm.trans (h2 hne)))
  have hall : ∀ k : ℕ, 1 ≤ k → k ≤ m → f 2 = f k := by
    intro k hk1 hkm
    by_cases hk : k = 1
    · exact ha.symm.trans (congrArg f hk.symm)
    · by_cases hk' : k = m
      · exact (h2m.trans hb).trans (congrArg f hk'.symm)
      · exact (hin (k - 2) (by omega)).trans (congrArg f (by omega))
  intro i j hi1 him hj1 hjm
  exact (hall i hi1 him).symm.trans (hall j hj1 hjm)

theorem red_connected {m : ℕ} (hm : 7 ≤ m) (t f : ℕ → Bool)
    (hz : ∃ i, 1 ≤ i ∧ i ≤ m ∧ t i = false)
    (hs : ∀ j, 1 ≤ j → j < m → t j ≠ t (j+1) → f j = f (j+1))
    (hc : ∀ i, 2 ≤ i → i < m → t i = true → f (i-1) = f (i+1))
    (hend : t 0 = true → f 1 = f m)
    (hg : ∀ i, 2 ≤ i → i+1 < m → t i = false → t (i+1) = false → f i = f (i+1))
    (hl : t 1 = false → t 2 = false → t 0 = true)
    (hr : t (m-1) = false → t m = false → t 0 = true)
    (hp : t 1 = false → t 2 = false → t (m-1) = false → t m = false →
      f 1 = f 2 ∨ f (m-1) = f m) :
    ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → f i = f j := by
  -- A step that changes `f` has equal `t` values at its two ends.
  have hsame : ∀ a b : ℕ, b = a + 1 → 1 ≤ a → a < m → f a ≠ f b → t a = t b := by
    intro a b hb ha1 ham hne
    subst hb
    by_contra hte
    exact hne (hs a ha1 ham hte)
  -- The chord with its center at `k + 1`.
  have hch : ∀ k : ℕ, 1 ≤ k → k + 1 < m → t (k + 1) = true →
      f k = f (k + 1 + 1) := by
    intro k hk1 hkm ht
    exact Eq.trans (congrArg f (by omega)) (hc (k + 1) (by omega) hkm ht)
  -- A change of `f` between two true bits moves one step down.
  have hdown : ∀ k : ℕ, 1 ≤ k → k + 1 < m →
      (f (k + 1) ≠ f (k + 1 + 1) ∧ t (k + 1) = true ∧ t (k + 1 + 1) = true) →
      (f k ≠ f (k + 1) ∧ t k = true ∧ t (k + 1) = true) := by
    intro k hk1 hkm hq
    have hne : f k ≠ f (k + 1) := fun he =>
      hq.1 (he.symm.trans (hch k hk1 hkm hq.2.1))
    exact ⟨hne, (hsame k (k + 1) rfl hk1 (by omega) hne).trans hq.2.1, hq.2.1⟩
  -- A change of `f` between two true bits moves one step up.
  have hup : ∀ k : ℕ, 1 ≤ k → k + 1 < m →
      (f k ≠ f (k + 1) ∧ t k = true ∧ t (k + 1) = true) →
      (f (k + 1) ≠ f (k + 1 + 1) ∧ t (k + 1) = true ∧ t (k + 1 + 1) = true) := by
    intro k hk1 hkm hq
    have hne : f (k + 1) ≠ f (k + 1 + 1) := fun he =>
      hq.1 ((hch k hk1 hkm hq.2.2).trans he.symm)
    exact ⟨hne, hq.2.2,
      (hsame (k + 1) (k + 1 + 1) rfl (by omega) hkm hne).symm.trans hq.2.2⟩
  -- The change moves down to the first step.
  have hto1 : ∀ j : ℕ, 1 ≤ j → j < m →
      (f j ≠ f (j + 1) ∧ t j = true ∧ t (j + 1) = true) →
      (f 1 ≠ f (1 + 1) ∧ t 1 = true ∧ t (1 + 1) = true) := by
    intro j
    induction j with
    | zero => exact fun h => absurd h (by omega)
    | succ n ih =>
      intro _ hn hq
      by_cases h0 : n = 0
      · subst h0
        exact hq
      · exact ih (by omega) (by omega) (hdown n (by omega) hn hq)
  -- The change moves up from the first step to each step.
  have hfrom1 : (f 1 ≠ f (1 + 1) ∧ t 1 = true ∧ t (1 + 1) = true) →
      ∀ k : ℕ, 1 ≤ k → k < m →
        f k ≠ f (k + 1) ∧ t k = true ∧ t (k + 1) = true := by
    intro h1 k
    induction k with
    | zero => exact fun h => absurd h (by omega)
    | succ n ih =>
      intro _ hn
      by_cases h0 : n = 0
      · subst h0
        exact h1
      · exact hup n (by omega) hn (ih (by omega) (by omega))
  -- A step between two true bits does not change `f`.
  -- If it did, all bits on `[1, m]` would be true.
  have hnogap : ∀ a b : ℕ, b = a + 1 → 1 ≤ a → a < m →
      t a = true → t b = true → f a = f b := by
    intro a b hb ha1 ham hta htb
    subst hb
    by_contra hne
    have hq := hfrom1 (hto1 a ha1 ham ⟨hne, hta, htb⟩)
    obtain ⟨i, hi1, him, hti⟩ := hz
    have hti' : t i = true := by
      by_cases hi : i = m
      · exact Eq.trans (congrArg t (by omega)) (hq (m - 1) (by omega) (by omega)).2.2
      · exact (hq i hi1 (by omega)).2.1
    exact absurd (hti.symm.trans hti') (by decide)
  -- An interior step does not change `f`.
  have hmid : ∀ k : ℕ, 2 ≤ k → k + 1 < m → f k = f (k + 1) := by
    intro k hk2 hkm
    by_contra hne
    have hte : t k = t (k + 1) := hsame k (k + 1) rfl (by omega) (by omega) hne
    by_cases htk : t k = true
    · exact hne (hnogap k (k + 1) rfl (by omega) (by omega) htk (hte.symm.trans htk))
    · have htk' : t k = false := eq_false_of_ne_true htk
      exact hne (hg k hk2 hkm htk' (hte.symm.trans htk'))
  -- A change at the first step makes the first two bits false.
  have hL : f 1 ≠ f 2 → t 1 = false ∧ t 2 = false := by
    intro hne
    have hte : t 1 = t 2 := hsame 1 2 rfl (by omega) (by omega) hne
    have ht1 : t 1 = false := eq_false_of_ne_true fun ht =>
      hne (hnogap 1 2 rfl (by omega) (by omega) ht (hte.symm.trans ht))
    exact ⟨ht1, hte.symm.trans ht1⟩
  -- A change at the last step makes the last two bits false.
  have hR : f (m - 1) ≠ f m → t (m - 1) = false ∧ t m = false := by
    intro hne
    have hte : t (m - 1) = t m :=
      hsame (m - 1) m (by omega) (by omega) (by omega) hne
    have ht1 : t (m - 1) = false := eq_false_of_ne_true fun ht =>
      hne (hnogap (m - 1) m (by omega) (by omega) (by omega) ht (hte.symm.trans ht))
    exact ⟨ht1, hte.symm.trans ht1⟩
  exact const_of_end_gaps hm f hmid
    (fun hne => hend (hl (hL hne).1 (hL hne).2))
    (fun hne => hend (hr (hR hne).1 (hR hne).2))
    (fun h1 h2 => (hp (hL h1).1 (hL h1).2 (hR h2).1 (hR h2).2).elim h1 h2)

theorem blue_connected {m : ℕ} (hm : 7 ≤ m) (t f : ℕ → Bool)
    (hs : ∀ j, 1 ≤ j → j < m → t j = t (j+1) → f j = f (j+1))
    (hc : ∀ i, 2 ≤ i → i < m → t i = false → f (i-1) = f (i+1))
    (hend : t 0 = false → f 1 = f m)
    (hz : ∀ i, 2 ≤ i → i < m → t i = false → t (i-1) ≠ t (i+1))
    (hl : t 1 = false → t 2 = true → t 0 = false)
    (hr : t (m-1) = true → t m = false → t 0 = false)
    (hp : t 1 = false → t 2 = true → t (m-1) = true → t m = false →
      f 1 = f 2 ∨ f (m-1) = f m) :
    ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → f i = f j := by
  -- The short rule with two index names.
  have hstep : ∀ a b : ℕ, b = a + 1 → 1 ≤ a → a < m → t a = t b → f a = f b := by
    intro a b hb ha1 ham hte
    subst hb
    exact hs a ha1 ham hte
  -- A false bit at an interior center `c` makes `f` equal on the two steps at `c`.
  have hflat : ∀ a c b : ℕ, c = a + 1 → b = c + 1 → 1 ≤ a → c < m →
      t c = false → f a = f c ∧ f c = f b := by
    intro a c b hca hbc ha1 hcm htc
    subst hbc
    subst hca
    have hch : f a = f (a + 1 + 1) :=
      Eq.trans (congrArg f (by omega)) (hc (a + 1) (by omega) hcm htc)
    have hzz : t a ≠ t (a + 1 + 1) := fun h =>
      hz (a + 1) (by omega) hcm htc (Eq.trans (congrArg t (by omega)) h)
    by_cases h1 : t a = t (a + 1)
    · have e : f a = f (a + 1) := hs a ha1 (by omega) h1
      exact ⟨e, e.symm.trans hch⟩
    · have hta : t a = true := eq_true_of_ne_false fun h => h1 (h.trans htc.symm)
      have htb : t (a + 1 + 1) = false := eq_false_of_ne_true fun h =>
        hzz (hta.trans h.symm)
      have e : f (a + 1) = f (a + 1 + 1) :=
        hs (a + 1) (by omega) hcm (htc.trans htb.symm)
      exact ⟨hch.trans e.symm, e⟩
  -- An interior step does not change `f`.
  have hmid : ∀ k : ℕ, 2 ≤ k → k + 1 < m → f k = f (k + 1) := by
    intro k hk2 hkm
    by_cases htk : t k = false
    · exact (hflat (k - 1) k (k + 1) (by omega) rfl (by omega) (by omega) htk).2
    · by_cases htk1 : t (k + 1) = false
      · exact (hflat k (k + 1) (k + 1 + 1) rfl rfl (by omega) hkm htk1).1
      · exact hs k (by omega) (by omega)
          ((eq_true_of_ne_false htk).trans (eq_true_of_ne_false htk1).symm)
  -- A change at the first step makes bit 1 false and bit 2 true.
  have hL : f 1 ≠ f 2 → t 1 = false ∧ t 2 = true := by
    intro hne
    have ht2 : t 2 = true := eq_true_of_ne_false fun h =>
      hne (hflat 1 2 3 rfl rfl (by omega) (by omega) h).1
    have ht1 : t 1 = false := eq_false_of_ne_true fun h =>
      hne (hstep 1 2 rfl (by omega) (by omega) (h.trans ht2.symm))
    exact ⟨ht1, ht2⟩
  -- A change at the last step makes bit `m - 1` true and bit `m` false.
  have hR : f (m - 1) ≠ f m → t (m - 1) = true ∧ t m = false := by
    intro hne
    have ht1 : t (m - 1) = true := eq_true_of_ne_false fun h =>
      hne (hflat (m - 2) (m - 1) m (by omega) (by omega) (by omega) (by omega) h).2
    have ht2 : t m = false := eq_false_of_ne_true fun h =>
      hne (hstep (m - 1) m (by omega) (by omega) (by omega) (ht1.trans h.symm))
    exact ⟨ht1, ht2⟩
  exact const_of_end_gaps hm f hmid
    (fun hne => hend (hl (hL hne).1 (hL hne).2))
    (fun hne => hend (hr (hR hne).1 (hR hne).2))
    (fun h1 h2 => (hp (hL h1).1 (hL h1).2 (hR h2).1 (hR h2).2).elim h1 h2)

#print axioms red_connected
#print axioms blue_connected

end RailBridge.Paired.CycleBand
