import ChainParity

/-!
# Switches of perfect matchings

A switch reconnects two matching edges. One of the two reconnections preserves
fiber connectivity. An external matching also loses an invariant coloring.
-/

namespace FundamentalMatch

open Finset

variable {W F : Type} [Fintype W] [DecidableEq W]

/-- A coloring is constant on each edge of a map. -/
def Invariant (M : W → W) (b : W → Bool) : Prop :=
  ∀ p, b (M p) = b p

/-- A coloring is constant on each fiber. -/
def FiberConstant (pi : W → F) (b : W → Bool) : Prop :=
  ∀ p q, pi p = pi q → b p = b q

/-- A coloring is constant. -/
def GloballyConstant (b : W → Bool) : Prop :=
  ∀ p q, b p = b q

/-- A map preserves each fiber. -/
def Internal (pi : W → F) (M : W → W) : Prop :=
  ∀ p, pi (M p) = pi p

/-- A perfect matching is a fixed-point-free involution. -/
def IsMatching (M : W → W) : Prop :=
  Function.Involutive M ∧ ∀ p, M p ≠ p

/-- Two matchings connect each fiber if their common invariant colorings are fiber-constant. -/
def FiberConnected (pi : W → F) (M H : W → W) : Prop :=
  ∀ b, Invariant M b → Invariant H b → FiberConstant pi b

/-- Conjugation by a transposition reconnects two matching edges. -/
def switch (M : W → W) (u v p : W) : W :=
  Equiv.swap u v (M (Equiv.swap u v p))

omit [Fintype W] in
theorem switch_matching (hM : IsMatching M) (u v : W) :
    IsMatching (switch M u v) := by
  constructor
  · intro p
    simp only [switch]
    rw [Equiv.swap_apply_self, hM.1]
    exact Equiv.swap_apply_self u v p
  · intro p hp
    have h := congrArg (Equiv.swap u v) hp
    simp only [switch, Equiv.swap_apply_self] at h
    exact hM.2 (Equiv.swap u v p) h

omit [Fintype W] in
theorem switch_internal {pi : W → F} (hM : Internal pi M) {u v : W}
    (huv : pi u = pi v) : Internal pi (switch M u v) := by
  intro p
  have hs (q : W) : pi (Equiv.swap u v q) = pi q := by
    by_cases hqu : q = u
    · subst q
      simp [huv]
    by_cases hqv : q = v
    · subst q
      simp [huv]
    simp [Equiv.swap_apply_of_ne_of_ne hqu hqv]
  simp only [switch]
  rw [hs, hM, hs]

omit [Fintype W] in
private theorem switch_eq_of_fresh {M : W → W} {u v p : W}
    (hpu : p ≠ u) (hpv : p ≠ v) (hMpu : M p ≠ u) (hMpv : M p ≠ v) :
    switch M u v p = M p := by
  simp [switch, Equiv.swap_apply_of_ne_of_ne hpu hpv,
    Equiv.swap_apply_of_ne_of_ne hMpu hMpv]

omit [Fintype W] in
private theorem switch_values (hM : IsMatching M) {u v : W}
    (huv : u ≠ v) (huMv : u ≠ M v) (hvMu : v ≠ M u) :
    switch M u v u = M v ∧ switch M u v (M v) = u ∧
      switch M u v v = M u ∧ switch M u v (M u) = v := by
  have hMuMv : M u ≠ M v := hM.1.injective.ne huv
  constructor
  · rw [switch, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne huMv.symm (hM.2 v)
  constructor
  · rw [switch, Equiv.swap_apply_of_ne_of_ne huMv.symm (hM.2 v), hM.1 v,
      Equiv.swap_apply_right]
  constructor
  · rw [switch, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (hM.2 u) hvMu.symm
  · rw [switch, Equiv.swap_apply_of_ne_of_ne (hM.2 u) hvMu.symm, hM.1 u,
      Equiv.swap_apply_left]

omit [Fintype W] in
private theorem original_invariant_of_partner_eq (hM : IsMatching M) {u v : W}
    (huv : u ≠ v) (huMv : u ≠ M v) (hvMu : v ≠ M u)
    {c : W → Bool} (hc : Invariant (switch M u v) c)
    (heq : c (M u) = c u) : Invariant M c := by
  have hs := switch_values hM huv huMv hvMu
  have hMv : c (M v) = c u := by rw [← hc u, hs.1]
  have hMu : c (M u) = c v := by rw [← hc v, hs.2.2.1]
  have hv : c (M v) = c v := hMv.trans (heq.symm.trans hMu)
  intro p
  by_cases hpu : p = u
  · simpa [hpu] using heq
  by_cases hpMu : p = M u
  · subst p
    simpa [hM.1 u] using heq.symm
  by_cases hpv : p = v
  · simpa [hpv] using hv
  by_cases hpMv : p = M v
  · subst p
    simpa [hM.1 v] using hv.symm
  have hMpu : M p ≠ u := fun h ↦ hpMu (hM.1.injective (h.trans (hM.1 u).symm))
  have hMpv : M p ≠ v := fun h ↦ hpMv (hM.1.injective (h.trans (hM.1 v).symm))
  rw [← switch_eq_of_fresh hpu hpv hMpu hMpv, hc]

omit [Fintype W] in
private theorem xor_switches (hM : IsMatching M) {u v : W}
    (huv : u ≠ v) (huMv : u ≠ M v) (hvMu : v ≠ M u)
    {a b : W → Bool} (ha : Invariant (switch M u v) a)
    (hb : Invariant (switch M u (M v)) b)
    (ha_ne : a (M u) ≠ a u) (hb_ne : b (M u) ≠ b u) :
    Invariant M (fun p ↦ xor (a p) (b p)) ∧
      xor (a u) (b u) ≠ xor (a v) (b v) := by
  have hMuMv : M u ≠ M v := hM.1.injective.ne huv
  have hsA := switch_values hM huv huMv hvMu
  have hsB := switch_values hM huMv (by simpa [hM.1 v] using huv) hMuMv.symm
  have ha1 := ha u
  have ha2 := ha v
  have hb1 := hb u
  have hb2 := hb (M v)
  rw [hsA.1] at ha1
  rw [hsA.2.2.1] at ha2
  rw [hsB.1] at hb1
  rw [hM.1 v] at hb1
  rw [hsB.2.2.1] at hb2
  have hpoint (p : W) : xor (a (M p)) (b (M p)) = xor (a p) (b p) := by
    by_cases hpu : p = u
    · subst p
      cases hau : a u <;> cases hbu : b u <;> simp_all
    by_cases hpMu : p = M u
    · subst p
      cases hau : a u <;> cases hbu : b u <;> simp_all [hM.1 u]
    by_cases hpv : p = v
    · subst p
      cases hau : a u <;> cases hbu : b u <;> simp_all
    by_cases hpMv : p = M v
    · subst p
      cases hau : a u <;> cases hbu : b u <;> simp_all [hM.1 v]
    have hMpu : M p ≠ u := fun h ↦ hpMu (hM.1.injective (h.trans (hM.1 u).symm))
    have hMpv : M p ≠ v := fun h ↦ hpMv (hM.1.injective (h.trans (hM.1 v).symm))
    have hMpMu : M p ≠ M u := hM.1.injective.ne hpu
    have hMpMv : M p ≠ M v := hM.1.injective.ne hpv
    have ha_p := ha p
    have hb_p := hb p
    rw [switch_eq_of_fresh hpu hpv hMpu hMpv] at ha_p
    rw [switch_eq_of_fresh hpu hpMv hMpu hMpMv] at hb_p
    rw [ha_p, hb_p]
  refine ⟨hpoint, ?_⟩
  cases hau : a u <;> cases hbu : b u <;> simp_all

private theorem switch_external_monotone (hM : IsMatching M) (hL : IsMatching L)
    {u v : W} (huv : u ≠ v) (huMv : u ≠ M v) (hvMu : v ≠ M u)
    {b c : W → Bool} (hbM : Invariant M b) (hbL : Invariant L b)
    (hbuv : b u ≠ b v) (hcN : Invariant (switch M u v) c)
    (hcL : Invariant L c) : Invariant M c := by
  by_contra hcM
  have hc_ne : c (M u) ≠ c u := fun h ↦ hcM
    (original_invariant_of_partner_eq hM huv huMv hvMu hcN h)
  let d : W → Bool := fun p ↦ decide (b p = b u) && c p
  have hdL : Invariant L d := by
    intro p
    simp only [d]
    rw [hbL p, hcL p]
  have hMuMv : M u ≠ M v := hM.1.injective.ne huv
  have hs := switch_values hM huv huMv hvMu
  have hc1 := hcN u
  have hc2 := hcN v
  rw [hs.1] at hc1
  rw [hs.2.2.1] at hc2
  have hbMu := hbM u
  have hbMv := hbM v
  have hset : univ.filter (fun p ↦ d p ≠ d (M p)) = {u, M u} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    by_cases hpu : p = u
    · subst p
      cases hbu : b u <;> cases hcu : c u <;> simp_all [d]
    by_cases hpMu : p = M u
    · subst p
      cases hbu : b u <;> cases hcu : c u <;> simp_all [d, hM.1 u]
    by_cases hpv : p = v
    · subst p
      cases hbu : b u <;> cases hbv : b v <;> simp_all [d]
    by_cases hpMv : p = M v
    · subst p
      cases hbu : b u <;> cases hbv : b v <;> simp_all [d, hM.1 v]
    have hMpu : M p ≠ u := fun h ↦ hpMu (hM.1.injective (h.trans (hM.1 u).symm))
    have hMpv : M p ≠ v := fun h ↦ hpMv (hM.1.injective (h.trans (hM.1 v).symm))
    have hpN := hcN p
    rw [switch_eq_of_fresh hpu hpv hMpu hMpv] at hpN
    simp [d, hbM p, hpN, hpu, hpMu]
  have hLset : univ.filter (fun p ↦ d p ≠ d (L p)) = ∅ := by
    ext p
    simp [hdL p]
  have hmod := TerminalChains.card_mismatch_add_mod_four hM.1 hL.1 d false
    (fun p hp ↦ (hM.2 p hp).elim) (fun p hp ↦ (hL.2 p hp).elim)
  rw [hset, hLset] at hmod
  have hcard : ({u, M u} : Finset W).card = 2 := by simp [Ne.symm (hM.2 u)]
  rw [hcard] at hmod
  norm_num at hmod

/-- A switch preserves fiber connectivity and removes one external invariant coloring. -/
theorem exists_improving_switch {pi : W → F} {M H L : W → W}
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hconn : FiberConnected pi M H) (b : W → Bool)
    (hbM : Invariant M b) (hbL : Invariant L b) (u : W)
    (hbu : b (H u) ≠ b u) :
    ∃ N : W → W, IsMatching N ∧ Internal pi N ∧ FiberConnected pi N H ∧
      (∀ c, Invariant N c → Invariant L c → Invariant M c) ∧
      ¬ Invariant N b := by
  let v := H u
  have huv : u ≠ v := fun h ↦ hH.2 u h.symm
  have hpiv : pi u = pi v := (hHi u).symm
  have hbuv : b u ≠ b v := hbu.symm
  have huMv : u ≠ M v := by
    intro h
    apply hbuv
    rw [← hbM v, ← h]
  have hvMu : v ≠ M u := by
    intro h
    apply hbuv
    rw [h, hbM u]
  have hMuMv : M u ≠ M v := hM.1.injective.ne huv
  let N1 := switch M u v
  let N2 := switch M u (M v)
  have hN1m : IsMatching N1 := switch_matching hM u v
  have hN2m : IsMatching N2 := switch_matching hM u (M v)
  have hN1i : Internal pi N1 := switch_internal hMi hpiv
  have hpiMv : pi u = pi (M v) := hpiv.trans (hMi v).symm
  have hN2i : Internal pi N2 := switch_internal hMi hpiMv
  have hN1L : ∀ c, Invariant N1 c → Invariant L c → Invariant M c := by
    intro c hcN hcL
    exact switch_external_monotone hM hL huv huMv hvMu hbM hbL hbuv hcN hcL
  have hbMv : b u ≠ b (M v) := fun h ↦ hbuv (h.trans (hbM v))
  have hN2L : ∀ c, Invariant N2 c → Invariant L c → Invariant M c := by
    intro c hcN hcL
    apply switch_external_monotone hM hL huMv
      (by simpa [hM.1 v] using huv) hMuMv.symm hbM hbL hbMv hcN hcL
  have hbN1 : ¬ Invariant N1 b := by
    intro hbN
    have h := hbN u
    have hs := switch_values hM huv huMv hvMu
    change b (switch M u v u) = b u at h
    rw [hs.1] at h
    exact hbuv ((hbM v).symm.trans h).symm
  have hbN2 : ¬ Invariant N2 b := by
    intro hbN
    have h := hbN u
    have hs := switch_values hM huMv (by simpa [hM.1 v] using huv) hMuMv.symm
    change b (switch M u (M v) u) = b u at h
    rw [hs.1, hM.1 v] at h
    exact hbuv h.symm
  by_cases hN1c : FiberConnected pi N1 H
  · exact ⟨N1, hN1m, hN1i, hN1c, hN1L, hbN1⟩
  · have hN2c : FiberConnected pi N2 H := by
      by_contra hbad2
      simp only [FiberConnected, FiberConstant] at hN1c hbad2
      push_neg at hN1c hbad2
      obtain ⟨a, haN, haH, p, q, hpq, ha_ne⟩ := hN1c
      obtain ⟨c, hcN, hcH, r, s, hrs, hc_ne⟩ := hbad2
      have haM : ¬ Invariant M a := by
        intro haM
        exact ha_ne (hconn a haM haH p q hpq)
      have hcM : ¬ Invariant M c := by
        intro hcM
        exact hc_ne (hconn c hcM hcH r s hrs)
      have ha_partner : a (M u) ≠ a u := fun h ↦ haM
        (original_invariant_of_partner_eq hM huv huMv hvMu haN h)
      have hc_partner : c (M u) ≠ c u := fun h ↦ hcM
        (original_invariant_of_partner_eq hM huMv
          (by simpa [hM.1 v] using huv) hMuMv.symm hcN h)
      have hxor := xor_switches hM huv huMv hvMu haN hcN ha_partner hc_partner
      have hxorH : Invariant H (fun p ↦ xor (a p) (c p)) := by
        intro z
        change xor (a (H z)) (c (H z)) = xor (a z) (c z)
        rw [haH z, hcH z]
      exact hxor.2 (hconn _ hxor.1 hxorH u v hpiv)
    exact ⟨N2, hN2m, hN2i, hN2c, hN2L, hbN2⟩

#print axioms exists_improving_switch

end FundamentalMatch
