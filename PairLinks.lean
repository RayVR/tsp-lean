import SquareWalk

/-!
# Connectivity from paired row links

Selected row edges and paired cross edges connect all squares.
-/

namespace RailBridge

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Row links and paired cross edges connect the complete square network. -/
theorem pair_links (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)
    (M : V → Bool) (q y : V × Bool → Bool) (h : V × Bool → Bool)
    (hroot : ∃ p, a (a p) ≠ p ∨ y p = true ∨ h p = true)
    (hall : Connected
      (fun j : (V × Bool) × Bool => (j.1, (squareCaps a t j).1)) univ)
    (hq : ∀ p : V × Bool,
      if M p.1 then q p = true else q p ≠ q (twin p))
    (hrow : ∀ f : V × Bool → Bool,
      (∀ p, y p = true ∨ h p = true → f (a p) = f (a (a p))) →
      (∀ p, M p.1 = true →
        (f (a p) = f (a (a p)) ↔
          f (a (twin p)) = f (a (a (twin p))))) →
      ∀ p, (a (a p) ≠ p ∨ M p.1 = false) → f p = f (a p)) :
    Connected
      (fun j : (V × Bool) × Bool => (j.1, (squareCaps a t j).1))
      (squareEdges a t y q ∪ squareEdges a t h (fun _ => false)) := by
  intro g hg
  have hy (p : V × Bool) (hp : y p = true ∨ h p = true) :
      g (a p) = g (a (a p)) := by
    apply (sidePort_edge a t g p).mp
    have he := hg (sidePort a t p false) (by
      rcases hp with hp | hp
      · exact mem_union_left _ (by simpa using hp)
      · exact mem_union_right _ (by simpa using hp))
    simpa [squareCaps_left] using he
  have hcross (p : V × Bool) (hp : q p = true) :
      g (sidePort a t p true).1 = g (sidePort a t (twin p) false).1 := by
    simpa using hg (sidePort a t p true)
      (mem_union_left _ (by simpa using hp))
  have htransfer (p : V × Bool) (hp : M p.1 = true) :
      g (a p) = g (a (a p)) ↔
        g (a (twin p)) = g (a (a (twin p))) := by
    have hqp : q p = true := by simpa [hp] using hq p
    have hqt : q (twin p) = true := by simpa [hp] using hq (twin p)
    have ha := hcross p hqp
    have hb := hcross (twin p) hqt
    rw [twin_twin] at hb
    rw [← sidePort_edge a t g p,
      ← sidePort_edge a t g (twin p), ha, hb, eq_comm]
  have hfix (p : V × Bool) (hp : a (a p) ≠ p ∨ M p.1 = false) :
      g p = g (a p) := hrow g hy htransfer p hp
  let z : V × Bool → Bool := fun p => decide (g p = g (a p))
  have za (p : V × Bool) : z p = z (a p) := by
    by_cases hp : a (a p) = p
    · simp only [z, decide_eq_decide]
      rw [hp]
      exact eq_comm
    · have hp' : a (a (a p)) ≠ a p := by
        intro h
        exact hp (a.injective h)
      have h₁ := hfix p (Or.inl hp)
      have h₂ := hfix (a p) (Or.inl hp')
      simp [z, h₁, h₂]
  have ztwin (p : V × Bool) : z p = z (twin p) := by
    by_cases hp : M p.1 = true
    · have he := htransfer p hp
      calc
        z p = z (a p) := za p
        _ = z (a (twin p)) := decide_eq_decide.mpr he
        _ = z (twin p) := (za (twin p)).symm
    · have hpfalse : M p.1 = false := by simpa using hp
      have h₁ := hfix p (Or.inr hpfalse)
      have h₂ := hfix (twin p) (Or.inr (by simpa using hpfalse))
      simp [z, h₁, h₂]
  have zside (p : V × Bool) (b : Bool) :
      z (sidePort a t p b).1 = z p := by
    have h₁ := (za p).symm
    have h₂ := ((za p).trans (za (a p))).symm
    cases b <;> cases ht : t p <;> simp [sidePort, ht] <;> assumption
  have zleft (p : V × Bool) :
      z (sidePort a t p false).1 = z (sidePort a t p true).1 :=
    (zside p false).trans (zside p true).symm
  have zright (p : V × Bool) :
      z (sidePort a t p true).1 = z (sidePort a t (twin p) false).1 :=
    (zside p true).trans ((ztwin p).trans (zside (twin p) false).symm)
  have zedge : ∀ j : (V × Bool) × Bool,
      z j.1 = z (squareCaps a t j).1 := by
    intro j
    obtain ⟨p, b, rfl⟩ := sidePort_cases a t j
    cases b
    · rw [squareCaps_left]
      exact zleft p
    · rw [squareCaps_right]
      exact zright p
  have zconst : ∀ p r, z p = z r := hall z (fun j _ => zedge j)
  obtain ⟨r, hr⟩ := hroot
  have hzr : z r = true := by
    rcases hr with hr | hr
    · simp [z, hfix r (Or.inl hr)]
    · rw [za]
      simp [z, hy r hr]
  have hrows (p : V × Bool) : g p = g (a p) := by
    have hp := zconst p r
    rw [hzr] at hp
    simpa [z] using hp
  have hsides (p : V × Bool) :
      g (sidePort a t p false).1 = g (sidePort a t p true).1 :=
    (sidePort_edge a t g p).mpr (hrows (a p))
  apply hall g
  intro j _
  change g j.1 = g (squareCaps a t j).1
  obtain ⟨p, b, rfl⟩ := sidePort_cases a t j
  cases b
  · rw [squareCaps_left]
    exact hsides p
  · rw [squareCaps_right]
    by_cases hp : q p = true
    · exact hcross p hp
    have hqt : q (twin p) = true := by
      have hs := hq p
      split at hs
      · exact (hp hs).elim
      · simpa [show q p = false by simpa using hp] using hs
    have ht := hcross (twin p) hqt
    rw [twin_twin] at ht
    exact (hsides p).symm.trans (ht.symm.trans (hsides (twin p)).symm)

#print axioms pair_links

end RailBridge
