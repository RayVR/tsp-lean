import SquareChain
import RailQuotient
import SquareWalk

/-!
# Cycle cuts on square chains

Contract all internal digons of each chain to one vertex.
For terminal orbits of length three or more, the quotient is simple and 4-regular.
This excludes the cycle-cut class.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture CutObjectives

noncomputable section

variable {B V : Type} [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype V] [DecidableEq V] {n : ℕ}

abbrev ChainNode (B : Type) := B ⊕ (B × Bool)

def chainNode (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (p : (B × Fin n) × Bool) : ChainNode B :=
  if chainPerm hn R (chainPerm hn R p) = p then Sum.inl p.1.1
  else Sum.inr (chainLabel p)

def chainEdge (R : Equiv.Perm (B × Bool))
    (e : (B × Bool) × Fin 3) : ChainNode B × ChainNode B :=
  match e.2.val with
  | 0 => (Sum.inr (R e.1), Sum.inr (R (R e.1)))
  | 1 => (Sum.inl e.1.1, Sum.inr (R e.1))
  | _ => (Sum.inl e.1.1, Sum.inr (R (R e.1)))

def chainTripleCost (R : Equiv.Perm (B × Bool))
    (c : ChainNode B → ChainNode B → ℝ) (p : B × Bool) : ℝ :=
  c (Sum.inr (R p)) (Sum.inr (R (R p))) +
    c (Sum.inl p.1) (Sum.inr (R p)) +
    c (Sum.inl p.1) (Sum.inr (R (R p)))

def chainCapTerm (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (t : (B × Fin n) × Bool → Bool) (c : ChainNode B → ChainNode B → ℝ)
    (p : (B × Fin n) × Bool) : ℝ :=
  let a := chainPerm hn R
  c (chainNode hn R (sidePort a t p false).1)
      (chainNode hn R (sidePort a t p true).1) +
    c (chainNode hn R (sidePort a t p true).1)
      (chainNode hn R (sidePort a t (twin p) false).1)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem chainPerm_step_or_end (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (p : (B × Fin n) × Bool) :
    (∃ z, p = chainEnd hn z) ∨
      ∃ (b : B) (s : ℕ) (hs : s + 1 < n),
        (p = ((b, ⟨s, by omega⟩), true) ∧
            chainPerm hn R p = ((b, ⟨s + 1, hs⟩), false)) ∨
          (p = ((b, ⟨s + 1, hs⟩), false) ∧
            chainPerm hn R p = ((b, ⟨s, by omega⟩), true)) := by
  rcases p with ⟨⟨b, s⟩, bit⟩
  cases bit
  · by_cases hs : s.val = 0
    · left
      refine ⟨(b, false), ?_⟩
      simp [chainEnd]
      exact Fin.ext hs
    · right
      let q := s.val - 1
      have hq : q + 1 < n := by
        dsimp [q]
        have := s.isLt
        omega
      refine ⟨b, q, hq, Or.inr ⟨?_, ?_⟩⟩
      · congr 3
        apply Fin.ext
        dsimp [q]
        omega
      · rw [show ((b, s), false) = ((b, ⟨q + 1, hq⟩), false) by
          congr 3
          apply Fin.ext
          dsimp [q]
          omega]
        exact (chainPerm_step hn R b q hq).2
  · by_cases hs : s.val + 1 = n
    · left
      refine ⟨(b, true), ?_⟩
      have hsfin : s = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        change s.val = n - 1
        omega
      simp [chainEnd, hsfin]
    · right
      have hq : s.val + 1 < n := by omega
      refine ⟨b, s.val, hq, Or.inl ⟨?_, ?_⟩⟩
      · rfl
      · rw [show ((b, s), true) = ((b, ⟨s.val, by omega⟩), true) by
          rfl]
        exact (chainPerm_step hn R b s.val hq).1

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem chainPerm_end_ne (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p) (p : B × Bool) :
    chainPerm hn R (chainPerm hn R (chainEnd hn p)) ≠ chainEnd hn p := by
  simp only [chainPerm_end]
  intro h
  exact h2 p (by simpa using congrArg chainLabel h)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem chainPerm_terminal_eq (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    {p : (B × Fin n) × Bool} (hp : chainPerm hn R (chainPerm hn R p) ≠ p) :
    chainEnd hn (chainLabel p) = p := by
  rcases chainPerm_step_or_end hn R p with ⟨z, rfl⟩ | ⟨b, s, hs, h⟩
  · simp
  · rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (hp (by rw [ha, (chainPerm_step hn R b s hs).2])).elim
    · exact (hp (by rw [ha, (chainPerm_step hn R b s hs).1])).elim

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem chainPerm_internal_label (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p) {p : (B × Fin n) × Bool}
    (hp : chainPerm hn R (chainPerm hn R p) = p) :
    chainLabel (chainPerm hn R p) = twin (chainLabel p) := by
  rcases chainPerm_step_or_end hn R p with ⟨z, rfl⟩ | ⟨b, s, hs, h⟩
  · exact (chainPerm_end_ne hn R h2 z hp).elim
  · rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · rw [ha]
      rfl
    · rw [ha]
      rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem chainPerm_split (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (p : (B × Fin n) × Bool) :
    chainPerm hn R (chainPerm hn R p) = p ∨
      chainPerm hn R (chainPerm hn R (twin p)) = twin p := by
  rcases chainPerm_step_or_end hn R p with ⟨z, rfl⟩ | ⟨b, s, hs, h⟩
  · right
    rcases z with ⟨b, bit⟩
    cases bit
    · have h := chainPerm_step hn R b 0 (by omega)
      simpa [chainEnd, twin] using (congrArg (chainPerm hn R) h.1).trans h.2
    · have h := chainPerm_step hn R b (n - 2) (by omega)
      have he : twin (chainEnd hn (b, true)) =
          ((b, ⟨n - 2 + 1, by omega⟩), false) := by
        simp [chainEnd, twin]
        omega
      rw [he]
      exact (congrArg (chainPerm hn R) h.2).trans h.1
  · left
    rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · rw [ha, (chainPerm_step hn R b s hs).2]
    · rw [ha, (chainPerm_step hn R b s hs).1]

omit [Fintype B] [Nonempty B] in
theorem chainNode_internal (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    {p : (B × Fin n) × Bool} (hp : chainPerm hn R (chainPerm hn R p) = p) :
    chainNode hn R p = Sum.inl p.1.1 := by
  simp [chainNode, hp]

omit [Fintype B] [Nonempty B] in
theorem chainNode_terminal (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    {p : (B × Fin n) × Bool} (hp : chainPerm hn R (chainPerm hn R p) ≠ p) :
    chainNode hn R p = Sum.inr (chainLabel p) := by
  simp [chainNode, hp]

omit [Fintype B] [Nonempty B] in
theorem chainNode_end (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p)
    (p : B × Bool) : chainNode hn R (chainEnd hn p) = Sum.inr p := by
  have hp := chainPerm_end_ne hn R h2 p
  rw [chainNode_terminal hn R hp, chainLabel_end]

omit [Fintype B] [Nonempty B] in
theorem chainNode_step (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (b : B) (s : ℕ) (hs : s + 1 < n) :
    chainNode hn R ((b, ⟨s, by omega⟩), true) = Sum.inl b ∧
    chainNode hn R ((b, ⟨s + 1, hs⟩), false) = Sum.inl b := by
  have hstep := chainPerm_step hn R b s hs
  constructor
  · apply chainNode_internal
    rw [hstep.1, hstep.2]
  · apply chainNode_internal
    rw [hstep.2, hstep.1]

omit [Fintype B] [Nonempty B] in
theorem chainNode_surjective (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p) :
    Function.Surjective (chainNode hn R) := by
  intro z
  rcases z with b | p
  · exact ⟨((b, ⟨0, by omega⟩), true), (chainNode_step hn R b 0 (by omega)).1⟩
  · exact ⟨chainEnd hn p, chainNode_end hn R h2 p⟩

omit [Fintype B] [Nonempty B] in
theorem chainNode_internal_orbit (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p)
    {p : (B × Fin n) × Bool} (hp : chainPerm hn R (chainPerm hn R p) = p) :
    chainNode hn R p = Sum.inl p.1.1 ∧
      chainNode hn R (chainPerm hn R p) = Sum.inl p.1.1 := by
  let a := chainPerm hn R
  have hd := chainPerm_internal_label hn R h2 hp
  have hap : a (a (a p)) = a p := congrArg a hp
  have hb : (a p).1.1 = p.1.1 := by
    simpa [chainLabel, twin] using congrArg Prod.fst hd
  refine ⟨chainNode_internal hn R hp, ?_⟩
  rw [chainNode_internal hn R hap]
  exact congrArg Sum.inl hb

omit [Fintype B] [Nonempty B] in
theorem chainNode_terminal_orbit (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p)
    {p : (B × Fin n) × Bool} (hp : chainPerm hn R (chainPerm hn R p) ≠ p) :
    let z := chainLabel p
    chainNode hn R p = Sum.inr z ∧
      chainNode hn R (chainPerm hn R p) = Sum.inr (R z) ∧
      chainNode hn R (chainPerm hn R (chainPerm hn R p)) = Sum.inr (R (R z)) := by
  have hend := chainPerm_terminal_eq hn R hp
  rw [← hend]
  simp only [chainPerm_end]
  exact ⟨chainNode_end hn R h2 _, chainNode_end hn R h2 _,
    chainNode_end hn R h2 _⟩

def chainTerminalEquiv (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p) :
    (B × Bool) ≃ {p : (B × Fin n) × Bool //
      chainPerm hn R (chainPerm hn R p) ≠ p} where
  toFun p := ⟨chainEnd hn p, chainPerm_end_ne hn R h2 p⟩
  invFun p := chainLabel p.1
  left_inv := chainLabel_end hn
  right_inv p := Subtype.ext (chainPerm_terminal_eq hn R p.2)

omit [Fintype B] [Nonempty B] in
theorem chainCapTerm_pair (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p)
    (t : (B × Fin n) × Bool → Bool) (c : ChainNode B → ChainNode B → ℝ)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (p : (B × Fin n) × Bool) :
    chainCapTerm hn R t c p + chainCapTerm hn R t c (twin p) =
      if chainPerm hn R (chainPerm hn R p) ≠ p then
        chainTripleCost R c (chainLabel p)
      else if chainPerm hn R (chainPerm hn R (twin p)) ≠ twin p then
        chainTripleCost R c (chainLabel (twin p))
      else 0 := by
  let a := chainPerm hn R
  have hsep := chainPerm_split hn R p
  by_cases hp : a (a p) = p
  · have hpi := chainNode_internal_orbit hn R h2 hp
    by_cases hq : a (a (twin p)) = twin p
    · have hqi := chainNode_internal_orbit hn R h2 hq
      cases htp : t p <;> cases htq : t (twin p) <;>
        simp [chainCapTerm, a, sidePort, htp, htq, hp, hq, hpi, hqi, hz]
    · have hqt := chainNode_terminal_orbit hn R h2 hq
      cases htp : t p <;> cases htq : t (twin p) <;>
        simp [chainCapTerm, a, sidePort, htp, htq, hp, hq, hpi, hqt,
          chainTripleCost, chainLabel, hz, hs]
        <;> ring
  · have hpt := chainNode_terminal_orbit hn R h2 hp
    have hq : a (a (twin p)) = twin p := hsep.resolve_left hp
    have hqi := chainNode_internal_orbit hn R h2 hq
    cases htp : t p <;> cases htq : t (twin p) <;>
      simp [chainCapTerm, a, sidePort, htp, htq, hp, hq, hpt, hqi,
        chainTripleCost, chainLabel, hz, hs]
      <;> ring

omit [DecidableEq B] [Nonempty B] in
theorem sum_twin (f : (B × Fin n) × Bool → ℝ) :
    (∑ p, f (twin p)) = ∑ p, f p := by
  let e : Equiv.Perm ((B × Fin n) × Bool) := {
    toFun := twin
    invFun := twin
    left_inv := twin_twin
    right_inv := twin_twin
  }
  exact Equiv.sum_comp e f

omit [Nonempty B] in
theorem chainTerminal_sum (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p)
    (c : ChainNode B → ChainNode B → ℝ) :
    (∑ p : (B × Fin n) × Bool,
      if chainPerm hn R (chainPerm hn R p) ≠ p then
        chainTripleCost R c (chainLabel p) else 0) =
      ∑ z : B × Bool, chainTripleCost R c z := by
  let S := univ.filter fun p : (B × Fin n) × Bool =>
    chainPerm hn R (chainPerm hn R p) ≠ p
  calc
    _ = ∑ p ∈ S, chainTripleCost R c (chainLabel p) := by
      rw [← sum_filter]
    _ = ∑ p : {p : (B × Fin n) × Bool //
        chainPerm hn R (chainPerm hn R p) ≠ p},
        chainTripleCost R c (chainLabel p.1) :=
      Finset.sum_subtype S (by simp [S]) _
    _ = _ := by
      symm
      simpa using Equiv.sum_comp (chainTerminalEquiv hn R h2)
        (fun p => chainTripleCost R c (chainLabel p.1))

omit [Nonempty B] in
theorem chainCapTerm_sum (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p)
    (t : (B × Fin n) × Bool → Bool) (c : ChainNode B → ChainNode B → ℝ)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0) :
    (∑ p, chainCapTerm hn R t c p) = ∑ z, chainTripleCost R c z := by
  let a := chainPerm hn R
  let h (p : (B × Fin n) × Bool) :=
    if a (a p) ≠ p then chainTripleCost R c (chainLabel p) else 0
  have hp (p : (B × Fin n) × Bool) :
      chainCapTerm hn R t c p + chainCapTerm hn R t c (twin p) =
        h p + h (twin p) := by
    rw [chainCapTerm_pair hn R h2 t c hs hz p]
    have hsep := chainPerm_split hn R p
    by_cases hp : a (a p) = p <;> by_cases hq : a (a (twin p)) = twin p
    · simp [h, a, hp, hq]
    · simp [h, a, hp, hq]
    · simp [h, a, hp, hq]
    · exact (hq (hsep.resolve_left hp)).elim
  have hsum := sum_congr (s₁ := (univ : Finset ((B × Fin n) × Bool))) rfl
    (fun p _ => hp p)
  simp_rw [sum_add_distrib] at hsum
  rw [sum_twin, sum_twin] at hsum
  have ht := chainTerminal_sum hn R h2 c
  change (∑ p, h p) = _ at ht
  linarith

omit [Nonempty B] in
theorem chainCap_sum (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool))
    (h2 : ∀ p, R (R p) ≠ p)
    (t : (B × Fin n) × Bool → Bool) (c : ChainNode B → ChainNode B → ℝ)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0) :
    (∑ j, c (chainNode hn R j.1)
      (chainNode hn R (squareCaps (chainPerm hn R) t j).1)) =
      ∑ e, c (chainEdge R e).1 (chainEdge R e).2 := by
  let a := chainPerm hn R
  let w (j : ((B × Fin n) × Bool) × Bool) :=
    c (chainNode hn R j.1) (chainNode hn R (squareCaps a t j).1)
  rw [show (∑ j, c (chainNode hn R j.1)
      (chainNode hn R (squareCaps (chainPerm hn R) t j).1)) = ∑ j, w j by rfl]
  rw [sidePort_sum a t w]
  simp only [w, squareCaps_left, squareCaps_right]
  change (∑ p, chainCapTerm hn R t c p) = _
  rw [chainCapTerm_sum hn R h2 t c hs hz]
  symm
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  simp [Fin.sum_univ_three, chainTripleCost, chainEdge]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem chainEdge_ne (R : Equiv.Perm (B × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1) (e : (B × Bool) × Fin 3) :
    (chainEdge R e).1 ≠ (chainEdge R e).2 := by
  rcases e with ⟨p, k⟩
  fin_cases k
  · simp [chainEdge]
    exact fun h => hR p (congrArg Prod.fst h)
  · simp [chainEdge]
  · simp [chainEdge]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem chainEdge_injective (R : Equiv.Perm (B × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1) (h2 : ∀ p, R (R p) ≠ p) :
    Function.Injective fun e : (B × Bool) × Fin 3 =>
      s((chainEdge R e).1, (chainEdge R e).2) := by
  rintro ⟨p, k⟩ ⟨q, l⟩ he
  fin_cases k <;> fin_cases l
  all_goals simp only [chainEdge] at he
  · rcases Sym2.eq_iff.mp he with h | h
    · simp only [Sum.inr.injEq] at h
      have hpq : p = q := R.injective h.1
      subst q
      rfl
    · simp only [Sum.inr.injEq] at h
      have h₁ : p = R q := R.injective h.1
      have h₂ : R p = q := R.injective h.2
      subst p
      have hfix : R (R q) = q := h₂
      exact (h2 q hfix).elim
  · exact (by rcases Sym2.eq_iff.mp he with h | h <;> simp at h)
  · exact (by rcases Sym2.eq_iff.mp he with h | h <;> simp at h)
  · exact (by rcases Sym2.eq_iff.mp he with h | h <;> simp at h)
  · rcases Sym2.eq_iff.mp he with h | h
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h
      have hpq : p = q := R.injective h.2
      subst q
      rfl
    · simp at h

  · rcases Sym2.eq_iff.mp he with h | h
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h
      have hpRq : p = R q := R.injective h.2
      exact (hR q (h.1.symm.trans (congrArg Prod.fst hpRq))).elim
    · simp at h

  · exact (by rcases Sym2.eq_iff.mp he with h | h <;> simp at h)
  · rcases Sym2.eq_iff.mp he with h | h
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h
      have hRpq : R p = q := R.injective h.2
      exact (hR p (h.1.trans (congrArg Prod.fst hRpq.symm))).elim
    · simp at h
  · rcases Sym2.eq_iff.mp he with h | h
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h
      have hpq : p = q := R.injective (R.injective h.2)
      subst q
      rfl
    · simp at h

omit [DecidableEq B] [Nonempty B] in
theorem chainEdge_degree (R : Equiv.Perm (B × Bool)) (g : ChainNode B → ℝ) :
    (∑ e, (g (chainEdge R e).1 + g (chainEdge R e).2)) = 4 * ∑ z, g z := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_three]
  simp only [chainEdge]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h₁ := Equiv.sum_comp R (fun p : B × Bool => g (Sum.inr p))
  have h₂ := Equiv.sum_comp (R * R) (fun p : B × Bool => g (Sum.inr p))
  have hleft : (∑ p : B × Bool, g (Sum.inl p.1)) =
      2 * ∑ b : B, g (Sum.inl b) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [sum_add_distrib]
    ring
  rw [← Fintype.sum_prod_type (f := fun p : B × Bool =>
    (g (Sum.inr (R p)) + g (Sum.inr (R (R p))) +
      (g (Sum.inl p.1) + g (Sum.inr (R p))) +
      (g (Sum.inl p.1) + g (Sum.inr (R (R p))))))]
  change (∑ p : B × Bool,
    (g (Sum.inr (R p)) + g (Sum.inr (R (R p))) +
      (g (Sum.inl p.1) + g (Sum.inr (R p))) +
      (g (Sum.inl p.1) + g (Sum.inr (R (R p)))))) = _
  simp_rw [sum_add_distrib]
  rw [h₁]
  rw [show (∑ p, g (Sum.inr (R (R p)))) =
      ∑ p, g (Sum.inr p) by simpa [Equiv.Perm.mul_apply] using h₂, hleft]
  ring

theorem not_cycleCuts_square_chain (hn : 2 ≤ n)
    {L : ((B × Fin n) × Bool) → List V} {r : V}
    {R : Equiv.Perm (B × Bool)} {t : (B × Fin n) × Bool → Bool}
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j)) (hL : ∀ i, 2 ≤ (L i).length)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) +
        portSum r L (squareCaps (chainPerm hn R) t) c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1) (h2 : ∀ p, R (R p) ≠ p) :
    ¬ HasStrictCycleCuts x := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard : 3 ≤ Fintype.card (ChainNode B) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    have hb : 0 < Fintype.card B := Fintype.card_pos
    omega
  refine not_cycleCuts_of_simple_quotient hx
    (fun v => chainNode hn R (component L v))
    ((chainNode_surjective hn R h2).comp (component_surjective r hd hL))
    hcard (fun e => (chainEdge R e).1) (fun e => (chainEdge R e).2)
    (chainEdge_ne R hR) (chainEdge_injective R hR h2) (chainEdge_degree R) ?_
  intro c hs hz
  have hq := rail_objective_quotient hd hL hv
    (fun i j => c (chainNode hn R i) (chainNode hn R j))
    (fun i j => hs _ _) (fun i => hz _)
  rw [chainCap_sum hn R h2 t c hs hz] at hq
  exact hq

#print axioms not_cycleCuts_square_chain

end

end RailBridge.Subdivision
