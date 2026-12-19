import SquareCapCuts

/-!
# Cut bounds after digon compression

The four-edge cut bound also applies to the compressed ports.
-/

namespace RailBridge

open Finset

variable {V B : Type} [Fintype V] [Fintype B]

/-- Digon compression preserves the four-edge cut bound. -/
theorem pair_cut (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (h4 : ∀ g : V → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : V × Bool => g p.1 ≠ g (a p).1).card)
    (g : B → Bool) (hg : PathSubtour.Nonconstant g) :
    4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card := by
  classical
  let f : V → Bool := fun v => g (j (v, false)).1
  have fj (p : V × Bool) : f p.1 = g (j p).1 := by
    obtain ⟨v, b⟩ := p
    cases b
    · rfl
    · simpa [f, twin] using
        congrArg (fun q : B × Bool => g q.1) (hj (v, true))
  have hf : PathSubtour.Nonconstant f := by
    obtain ⟨u, v, huv⟩ := hg
    refine ⟨(i (u, false)).1, (i (v, false)).1, ?_⟩
    rw [fj (i (u, false)), fj (i (v, false)), hji, hji]
    exact huv
  let S := univ.filter fun p : V × Bool => f p.1 ≠ f (a p).1
  let T := univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1
  have hnondigon {p : V × Bool} (hp : p ∈ S) : a (a p) ≠ p := by
    intro hcycle
    have hsame : g (j p).1 = g (j (a p)).1 := by
      exact (congrArg (fun q : B × Bool => g q.1) (hd p hcycle)).symm
    have hchange := (mem_filter.mp hp).2
    apply hchange
    rw [fj p, fj (a p)]
    exact hsame
  have hmaps {p : V × Bool} (hp : p ∈ S) : j p ∈ T := by
    have hcycle := hnondigon hp
    have hjap : j (a p) = R (j p) := by
      calc
        j (a p) = j (a (i (j p))) := by rw [hij p hcycle]
        _ = j (i (R (j p))) := congrArg j (ha (j p))
        _ = R (j p) := hji _
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hchange := (mem_filter.mp hp).2
    rw [fj p, fj (a p), hjap] at hchange
    exact hchange
  have hinj : Set.InjOn j (S : Set (V × Bool)) := by
    intro p hp q hq hpq
    calc
      p = i (j p) := (hij p (hnondigon hp)).symm
      _ = i (j q) := congrArg i hpq
      _ = q := hij q (hnondigon hq)
  have hcard : S.card ≤ T.card :=
    card_le_card_of_injOn j (fun p hp => hmaps hp) hinj
  exact (h4 f hf).trans hcard

/-- A fixed-point-free triangle system with four-edge cuts has no label loops. -/
theorem pair_no_loop (R : Equiv.Perm (B × Bool))
    (h4 : ∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (hne : ∀ p, R p ≠ p) :
    ∀ p, p.1 ≠ (R p).1 := by
  classical
  have pair_eq_or_twin (u v : B × Bool) (hfst : u.1 = v.1) :
      u = v ∨ u = twin v := by
    obtain ⟨u, bu⟩ := u
    obtain ⟨v, bv⟩ := v
    simp only at hfst
    subst v
    cases bu <;> cases bv <;> simp [twin]
  intro p hp
  have hRp : R p = twin p := by
    rcases pair_eq_or_twin (R p) p hp.symm with h | h
    · exact (hne p h).elim
    · exact h
  let q := R (R p)
  have hRq : R q = p := by simpa [q] using htri p
  have hqp : q.1 ≠ p.1 := by
    intro hsame
    rcases pair_eq_or_twin q p hsame with h | h
    · have hbad := congrArg R h
      rw [hRq] at hbad
      exact hne p hbad.symm
    · have hbad : R (R p) = R p := by simpa [q, hRp] using h
      exact hne p (R.injective hbad)
  let g : B → Bool := fun v => decide (v = p.1)
  have hg : PathSubtour.Nonconstant g := by
    refine ⟨p.1, q.1, ?_⟩
    simp [g, hqp]
  let S := univ.filter fun x : B × Bool => g x.1 ≠ g (R x).1
  have hsub : S ⊆ {twin p, q} := by
    intro x hx
    have hchange := (mem_filter.mp hx).2
    by_cases hxp : x.1 = p.1
    · rcases pair_eq_or_twin x p hxp with h | h
      · subst x
        exfalso
        apply hchange
        simp [g, hRp, twin]
      · simp [h]
    · have hRxp : (R x).1 = p.1 := by
        by_contra hnot
        apply hchange
        simp [g, hxp, hnot]
      rcases pair_eq_or_twin (R x) p hRxp with h | h
      · have hxq : x = q := R.injective (h.trans hRq.symm)
        simp [hxq]
      · have hxeq : x = p := R.injective (h.trans hRp.symm)
        exact (hxp (congrArg Prod.fst hxeq)).elim
  have hsmall : S.card ≤ 2 := by
    calc
      S.card ≤ ({twin p, q} : Finset (B × Bool)).card := card_le_card hsub
      _ ≤ 2 := card_insert_le _ _
  have hlarge := h4 g hg
  change 4 ≤ S.card at hlarge
  omega

#print axioms pair_cut
#print axioms pair_no_loop

end RailBridge
