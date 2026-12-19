import SquareWeights

/-!
# Heavy edge removal on fibers

Removal of at most one heavy edge from each fiber preserves the connectivity of the two internal matchings on each fiber.
-/

namespace FundamentalMatch

open Finset FractionalCuts

/-- An internal matching gives a finite edge type with one edge for each pair. -/
theorem fiber_match_edges {W F : Type} [Fintype W] {M : W → W} {pi : W → F}
    (hM : IsMatching M) (hMi : Internal pi M) :
    ∃ (E : Type) (_ : Fintype E) (d : E → W × W),
      (∀ e, pi (d e).1 = pi (d e).2) ∧
      (∀ b : W → Bool, (∀ e, b (d e).1 = b (d e).2) → Invariant M b) ∧
      ∀ c : W → W → ℝ, (∀ p q, c p q = c q p) →
        (∑ e, c (d e).1 (d e).2) = (∑ p, c p (M p)) / 2 := by
  let r : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let E := {p : W // r p < r (M p)}
  have hlt (p : W) (hp : ¬ r p < r (M p)) : r (M p) < r (M (M p)) := by
    rw [hM.1 p]
    exact lt_of_le_of_ne (not_lt.mp hp) (r.injective.ne (hM.2 p))
  have hnot (p : W) (hp : r p < r (M p)) : ¬ r (M p) < r (M (M p)) := by
    rw [hM.1 p]
    exact lt_asymm hp
  refine ⟨E, inferInstance, fun e => (e.1, M e.1), ?_, ?_, ?_⟩
  · intro e
    exact (hMi e.1).symm
  · intro b hb p
    by_cases hp : r p < r (M p)
    · exact (hb ⟨p, hp⟩).symm
    · exact (hb ⟨M p, hlt p hp⟩).trans (congrArg b (hM.1 p))
  · intro c hc
    let swap : E ≃ {p : W // ¬ r p < r (M p)} :=
      { toFun := fun e => ⟨M e.1, hnot e.1 e.2⟩
        invFun := fun e => ⟨M e.1, hlt e.1 e.2⟩
        left_inv := fun e => Subtype.ext (hM.1 e.1)
        right_inv := fun e => Subtype.ext (hM.1 e.1) }
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun p : W => r p < r (M p)) (fun p => c p (M p))
    have hswap : (∑ e : {p : W // ¬ r p < r (M p)}, c e.1 (M e.1)) =
        ∑ e : E, c e.1 (M e.1) := by
      rw [← Equiv.sum_comp swap]
      refine sum_congr rfl fun e _ => ?_
      change c (M e.1) (M (M e.1)) = c e.1 (M e.1)
      rw [hM.1 e.1, hc]
    rw [hswap] at hsplit
    linarith

#print axioms fiber_match_edges

/-- Each fiber has one missing heavy edge or none.
A coloring that is constant on `M` and on the remaining heavy edges is constant on each fiber. -/
theorem fiber_delete {I W F : Type} [Fintype W]
    {v : (I × Bool × Bool) ≃ W} {M H : W → W} {pi : W → F}
    (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H) (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (A : Finset (I × Bool))
    (ha : ∀ i j, i ∉ A → j ∉ A → pi (v (i.1,i.2,false)) = pi (v (j.1,j.2,false)) → i = j)
    (b : W → Bool) (hb : Invariant M b)
    (h : ∀ i ∈ A, b (v (i.1,i.2,false)) = b (v (i.1,i.2,true))) :
    FiberConstant pi b := by
  classical
  have hHinv : Function.Involutive H := by
    intro p
    obtain ⟨⟨i, r, d⟩, rfl⟩ := v.surjective p
    simp [hv]
  have hHfix : ∀ p, H p ≠ p := by
    intro p hp
    obtain ⟨⟨i, r, d⟩, rfl⟩ := v.surjective p
    rw [hv] at hp
    have hEq := v.injective hp
    cases d <;> simp at hEq
  have hpi (x : I × Bool) : pi (v (x.1, x.2, true)) = pi (v (x.1, x.2, false)) := by
    simpa [hv x.1 x.2 false] using hHi (v (x.1, x.2, false))
  have hpair (x : I × Bool) : b (v (x.1, x.2, false)) = b (v (x.1, x.2, true)) := by
    by_cases hx : x ∈ A
    · exact h x hx
    · by_contra hne
      let f : F := pi (v (x.1, x.2, false))
      let c : W → Bool := fun p => if pi p = f then b p else false
      have hMset : univ.filter (fun p => c p ≠ c (M p)) = ∅ := by
        ext p
        simp [c, hMi p, hb p]
      have hHset :
          univ.filter (fun p => c p ≠ c (H p)) =
            {v (x.1, x.2, false), v (x.1, x.2, true)} := by
        ext p
        obtain ⟨⟨i, r, d⟩, rfl⟩ := v.surjective p
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hdiff
          have hpf : pi (v (i, r, d)) = f := by
            by_contra hpf
            simp [c, hpf, hHi (v (i, r, d))] at hdiff
          have hpf0 : pi (v (i, r, false)) = f := by
            cases d
            · exact hpf
            · exact (hpi (i, r)).symm.trans hpf
          have hirA : (i, r) ∉ A := by
            intro hirA
            have hsame := h (i, r) hirA
            cases d <;> simp [c, hv, hpi (i, r), hpf0, hsame] at hdiff
          have hxeq : (i, r) = x := ha (i, r) x hirA hx hpf0
          cases hxeq
          cases d <;> simp
        · rintro (hp | hp)
          · rw [hp]
            simp [c, f, hv, hpi x, hne]
          · rw [hp]
            simp [c, f, hv, hpi x, Ne.symm hne]
      have hmod := TerminalChains.card_mismatch_add_mod_four hM.1 hHinv c false
        (fun p hp => (hM.2 p hp).elim) (fun p hp => (hHfix p hp).elim)
      rw [hMset, hHset] at hmod
      have hcard : ({v (x.1, x.2, false), v (x.1, x.2, true)} : Finset W).card = 2 := by
        rw [card_pair]
        intro heq
        have := v.injective heq
        simp at this
      rw [hcard] at hmod
      norm_num at hmod
  refine hc b hb ?_
  intro p
  obtain ⟨⟨i, r, d⟩, rfl⟩ := v.surjective p
  rw [hv]
  cases d
  · exact (hpair (i, r)).symm
  · exact hpair (i, r)

#print axioms fiber_delete

end FundamentalMatch
