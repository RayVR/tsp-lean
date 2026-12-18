import GraphBoundary

/-!
# Cuts after simultaneous substitution

A Boolean cut can divide zero, one or at least two regions.
A divided region supplies at least half the required number of edges.
For one divided region, use the cuts on the base graph and the local cut.
-/

namespace RailBridge.Join

open Finset

noncomputable section

theorem expanded_cut {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {k : ℕ} (hk : 0 < k)
    (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hbase : ∀ y : V → Bool, PathSubtour.Nonconstant y → k ≤ boundary g y)
    (t : E → Fin k × Fin k)
    (hports : ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p)
    (W : V → Type) (D : V → Type)
    [∀ v, Fintype (W v)] [∀ v, Fintype (D v)]
    (d : ∀ v, D v → W v × W v) (a : ∀ v, Fin k → W v)
    (hlocal : ∀ v (s : W v → Bool), PathSubtour.Nonconstant s → ∀ y : Bool,
      k ≤ boundary (d v) s + ∑ p, jump (s (a v p)) y)
    (f : (Σ v, W v) → Bool) (hf : PathSubtour.Nonconstant f) :
    k ≤ (∑ v, boundary (d v) (fun x ↦ f ⟨v, x⟩)) +
      ∑ e, jump (f ⟨(g e).1, a (g e).1 (t e).1⟩)
        (f ⟨(g e).2, a (g e).2 (t e).2⟩) := by
  classical
  let s : (v : V) → W v → Bool := fun v x ↦ f ⟨v, x⟩
  let split : Finset V := univ.filter fun v ↦ PathSubtour.Nonconstant (s v)
  let p0 : Fin k := ⟨0, hk⟩
  let y : V → Bool := fun v ↦ s v (a v p0)
  let L := ∑ v, boundary (d v) (s v)
  let X := ∑ e, jump (s (g e).1 (a (g e).1 (t e).1))
    (s (g e).2 (a (g e).2 (t e).2))
  have hconst (v : V) (hv : v ∉ split) (x : W v) : s v x = y v := by
    by_contra hx
    exact hv (mem_filter.mpr ⟨mem_univ _, ⟨x, a v p0, hx⟩⟩)
  have htwo (v : V) (hv : v ∈ split) : k ≤ 2 * boundary (d v) (s v) := by
    have hs := (mem_filter.mp hv).2
    have h0 := hlocal v (s v) hs false
    have h1 := hlocal v (s v) hs true
    have hj : (∑ p, jump (s v (a v p)) false) +
        (∑ p, jump (s v (a v p)) true) = k := by
      rw [← sum_add_distrib]
      calc
        (∑ p, (jump (s v (a v p)) false + jump (s v (a v p)) true)) =
            ∑ _p : Fin k, 1 := by
              apply sum_congr rfl
              intro p _
              cases s v (a v p) <;> decide
        _ = k := by simp
    omega
  by_cases hmany : 2 ≤ split.card
  · obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp hmany
    have hvL : boundary (d v) (s v) ≤ L := by
      exact single_le_sum (s := univ) (f := fun u ↦ boundary (d u) (s u))
        (fun u _ ↦ Nat.zero_le _) (mem_univ v)
    have hwL : boundary (d w) (s w) ≤ L - boundary (d v) (s v) := by
      have hsum : boundary (d v) (s v) + boundary (d w) (s w) ≤ L := by
        calc
          _ = ∑ u ∈ {v, w}, boundary (d u) (s u) := by simp [hvw]
          _ ≤ ∑ u, boundary (d u) (s u) :=
            sum_le_sum_of_subset (subset_univ _)
      omega
    have hvb := htwo v hv
    have hwb := htwo w hw
    change k ≤ L + X
    omega
  have hsmall : split.card = 0 ∨ split.card = 1 := by omega
  rcases hsmall with hzero | hone
  · have hempty : split = ∅ := card_eq_zero.mp hzero
    have hy : PathSubtour.Nonconstant y := by
      obtain ⟨⟨u, x⟩, ⟨v, z⟩, huv⟩ := hf
      refine ⟨u, v, ?_⟩
      intro heq
      have hu := hconst u (by simp [hempty]) x
      have hv' := hconst v (by simp [hempty]) z
      exact huv (hu.trans (heq.trans hv'.symm))
    have hX : X = boundary g y := by
      unfold X boundary
      apply sum_congr rfl
      intro e _
      rw [hconst (g e).1 (by simp [hempty]), hconst (g e).2 (by simp [hempty])]
    have hb := hbase y hy
    change k ≤ L + X
    rw [hX]
    omega
  obtain ⟨v, hv⟩ := card_eq_one.mp hone
  have hvsplit : v ∈ split := by simp [hv]
  have hother (u : V) (hu : u ≠ v) (x : W u) : s u x = y u := by
    apply hconst u
    simp [hv, hu]
  have hLv : boundary (d v) (s v) ≤ L := by
    unfold L
    exact single_le_sum (s := univ) (f := fun u ↦ boundary (d u) (s u))
      (fun u _ ↦ Nat.zero_le _) (mem_univ v)
  by_cases hext : ∃ u, u ≠ v ∧ ∃ w, w ≠ v ∧ y u ≠ y w
  · obtain ⟨u, huv, w, hwv, huw⟩ := hext
    let y0 : V → Bool := fun x ↦ if x = v then false else y x
    let y1 : V → Bool := fun x ↦ if x = v then true else y x
    have hy0 : PathSubtour.Nonconstant y0 := ⟨u, w, by simp [y0, huv, hwv, huw]⟩
    have hy1 : PathSubtour.Nonconstant y1 := ⟨u, w, by simp [y1, huv, hwv, huw]⟩
    have hdeg : (∑ e, ((if (g e).1 = v then 1 else 0) +
        (if (g e).2 = v then 1 else 0))) = k := by
      simpa using hports v (fun _ ↦ 1)
    have hedge (e : E) :
        jump (y0 (g e).1) (y0 (g e).2) + jump (y1 (g e).1) (y1 (g e).2) ≤
          2 * jump (s (g e).1 (a (g e).1 (t e).1))
            (s (g e).2 (a (g e).2 (t e).2)) +
          (if (g e).1 = v then 1 else 0) + (if (g e).2 = v then 1 else 0) := by
      by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v
      · exact (hg e (h1.trans h2.symm)).elim
      · rw [hother (g e).2 h2]
        simp [y0, y1, h1, h2, jump]
        cases y (g e).2 <;> cases s (g e).1 (a (g e).1 (t e).1) <;> decide
      · rw [hother (g e).1 h1]
        simp [y0, y1, h1, h2, jump]
        cases y (g e).1 <;> cases s (g e).2 (a (g e).2 (t e).2) <;> decide
      · rw [hother (g e).1 h1, hother (g e).2 h2]
        simp [y0, y1, h1, h2, jump]
        cases y (g e).1 <;> cases y (g e).2 <;> decide
    have havg : boundary g y0 + boundary g y1 ≤ 2 * X + k := by
      unfold boundary X
      rw [← sum_add_distrib]
      calc
        _ ≤ ∑ e, (2 * jump (s (g e).1 (a (g e).1 (t e).1))
              (s (g e).2 (a (g e).2 (t e).2)) +
            (if (g e).1 = v then 1 else 0) + (if (g e).2 = v then 1 else 0)) :=
          sum_le_sum fun e _ ↦ hedge e
        _ = 2 * (∑ e, jump (s (g e).1 (a (g e).1 (t e).1))
              (s (g e).2 (a (g e).2 (t e).2))) +
            ∑ e, ((if (g e).1 = v then 1 else 0) +
              (if (g e).2 = v then 1 else 0)) := by
                rw [mul_sum]
                simp only [sum_add_distrib]
                omega
        _ = 2 * (∑ e, jump (s (g e).1 (a (g e).1 (t e).1))
              (s (g e).2 (a (g e).2 (t e).2))) + k := by rw [hdeg]
    have hb0 := hbase y0 hy0
    have hb1 := hbase y1 hy1
    have hX : k ≤ 2 * X := by omega
    have hB : k ≤ 2 * boundary (d v) (s v) := htwo v hvsplit
    change k ≤ L + X
    omega
  · push_neg at hext
    have hexact (z : Bool) (hz : ∀ u, u ≠ v → y u = z) :
        X = ∑ p, jump (s v (a v p)) z := by
      unfold X
      rw [← hports v (fun p ↦ jump (s v (a v p)) z)]
      apply sum_congr rfl
      intro e _
      by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v
      · exact (hg e (h1.trans h2.symm)).elim
      · subst h1
        rw [hother (g e).2 h2, hz (g e).2 h2]
        simp [h2]
      · subst h2
        rw [hother (g e).1 h1, hz (g e).1 h1]
        simp [h1, jump, eq_comm]
      · rw [hother (g e).1 h1, hother (g e).2 h2, hz (g e).1 h1, hz (g e).2 h2]
        simp [h1, h2, jump]
    by_cases hz : ∀ u, u ≠ v → y u = false
    · have hX := hexact false hz
      have hl := hlocal v (s v) (mem_filter.mp hvsplit).2 false
      change k ≤ L + X
      rw [hX]
      omega
    · push_neg at hz
      obtain ⟨u, huv, hu⟩ := hz
      have hyu : y u = true := by cases h : y u <;> simp_all
      have hall : ∀ w, w ≠ v → y w = true := by
        intro w hw
        rw [← hext u huv w hw]
        exact hyu
      have hX := hexact true hall
      have hl := hlocal v (s v) (mem_filter.mp hvsplit).2 true
      change k ≤ L + X
      rw [hX]
      omega

#print axioms expanded_cut

end
end RailBridge.Join
