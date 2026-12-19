import RailOmission
import LineCore

/-!
# The multiplicity on a cut of a rail expansion

Each supported edge is a unit step or a single half-weight cap edge.
A cut can cross edges of both types.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture CutObjectives

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}

theorem raw_cut_weight (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p) (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v) (g : City I n → Bool) :
    railCut f g =
      (∑ i, ∑ s : Fin n, if g (i, s.castSucc) ≠ g (i, s.succ) then
        f (i, s.castSucc) (i, s.succ) else 0) +
      ∑ p, if g (tip n p) ≠ g (tip n (R p)) then f (tip n p) (tip n (R p)) else 0 := by
  let S := univ.filter fun u => g u = true
  let y := fun u v => (f u v : ℝ)
  let c := fun u v => delta S u v * y u v * (if x u v = 1 / 2 then 2 else 1)
  have hy (u v) : y u v = y v u := by simp only [y, hf u v]
  have hc (u v) : c u v = c v u := by
    simp only [c, delta_symm S u v, hy u v, hx.symm u v]
  have ho : objective c x = cutWeight y S := by
    rw [← objective_delta hy]
    unfold objective
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rcases rail_entries (rail_card r hn) hx hv u v with h | h | ⟨h, _⟩
    · have h0 : f u v = 0 := Nat.eq_zero_of_not_pos fun ht => (hsupp u v ht).ne' h
      simp [c, y, h0]
    · norm_num [c, h]
    · norm_num [c, h]
      ring
  have hd (u v) : delta S u v = if g u ≠ g v then 1 else 0 := by
    cases hu : g u <;> cases hw : g v <;> simp [delta, S, hu, hw]
  have hs (i) (a b : Fin (n + 1)) : x (i,a) (i,b) ≠ 1/2 := by
    intro he
    rcases rail_entries (rail_card r hn) hx hv (i,a) (i,b) with h | h | ⟨_, p, hp⟩
    · linarith
    · linarith
    simp only [tip, Prod.mk.injEq] at hp
    rcases hp with h | h
    · exact hR p (h.1.1.symm.trans h.2.1)
    · exact hR p (h.2.1.symm.trans h.1.1)
  have hl (i) : line c (rails n i) = ∑ s : Fin n,
      if g (i, s.castSucc) ≠ g (i, s.succ) then y (i, s.castSucc) (i, s.succ) else 0 := by
    rw [rails, line_ofFn]
    refine sum_congr rfl fun s _ => ?_
    simp only [c, hs, if_false, hd, mul_one, ite_mul, one_mul, zero_mul]
  have hp : portSum r (rails n) R c / 2 = ∑ p,
      if g (tip n p) ≠ g (tip n (R p)) then y (tip n p) (tip n (R p)) else 0 := by
    unfold portSum
    rw [Finset.sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [portCity_rails, portCity_rails]
    simp [c, hd, port_arc_half (show 1 ≤ n by omega) hx hv hR hsep p, ite_mul, ite_div]
  have h := hv c hc
  have ht : Sᶜ = univ.filter fun u => g u = false := by
    ext u
    cases he : g u <;> simp [S, he]
  rw [ho, cutWeight, crossWeight, ht, hp] at h
  simp_rw [hl] at h
  unfold railCut
  unfold S y at h
  exact_mod_cast h

theorem endpoint_side_even (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p) (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (he : ∀ g, PathSubtour.Nonconstant g → Even (railCut f g))
    (p : I × Bool) (s : Fin n) :
    Even ((∑ e ∈ LineCore.side R p, f (tip n e) (tip n (R e))) +
      f (p.1, s.castSucc) (p.1, s.succ)) := by
  let g : City I n → Bool := fun v => decide (endOf (fun _ => s) v = p)
  have htip (q : I × Bool) : g (tip n q) = decide (q = p) := by
    simp only [g, endOf_tip]
  have step (i : I) (t : Fin n) : g (i, t.castSucc) ≠ g (i, t.succ) ↔ i = p.1 ∧ t = s := by
    dsimp only [g, endOf]
    by_cases hts : t = s
    · subst t
      rcases p with ⟨u, b⟩
      cases b <;> simp [Prod.ext_iff]
    have heq : decide (s.val < t.val + 1) = decide (s.val < t.val) := by
      apply decide_eq_decide.mpr
      omega
    simp [heq, hts]
  have hnc : PathSubtour.Nonconstant g :=
    ⟨_, _, (step p.1 s).mpr ⟨rfl, rfl⟩⟩
  have h := he g hnc
  rw [raw_cut_weight hn hR hsep hv hx f hf hsupp] at h
  have hcross (q) : g (tip n q) ≠ g (tip n (R q)) ↔ q ∈ LineCore.side R p := by
    rw [htip, htip, LineCore.mem_side]
    by_cases hq : q = p
    · subst q
      have hne : R p ≠ p := fun h => hR p (congrArg Prod.fst h.symm)
      simp [hne]
    simp [hq]
  have hline (i : I) : (∑ t : Fin n,
      if g (i, t.castSucc) ≠ g (i, t.succ) then f (i, t.castSucc) (i, t.succ) else 0) =
      if i = p.1 then f (i, s.castSucc) (i, s.succ) else 0 := by
    simp_rw [step]
    by_cases h : i = p.1 <;> simp [h]
  simp_rw [hline, hcross] at h
  rw [sum_ite_eq' univ p.1, if_pos (mem_univ _), ← sum_filter, filter_mem_eq_inter,
    univ_inter, add_comm] at h
  exact h

end RailBridge.Subdivision
