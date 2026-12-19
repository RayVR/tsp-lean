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

theorem path_cut_weight {V : Type} [Fintype V] [DecidableEq V]
    (r : V) (L : I → List V) (l : I → ℕ) (v : ∀ i, Fin (l i + 1) → V)
    (hform : ∀ i, L i = List.ofFn (v i))
    (hall : ∀ i, (L i).Nodup) (hdis : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) (hsize : 3 ≤ Fintype.card V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u w, c u w = c w u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (f : V → V → ℕ) (hf : ∀ u w, f u w = f w u)
    (hsupp : ∀ u w, 0 < f u w → 0 < x u w) (g : V → Bool) :
    railCut f g =
      (∑ i, ∑ s : Fin (l i), if g (v i s.castSucc) ≠ g (v i s.succ) then
        f (v i s.castSucc) (v i s.succ) else 0) +
      ∑ p, if g (portCity r L p) ≠ g (portCity r L (R p)) then
        f (portCity r L p) (portCity r L (R p)) else 0 := by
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
    rcases cap_entries r L R hsize hx hv u v with h | h | ⟨h, _⟩
    · have h0 : f u v = 0 := Nat.eq_zero_of_not_pos fun ht => (hsupp u v ht).ne' h
      simp [c, y, h0]
    · norm_num [c, h]
    · norm_num [c, h]
      ring
  have hd (u v) : delta S u v = if g u ≠ g v then 1 else 0 := by
    cases hu : g u <;> cases hw : g v <;> simp [delta, S, hu, hw]
  have hs (i) (a b : Fin (l i + 1)) : x (v i a) (v i b) ≠ 1 / 2 := by
    have hm (t) : v i t ∈ L i := by
      rw [hform, List.mem_ofFn']
      exact ⟨t, rfl⟩
    exact same_rail_ne_half r L R hdis hL hsize hx hv hR i _ _ (hm a) (hm b)
  have hl (i) : line c (L i) = ∑ s : Fin (l i),
      if g (v i s.castSucc) ≠ g (v i s.succ) then y (v i s.castSucc) (v i s.succ) else 0 := by
    rw [hform, line_ofFn]
    refine sum_congr rfl fun s _ => ?_
    simp only [c, hs, if_false, hd, mul_one, ite_mul, one_mul, zero_mul]
  have hp : portSum r L R c / 2 = ∑ p,
      if g (portCity r L p) ≠ g (portCity r L (R p)) then
        y (portCity r L p) (portCity r L (R p)) else 0 := by
    unfold portSum
    rw [Finset.sum_div]
    refine sum_congr rfl fun p _ => ?_
    simp [c, hd, cap_half r L hall hdis hL hx hv hR hsep p, ite_mul, ite_div]
  have h := hv c hc
  have ht : Sᶜ = univ.filter fun u => g u = false := by
    ext u
    cases he : g u <;> simp [S, he]
  rw [ho, cutWeight, crossWeight, ht, hp] at h
  simp_rw [hl] at h
  unfold railCut
  unfold S y at h
  exact_mod_cast h

theorem raw_cut_weight (hn : 2 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1)
    (hsep : ∀ p, R (R p) ≠ p) (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v) (g : City I n → Bool) :
    railCut f g =
      (∑ i, ∑ s : Fin n, if g (i, s.castSucc) ≠ g (i, s.succ) then
        f (i, s.castSucc) (i, s.succ) else 0) +
      ∑ p, if g (tip n p) ≠ g (tip n (R p)) then f (tip n p) (tip n (R p)) else 0 := by
  simpa only [portCity_rails] using path_cut_weight r (rails n) (fun _ => n)
    (fun i a => (i,a)) (fun _ => rfl) (rails_nodup n) (fun _ _ => rails_disjoint n)
    (by intro i; rw [rails_length]; omega) (rail_card r hn) hx hv hR hsep f hf hsupp g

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
