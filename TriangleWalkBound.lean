import TriangleLocalBound
import RailEndpoint
import RailCutTest
import RailWalkBudget

/-!
# Local bounds for a walk packing

Each rail, its steps and its two cap incidences give one augmented path.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}

/-- The multiplicity of one rail step. -/
def railStepCount (f : City I n → City I n → ℕ)
    (i : I) (t : Fin n) : ℕ := f (i, t.castSucc) (i, t.succ)

/-- The total cap multiplicity incident with one port. -/
def railCapCount (R : Equiv.Perm (I × Bool))
    (f : City I n → City I n → ℕ) (p : I × Bool) : ℕ :=
  ∑ e ∈ LineCore.side R p, f (tip n e) (tip n (R e))

/-- One endpoint and one rail step give a positive even cut. -/
theorem endpoint_side_cut (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (hcut : ∀ g, PathSubtour.Nonconstant g →
      2 ≤ railCut f g ∧ Even (railCut f g))
    (p : I × Bool) (s : Fin n) :
    2 ≤ railCapCount R f p + railStepCount f p.1 s ∧
      Even (railCapCount R f p + railStepCount f p.1 s) := by
  let g : City I n → Bool := fun v => decide (endOf (fun _ => s) v = p)
  have htip (q : I × Bool) : g (tip n q) = decide (q = p) := by
    simp only [g, endOf_tip]
  have step (i : I) (t : Fin n) :
      g (i, t.castSucc) ≠ g (i, t.succ) ↔ i = p.1 ∧ t = s := by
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
  have h := hcut g hnc
  have hraw := path_cut_weight r (rails n) (fun _ => n)
    (fun i a => (i, a)) (fun _ => rfl) (rails_nodup n)
    (fun _ _ => rails_disjoint n) (by intro i; rw [rails_length]; omega)
    hsize hx hv hR hsep f hf hsupp g
  rw [hraw] at h
  have hcross (q) : g (tip n q) ≠ g (tip n (R q)) ↔
      q ∈ LineCore.side R p := by
    rw [htip, htip, LineCore.mem_side]
    by_cases hq : q = p
    · subst q
      have hne : R p ≠ p := fun e => hR p (congrArg Prod.fst e.symm)
      simp [hne]
    simp [hq]
  have hline (i : I) : (∑ t : Fin n,
      if g (i, t.castSucc) ≠ g (i, t.succ) then
        f (i, t.castSucc) (i, t.succ) else 0) =
      if i = p.1 then f (i, s.castSucc) (i, s.succ) else 0 := by
    simp_rw [step]
    by_cases hi : i = p.1 <;> simp [hi]
  simp only [portCity_rails] at h
  simp_rw [hline, hcross] at h
  rw [sum_ite_eq' univ p.1, if_pos (mem_univ _), ← sum_filter,
    filter_mem_eq_inter, univ_inter] at h
  simpa [railCapCount, railStepCount, add_comm] using h

/-- The local arithmetic, parity and zero-uniqueness facts for one rail. -/
def LocalRailBound (R : Equiv.Perm (I × Bool))
    (f : City I n → City I n → ℕ) (i : I) : Prop :=
  let A := railStepCount f i
  let a := railCapCount R f (i, false)
  let b := railCapCount R f (i, true)
  (∀ t, Even (A t) ↔ Even a) ∧
  (Even b ↔ Even a) ∧
  (∀ u v : Fin n ⊕ Bool,
    triangleCount A a b u = 0 → triangleCount A a b v = 0 → u = v) ∧
  (n + 2) + (if Even a then n else 0) +
      (if Even a ∧ 0 < a ∧ 0 < b ∧ ∀ t, 0 < A t then 2 else 0) ≤
    a + b + ∑ t, A t

/-- A positive even walk gives the sharp local bound on each rail. -/
theorem localRailBound_of_walk
    (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (hcut : ∀ g, PathSubtour.Nonconstant g →
      2 ≤ railCut f g ∧ Even (railCut f g)) (i : I) :
    LocalRailBound R f i := by
  let A := railStepCount f i
  let a := railCapCount R f (i, false)
  let b := railCapCount R f (i, true)
  have hleft (t : Fin n) : 2 ≤ a + A t ∧ Even (a + A t) :=
    endpoint_side_cut hn hsize hR hsep hv hx f hf hsupp hcut (i, false) t
  have hright (t : Fin n) : 2 ≤ b + A t ∧ Even (b + A t) :=
    endpoint_side_cut hn hsize hR hsep hv hx f hf hsupp hcut (i, true) t
  have hraw (g : City I n → Bool) := path_cut_weight r (rails n) (fun _ => n)
    (fun j u => (j, u)) (fun _ => rfl) (rails_nodup n)
    (fun _ _ => rails_disjoint n) (by intro j; rw [rails_length]; omega)
    hsize hx hv hR hsep f hf hsupp g
  have hinter : ∀ s t : Fin n, s ≠ t →
      2 ≤ A s + A t ∧ Even (A s + A t) := by
    apply interval_rail_cuts R (fun j t => railStepCount f j t)
    intro g hg hcap
    have h := hcut g hg
    rw [hraw g] at h
    simp only [portCity_rails] at h
    change (2 ≤ (∑ i, ∑ s : Fin n,
      if g (i, s.castSucc) ≠ g (i, s.succ) then railStepCount f i s else 0) +
        ∑ p, if g (tip n p) ≠ g (tip n (R p)) then
          f (tip n p) (tip n (R p)) else 0) ∧
      Even ((∑ i, ∑ s : Fin n,
        if g (i, s.castSucc) ≠ g (i, s.succ) then railStepCount f i s else 0) +
          ∑ p, if g (tip n p) ≠ g (tip n (R p)) then
            f (tip n p) (tip n (R p)) else 0) at h
    have hz (p : I × Bool) : g (tip n p) = g (tip n (R p)) := hcap p
    have hcapsum : (∑ p, if g (tip n p) ≠ g (tip n (R p)) then
        f (tip n p) (tip n (R p)) else 0) = 0 := by
      apply sum_eq_zero
      intro p _
      rw [if_neg]
      exact fun hp => hp (hz p)
    rw [hcapsum, add_zero] at h
    exact h
  have hcaps : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨ha, hb⟩
    let g : City I n → Bool := fun u => decide (u.1 = i)
    let p : I × Bool := (i, false)
    have hg : PathSubtour.Nonconstant g := by
      refine ⟨(i, 0), ((R p).1, 0), ?_⟩
      have hne : (R p).1 ≠ i := (hR p).symm
      simp [g, p, hne]
    have hside (q : I × Bool) (hq : q ∈ LineCore.side R (i, false)) :
        f (tip n q) (tip n (R q)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (single_le_sum (fun _ _ => Nat.zero_le _) hq).trans_eq ha
    have hside' (q : I × Bool) (hq : q ∈ LineCore.side R (i, true)) :
        f (tip n q) (tip n (R q)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (single_le_sum (fun _ _ => Nat.zero_le _) hq).trans_eq hb
    have hcapzero (q : I × Bool) (hq : g (tip n q) ≠ g (tip n (R q))) :
        f (tip n q) (tip n (R q)) = 0 := by
      have hor : q ∈ LineCore.side R (i, false) ∨
          q ∈ LineCore.side R (i, true) := by
        rw [LineCore.mem_side, LineCore.mem_side]
        by_cases hqi : q.1 = i
        · rcases q with ⟨j, z⟩
          cases z
          · exact Or.inl (Or.inl (Prod.ext hqi rfl))
          · exact Or.inr (Or.inl (Prod.ext hqi rfl))
        have hneq : ¬(q.1 = i ↔ (R q).1 = i) := by
          simpa [g, tip] using hq
        have hri : (R q).1 = i := Classical.byContradiction fun hri => by
          apply hneq
          constructor
          · exact fun h => (hqi h).elim
          · exact fun h => (hri h).elim
        cases hrb : (R q).2
        · exact Or.inl (Or.inr (Prod.ext hri hrb))
        · exact Or.inr (Or.inr (Prod.ext hri hrb))
      exact hor.elim (hside q) (hside' q)
    have h := (hcut g hg).1
    rw [hraw g] at h
    simp only [portCity_rails] at h
    have hsteps : (∑ j, ∑ t : Fin n,
        if g (j, t.castSucc) ≠ g (j, t.succ) then
          f (j, t.castSucc) (j, t.succ) else 0) = 0 := by
      apply sum_eq_zero
      intro j _
      apply sum_eq_zero
      intro t _
      simp [g]
    rw [hsteps, zero_add] at h
    have hz : (∑ q, if g (tip n q) ≠ g (tip n (R q)) then
        f (tip n q) (tip n (R q)) else 0) = 0 := by
      apply sum_eq_zero
      intro q _
      split
      next hq => simp [hcapzero q hq]
      next => rfl
    rw [hz] at h
    omega
  have hparA (t : Fin n) : Even (A t) ↔ Even a :=
    (Nat.even_add.mp (hleft t).2).symm
  let t0 : Fin n := ⟨0, hn⟩
  have hparB : Even b ↔ Even a :=
    (Nat.even_add.mp (hright t0).2).trans
      (Nat.even_add.mp (hleft t0).2).symm
  have hzero : ∀ u v : Fin n ⊕ Bool,
      triangleCount A a b u = 0 → triangleCount A a b v = 0 → u = v := by
    intro u v hu hv
    cases u with
    | inl s =>
      cases v with
      | inl t =>
        by_cases hst : s = t
        · subst t; rfl
        have h := (hinter s t hst).1
        simp [triangleCount] at hu hv
        omega
      | inr z =>
        cases z
        · have h := (hleft s).1
          simp [triangleCount] at hu hv
          omega
        · have h := (hright s).1
          simp [triangleCount] at hu hv
          omega
    | inr z =>
      cases z
      · cases v with
        | inl t =>
          have h := (hleft t).1
          simp [triangleCount] at hu hv
          omega
        | inr w =>
          cases w
          · rfl
          · simp [triangleCount] at hu hv
            exact (hcaps ⟨hu, hv⟩).elim
      · cases v with
        | inl t =>
          have h := (hright t).1
          simp [triangleCount] at hu hv
          omega
        | inr w =>
          cases w
          · simp [triangleCount] at hu hv
            exact (hcaps ⟨hv, hu⟩).elim
          · rfl
  have hbound := triangle_local_bound A a b hparA hparB hzero
  exact ⟨hparA, hparB, hzero, hbound⟩

/-- Each member of a walk packing satisfies the local rail bound. -/
theorem walkPacking_localRailBounds
    (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    {m : ℕ} {C : ℝ} (hw : WalkPacking x m C) :
    ∃ f : Fin m → City I n → City I n → ℕ,
      (∀ j u v, f j u v = f j v u) ∧
      (∀ j g, PathSubtour.Nonconstant g →
        2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)) ∧
      (∀ u v, (((∑ j, f j u v : ℕ) : ℝ)) ≤ C * x u v) ∧
      (∀ j u v, 0 < f j u v → 0 < x u v) ∧
      ∀ j i, LocalRailBound R (f j) i := by
  obtain ⟨f, hf, hcut, hload⟩ := hw
  have hsupp (j : Fin m) (u v : City I n) (huv : 0 < f j u v) : 0 < x u v := by
    have hj : f j u v ≤ ∑ q, f q u v :=
      single_le_sum (s := univ) (f := fun q => f q u v)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hpos : (0 : ℝ) < ((∑ q, f q u v : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le huv hj
    have hb := hload u v
    by_contra! hnpos
    rw [le_antisymm hnpos (hx.nonneg u v), mul_zero] at hb
    exact (not_le_of_gt hpos) hb
  exact ⟨f, hf, hcut, hload, hsupp, fun j =>
    localRailBound_of_walk hn hsize hR hsep hv hx (f j) (hf j) (hsupp j) (hcut j)⟩

#print axioms localRailBound_of_walk
#print axioms walkPacking_localRailBounds

end

end RailBridge.Subdivision
