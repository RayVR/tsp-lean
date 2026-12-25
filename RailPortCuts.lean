import ParallelLoads
import LineCore
import RailSlots
import VariableRails

/-!
# An exact test on the ports for paths of arbitrary lengths

On each path, select a step of minimum multiplicity in each walk.
A cut at these steps tests connectivity on the ports.
The two sides of such a cut give the local parity equations.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

variable {I : Type} [Fintype I] [DecidableEq I]
  {L : I → ℕ} {R : Equiv.Perm (I × Bool)} {k : ℕ}

/-- A cut on the ports extends through one selected step on each path. -/
private theorem port_conditions (hR : ∀ p, p.1 ≠ (R p).1)
    (w : ∀ i, Fin (L i) → ℕ) (b : I × Bool → ℕ)
    (s : ∀ i, Fin (L i))
    (h : ∀ g : VarCity L → Bool, PathSubtour.Nonconstant g →
      let m := (∑ i, ∑ t : Fin (L i), if g ⟨i,t.castSucc⟩ ≠ g ⟨i,t.succ⟩ then
        w i t else 0) + ∑ p, if g (varTip L p) ≠ g (varTip L (R p)) then b p else 0
      2 ≤ m ∧ Even m) :
    (∀ p, Even (w p.1 (s p.1) + b p + b (R.symm p))) ∧
    (∀ g : I × Bool → Bool, (∀ i, 0 < w i (s i) → g (i,false) = g (i,true)) →
      (∀ p, 0 < b p → g p = g (R p)) → ∀ p q, g p = g q) := by
  have hcut (g : I × Bool → Bool) (hg : PathSubtour.Nonconstant g) :
      let m := (∑ i, if g (i,false) ≠ g (i,true) then w i (s i) else 0) +
        ∑ p, if g p ≠ g (R p) then b p else 0
      2 ≤ m ∧ Even m := by
    let c := fun a : VarCity L => g (a.1, decide ((s a.1).val < a.2.val))
    have ht (p) : c (varTip L p) = g p := by
      rcases p with ⟨i,t⟩
      cases t <;> simp [c, varTip, (s i).isLt]
    have hc : PathSubtour.Nonconstant c := by
      obtain ⟨p,q,hpq⟩ := hg
      exact ⟨varTip L p, varTip L q, by rwa [ht, ht]⟩
    have hl (i) : (∑ t : Fin (L i), if c ⟨i,t.castSucc⟩ ≠ c ⟨i,t.succ⟩ then
        w i t else 0) = if g (i,false) ≠ g (i,true) then w i (s i) else 0 := by
      rw [Fintype.sum_eq_single (s i)]
      · simp [c]
      intro t ht'
      have he : decide ((s i).val < t.val + 1) = decide ((s i).val < t.val) := by
        apply decide_eq_decide.mpr
        omega
      simp [c, he]
    simpa only [hl, ht] using h c hc
  constructor
  · intro p
    let g := fun q => decide (q = p)
    have hr : R p ≠ p := fun e => hR p (congrArg Prod.fst e.symm)
    have hg : PathSubtour.Nonconstant g := ⟨p, R p, by simp [g, hr]⟩
    have hc (q) : g q ≠ g (R q) ↔ q ∈ LineCore.side R p := by
      rw [LineCore.mem_side]
      by_cases hq : q = p
      · subst q
        simp [g, hr]
      simp [g, hq]
    have hl (i) : g (i,false) ≠ g (i,true) ↔ i = p.1 := by
      rcases p with ⟨j,t⟩
      cases t <;> simp [g]
    have he := (hcut g hg).2
    simp_rw [hl, hc] at he
    rw [sum_ite_eq' univ p.1, if_pos (mem_univ _), ← sum_filter,
      filter_mem_eq_inter, univ_inter, LineCore.side_sum_symm hR, ← add_assoc] at he
    exact he
  intro g hw hb p q
  by_contra hp
  have hg := (hcut g ⟨p,q,hp⟩).1
  have zero (n : ℕ) (u v : Bool) (h : 0 < n → u = v) :
      (if u ≠ v then n else 0) = 0 := by
    split
    next hne => exact Nat.eq_zero_of_not_pos fun hn => hne (h hn)
    rfl
  have hr (i) := zero _ _ _ (hw i)
  have hc (t) := zero _ _ _ (hb t)
  simp only [hr, hc, sum_const_zero, add_zero] at hg
  omega

/-- Select a position with a minimum number of omissions. The total number of omissions bounds this minimum. -/
private theorem path_budget {l m B : ℕ} (hl : 0 < l) (w : Fin m → Fin l → ℕ)
    (s : Fin m → Fin l)
    (hmin : ∀ j t, w j (s j) ≤ w j t)
    (he : ∀ j t, Even (w j (s j)) ↔ Even (w j t))
    (hz : ∀ j t u, w j t = 0 → w j u = 0 → t = u)
    (hb : ∀ t, (∑ j, w j t) ≤ B) :
    ∃ r, l * r ≤ (univ.filter fun j => w j (s j) = 0).card ∧
      (∑ j, if w j (s j) = 0 then 2 else w j (s j)) ≤ B + 2 * r := by
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let omissions := fun t : Fin l => (univ.filter fun j => w j t = 0).card
  obtain ⟨t, _, ht⟩ := exists_min_image univ omissions univ_nonempty
  let r := omissions t
  refine ⟨r, ?_, ?_⟩
  · calc
      l * r = ∑ u : Fin l, r := by simp
      _ ≤ ∑ u : Fin l, omissions u := sum_le_sum fun u _ => ht u (mem_univ u)
      _ = ∑ j : Fin m, ∑ u : Fin l, if w j u = 0 then 1 else 0 := by
        simp only [omissions, card_filter]
        exact sum_comm
      _ = ∑ j : Fin m, if w j (s j) = 0 then 1 else 0 := by
        apply sum_congr rfl
        intro j _
        rw [← card_filter]
        by_cases hj : w j (s j) = 0
        · have hset : univ.filter (fun u => w j u = 0) = {s j} := by
            ext u
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro hu
              exact (hz j (s j) u hj hu).symm
            · rintro rfl
              exact hj
          rw [hset]
          simp [hj]
        · have hne (u) : w j u ≠ 0 := by
            intro hu
            exact hj (Nat.eq_zero_of_le_zero ((hmin j u).trans (by simp [hu])))
          simp [hj, hne]
      _ = (univ.filter fun j => w j (s j) = 0).card := by
        rw [card_filter]
  · have hpoint (j : Fin m) :
        (if w j (s j) = 0 then 2 else w j (s j)) ≤
          w j t + if w j t = 0 then 2 else 0 := by
      by_cases hj : w j (s j) = 0
      · by_cases hjt : w j t = 0
        · simp [hj, hjt]
        · have hpos : 0 < w j t := Nat.pos_of_ne_zero hjt
          have heven : Even (w j t) := (he j t).mp (by simp [hj])
          obtain ⟨q, hq⟩ := heven
          simp only [hj, hjt, if_true, if_false, add_zero]
          omega
      · simp only [hj, if_false]
        exact (hmin j t).trans (Nat.le_add_right _ _)
    calc
      (∑ j, if w j (s j) = 0 then 2 else w j (s j)) ≤
          ∑ j, (w j t + if w j t = 0 then 2 else 0) :=
        sum_le_sum fun j _ => hpoint j
      _ = (∑ j, w j t) + 2 * r := by
        rw [sum_add_distrib]
        congr 1
        simp only [r, omissions, card_filter, mul_sum]
        apply sum_congr rfl
        intro j _
        split <;> simp
      _ ≤ B + 2 * r := Nat.add_le_add_right (hb t) _

/-- Take the minimum on each path. Keep the individual cap counts, even on
parallel edges. The parity test can then distinguish single and double uses. -/
theorem port_counts_of_steps {rows budget : ℕ} (hL : ∀ i, 1 ≤ L i) (hR : ∀ p, p.1 ≠ (R p).1)
    (w : Fin rows → ∀ i, Fin (L i) → ℕ) (b : Fin rows → I × Bool → ℕ)
    (hw : ∀ i t, (∑ j, w j i t) ≤ budget)
    (cut : ∀ j (g : VarCity L → Bool), PathSubtour.Nonconstant g →
      let m := (∑ i, ∑ t : Fin (L i), if g ⟨i,t.castSucc⟩ ≠ g ⟨i,t.succ⟩ then
        w j i t else 0) + ∑ p, if g (varTip L p) ≠ g (varTip L (R p)) then b j p else 0
      2 ≤ m ∧ Even m) :
    ∃ a : Fin rows → I → ℕ,
      (∀ i, ∃ t, L i * t ≤ (univ.filter fun j => a j i = 0).card ∧
        (∑ j, if a j i = 0 then 2 else a j i) ≤ budget + 2 * t) ∧
      (∀ j p, Even (a j p.1 + b j p + b j (R.symm p))) ∧
      (∀ j (g : I × Bool → Bool),
        (∀ i, 0 < a j i → g (i, false) = g (i, true)) →
        (∀ p, 0 < b j p → g p = g (R p)) → ∀ p q, g p = g q) := by
  have hpair (j) : ∀ i s t, s ≠ t →
      2 ≤ w j i s + w j i t ∧ Even (w j i s + w j i t) := by
    apply path_intervals (w j)
    rintro g ⟨i,t,ht⟩ he
    let c := fun u : VarCity L => g u.1 u.2
    have htip (p : I × Bool) : c (varTip L p) = false := by
      rcases p with ⟨e,y⟩
      cases y
      · exact (he e).1
      exact (he e).2
    have h := cut j c ⟨⟨i,t.castSucc⟩, ⟨i,t.succ⟩, ht⟩
    simp only [htip, ne_eq, not_true_eq_false, if_false, sum_const_zero, add_zero] at h
    exact h
  have hmin (j i) : ∃ s, ∀ t, w j i s ≤ w j i t := by
    obtain ⟨s, _, hs⟩ := exists_min_image univ (w j i) ⟨⟨0, hL i⟩, mem_univ _⟩
    exact ⟨s, fun t => hs t (mem_univ _)⟩
  choose s hsmall using hmin
  have hp (j) := port_conditions hR (w j) (b j) (s j) (cut j)
  refine ⟨fun j i => w j i (s j i), ?_, fun j => (hp j).1, fun j => (hp j).2⟩
  intro i
  apply path_budget (hL i) (fun j => w j i) (fun j => s j i) (fun j => hsmall j i)
  · intro j t
    by_cases he : s j i = t
    · rw [he]
    exact Nat.even_add.mp (hpair j i _ _ he).2
  · intro j t u ht hu
    by_contra hne
    have h := (hpair j i t u hne).1
    omega
  exact hw i

/-- A packing at an arbitrary integer budget gives minimum rail counts and cap counts. -/
theorem port_counts_of_packing {rows q : ℕ} (hL : ∀ i, 1 ≤ L i)
    (hR : ∀ p, p.1 ≠ (R p).1)
    {r : VarCity L} {x : VarCity L → VarCity L → ℝ} (hx : SubtourFeasible x)
    (hv : VarValue r R x) (hw : WalkPacking x rows (2 * q)) :
    ∃ (a : Fin rows → I → ℕ) (b : Fin rows → I × Bool → ℕ),
      (∀ i, ∃ t, L i * t ≤ (univ.filter fun j => a j i = 0).card ∧
        (∑ j, if a j i = 0 then 2 else a j i) ≤ 2 * q + 2 * t) ∧
      (∀ p, (∑ j, b j p) ≤ q) ∧
      (∀ j p, Even (a j p.1 + b j p + b j (R.symm p))) ∧
      (∀ j (g : I × Bool → Bool),
        (∀ i, 0 < a j i → g (i, false) = g (i, true)) →
        (∀ p, 0 < b j p → g p = g (R p)) → ∀ p s, g p = g s) := by
  let E := (Σ i, Fin (L i)) ⊕ (I × Bool)
  let ends : E → VarCity L × VarCity L := Sum.elim
    (fun e => (⟨e.1,e.2.castSucc⟩, ⟨e.1,e.2.succ⟩))
    (fun p => (varTip L p, varTip L (R p)))
  let B : E → ℕ := Sum.elim (fun _ => 2 * q) (fun _ => q)
  have hne (e : E) : (ends e).1 ≠ (ends e).2 := by
    rcases e with ⟨i,t⟩ | p
    · intro h
      have he := congrArg (fun v : VarCity L => v.2.val) h
      simp [ends] at he
    exact fun h => hR p (congrArg Sigma.fst h)
  have hcost (c : VarCity L → VarCity L → ℝ) (hs : ∀ u v, c u v = c v u) :
      2 * q * objective c x = ∑ e, (B e : ℝ) * c (ends e).1 (ends e).2 := by
    rw [hv c hs, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [B, ends, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul, Nat.cast_ofNat,
      varRails, line_ofFn, portSum, portCity_varRails, ← mul_sum]
    ring
  obtain ⟨a,hb,hc⟩ := (walk_budget_iff_edge_loads (m := rows) hx ends hne B hcost).mp hw
  let w := fun j i (t : Fin (L i)) => a j (.inl ⟨i,t⟩)
  let b := fun j p => a j (.inr p)
  have cut (j) (g : VarCity L → Bool) (hg : PathSubtour.Nonconstant g) :
      let m := (∑ i, ∑ t : Fin (L i), if g ⟨i,t.castSucc⟩ ≠ g ⟨i,t.succ⟩ then
        w j i t else 0) + ∑ p, if g (varTip L p) ≠ g (varTip L (R p)) then b j p else 0
      2 ≤ m ∧ Even m := by
    have h := hc j g hg
    simp only [E, Fintype.sum_sum_type, Fintype.sum_sigma, ends, Sum.elim_inl,
      Sum.elim_inr] at h
    exact h
  obtain ⟨d,hd,he,hconn⟩ := port_counts_of_steps (budget := 2 * q) hL hR w b
    (fun i t => hb (.inl ⟨i,t⟩)) cut
  exact ⟨d,b,hd,fun p => hb (.inr p),he,hconn⟩

/-- The test permits short paths, different lengths and caps of even order. -/
theorem walk_budget_iff_ports (hL : ∀ i, 1 ≤ L i)
    (hR : ∀ p, p.1 ≠ (R p).1)
    {r : VarCity L} {x : VarCity L → VarCity L → ℝ} (hx : SubtourFeasible x)
    (hv : VarValue r R x) : WalkBudget x k ↔ PortBudget L R k := by
  constructor
  · intro hw
    have h := port_counts_of_packing hL hR hx hv ((walk_budget_scale x k).mp hw)
    rw [show 2 * (2 * k) = 4 * k by omega] at h
    exact h
  intro h
  have hlen (i) : 2 ≤ (varRails L i).length := by
    rw [varRails_length]
    exact Nat.succ_le_succ (hL i)
  apply PortBudget.expand _ (varRails_cover L) hlen hx hv
  simpa only [varRails_length, Nat.add_sub_cancel] using h

#print axioms port_counts_of_packing
#print axioms walk_budget_iff_ports

end RailBridge.Subdivision
