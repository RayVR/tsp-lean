import RailCutTest
import RailWalkBudget
import OpenShore
import PetersenMarked
import DoubledPaths

/-!
# Edge copies on the Petersen rails

Each step has two copies. Each cap side has one copy.
The cut test allows arbitrary natural multiplicities in one walk.
-/

namespace Petersen.Repair

open Finset FractionalCuts RailBridge RailMixture Subdivision CutParityLaw

abbrev Node (n : ℕ) := Subdivision.City Edge n
abbrev Copy (n : ℕ) := (Edge × Fin n × Bool) ⊕ Port

noncomputable def graph (n : ℕ) : Copy n → Node n × Node n
  | .inl (i,s,_) => ((i,s.castSucc),(i,s.succ))
  | .inr p => (tip n p, tip n (rotor p))

variable {n : ℕ}

private theorem graph_eq : graph n = Doubled.graph rotor n := by
  funext e
  rcases e with ⟨i,t,b⟩ | p <;> rfl

theorem loopless (e : Copy n) : (graph n e).1 ≠ (graph n e).2 := by
  rw [graph_eq]
  exact Doubled.loopless rotor_ne e

theorem quartic (hn : 1 ≤ n) : Paired.Quartic (graph n) := by
  rw [graph_eq]
  exact Doubled.quartic hn rotor_ne rotor_four

def step (w : Copy n → ℕ) (i : Edge) (s : Fin n) : ℕ :=
  w (.inl (i,s,true)) + w (.inl (i,s,false))

def Full (w : Copy n → ℕ) : Prop :=
  ∀ f, PathSubtour.Nonconstant f →
    2 ≤ crossing (graph n) w f ∧ Even (crossing (graph n) w f)

theorem crossing_eq (w : Copy n → ℕ) (z : Node n → Bool) :
    crossing (graph n) w z =
      (∑ i, ∑ s : Fin n,
        if z (i,s.castSucc) ≠ z (i,s.succ) then step w i s else 0) +
      ∑ p, if z (tip n p) ≠ z (tip n (rotor p)) then w (.inr p) else 0 := by
  rw [graph_eq]
  exact Doubled.crossing_eq (R := rotor) w z

theorem Full.cuts {w : Copy n → ℕ} (h : Full w) : RailCuts rotor (step w) := by
  apply rail_cuts_of_cut_test rotor rotor_ne rotor_three
  intro g hg hcap
  have hh := h g hg
  have h0 (p : Port) :
      (if g (tip n p) ≠ g (tip n (rotor p)) then w (.inr p) else 0) = 0 :=
    if_neg (not_not.mpr (hcap p))
  simpa only [crossing_eq, h0, sum_const_zero, add_zero] using hh

/-- A walk with a gap has four or more crossings of the rail cut. -/
theorem Full.omission {w : Copy n → ℕ} (h : Full w) (i : Edge) :
    2 + 2 * (if ∃ s, step w i s = 0 then 1 else 0) ≤
      crossing (graph n) w (fun u => decide (u.1 = i)) := by
  split
  next h0 =>
    obtain ⟨s, hs⟩ := h0
    let A := fun u : Node n => decide (u.1 = i ∧ u.2.val ≤ s.val)
    let B := fun u : Node n => decide (u.1 = i ∧ s.val < u.2.val)
    let D := fun u : Node n => decide (u.1 = i)
    have ha := (h A ⟨(i,0),(i,Fin.last n),by simp [A,s.isLt]⟩).1
    have hb := (h B ⟨(i,0),(i,Fin.last n),by simp [B,s.isLt]⟩).1
    have hsplit : crossing (graph n) w A + crossing (graph n) w B =
        crossing (graph n) w D := by
      unfold crossing
      rw [← sum_add_distrib]
      apply sum_congr rfl
      rintro (⟨j,t,b⟩|p) _
      · by_cases hji : j = i
        · subst j
          by_cases ht : t = s
          · subst t
            have hz : w (.inl (i,s,b)) = 0 := by
              unfold step at hs
              cases b <;> omega
            simp [hz]
          · have ht' : t.val ≠ s.val := fun h' => ht (Fin.ext h')
            rcases lt_or_gt_of_ne ht' with hl|hl
            · simp [A,B,D,graph,show t.val ≤ s.val by omega, show t.val + 1 ≤ s.val by omega,
                show ¬s.val < t.val by omega, show ¬s.val < t.val + 1 by omega]
            · simp [A,B,D,graph,hl,show ¬t.val ≤ s.val by omega,show ¬t.val + 1 ≤ s.val by omega,
                show s.val < t.val + 1 by omega]
        · simp [A,B,D,graph,hji]
      · have hn := rotor_ne p
        by_cases hp : p.1 = i
        · have hq : (rotor p).1 ≠ i := fun he => hn (hp.trans he.symm)
          simp [A,B,D,graph,Subdivision.tip,hp,hq,-rotor_apply]
          split <;> simp [s.isLt]
        · by_cases hq : (rotor p).1 = i
          · simp [A,B,D,graph,Subdivision.tip,hp,hq,-rotor_apply]
            split <;> simp [s.isLt]
          · simp [A,B,D,graph,Subdivision.tip,hp,hq,-rotor_apply]
    rw [← hsplit]
    omega
  next =>
    simpa using (h (fun u => decide (u.1 = i))
      ⟨(i,0),((rotor (i,false)).1,0),by simp only [decide_true,ne_eq,decide_eq_true_iff,
        (rotor_ne (i,false)).symm, not_false_eq_true,decide_false,Bool.true_eq_false]⟩).1

theorem rail_crossing (w : Copy n → ℕ) (i : Edge) :
    crossing (graph n) w (fun u => decide (u.1 = i)) =
      ∑ p ∈ LineCore.incident rotor i, w (.inr p) := by
  rw [crossing_eq]
  simp only [ne_eq, not_true_eq_false, if_false, sum_const_zero, zero_add,
    LineCore.incident, sum_filter]
  apply sum_congr rfl
  intro p _
  have hn := rotor_ne p
  by_cases hp : p.1 = i
  · have hq : (rotor p).1 ≠ i := fun he => hn (hp.trans he.symm)
    simp only [Subdivision.tip, hp, hq, decide_true, decide_false, Bool.true_eq_false, or_false,
      if_true, if_false, not_false_eq_true]
  · by_cases hq : (rotor p).1 = i <;>
      simp only [Subdivision.tip, hp, hq, decide_true, decide_false, Bool.false_eq_true, false_or,
        if_true, if_false, not_true_eq_false, not_false_eq_true]

end Petersen.Repair
