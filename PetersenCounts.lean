import PetersenComplements
import RailOdd

/-!
# Edge counts on Petersen expansions

Each edge record must be a cap edge or a unit step.
-/

namespace Petersen

open Finset FractionalCuts CutObjectives RailBridge.Subdivision
open EvenComplements

noncomputable section

def directSteps {n : ℕ}
    (u v : RailBridge.Subdivision.City Edge n) : Steps Edge n :=
  fun i t ↦ if
    (u = (i, t.castSucc) ∧ v = (i, t.succ)) ∨
      (v = (i, t.castSucc) ∧ u = (i, t.succ)) then 1 else 0

private theorem directSteps_symm {n : ℕ}
    (u v : RailBridge.Subdivision.City Edge n) :
    directSteps u v = directSteps v u := by
  funext i t
  simp only [directSteps]
  by_cases h : (u = (i, t.castSucc) ∧ v = (i, t.succ)) ∨
      (v = (i, t.castSucc) ∧ u = (i, t.succ))
  · have h' : (v = (i, t.castSucc) ∧ u = (i, t.succ)) ∨
        (u = (i, t.castSucc) ∧ v = (i, t.succ)) := h.elim Or.inr Or.inl
    simp [h, h']
  · have h' : ¬ ((v = (i, t.castSucc) ∧ u = (i, t.succ)) ∨
        (u = (i, t.castSucc) ∧ v = (i, t.succ))) := by tauto
    simp [h, h']

private theorem directSteps_step {n : ℕ} (i : Edge) (t : Fin n) :
    directSteps (i, t.castSucc) (i, t.succ) = oneStep i t := by
  funext q s
  by_cases hqi : q = i
  · subst q
    by_cases hst : s = t
    · subst s
      simp [directSteps, oneStep]
    · simp only [directSteps, oneStep, Prod.mk.injEq, true_and]
      have hcross : ¬ (t.succ = s.castSucc ∧ t.castSucc = s.succ) := by
        rintro ⟨h1, h2⟩
        have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        simp at hv1 hv2
        omega
      simp [hst, Ne.symm hst, hcross]
  · have hiq : i ≠ q := Ne.symm hqi
    simp [directSteps, oneStep, hqi, hiq]

private theorem directSteps_cap {n : ℕ} (p : Port) :
    directSteps (tip n p) (tip n (rotor p)) = 0 := by
  funext i t
  by_cases h :
      (tip n p = (i, t.castSucc) ∧ tip n (rotor p) = (i, t.succ)) ∨
        (tip n (rotor p) = (i, t.castSucc) ∧ tip n p = (i, t.succ))
  · exfalso
    rcases h with h | h
    · exact rotor_ne p (congrArg Prod.fst h.1 |>.trans (congrArg Prod.fst h.2).symm)
    · exact rotor_ne p (congrArg Prod.fst h.2 |>.trans (congrArg Prod.fst h.1).symm)
  · change (if
        (tip n p = (i, t.castSucc) ∧ tip n (rotor p) = (i, t.succ)) ∨
          (tip n (rotor p) = (i, t.castSucc) ∧ tip n p = (i, t.succ))
        then 1 else 0) = 0
    rw [if_neg h]

private theorem directSteps_edgeInd {n : ℕ}
    (u v : RailBridge.Subdivision.City Edge n) (i : Edge) (t : Fin n) :
    ((directSteps u v i t).val : ℝ) =
      edgeInd (i, t.castSucc) (i, t.succ) u v := by
  have hne : (i, t.castSucc) ≠ (i, t.succ) := by
    intro h
    have := congrArg (fun x ↦ x.2.val) h
    simp at this
  by_cases h1 : u = (i, t.castSucc) ∧ v = (i, t.succ)
  · rcases h1 with ⟨rfl, rfl⟩
    simp [directSteps, edgeInd, hne, Ne.symm hne, ZMod.val_one]
  · by_cases h2 : v = (i, t.castSucc) ∧ u = (i, t.succ)
    · rcases h2 with ⟨rfl, rfl⟩
      simp [directSteps, edgeInd, hne, Ne.symm hne, ZMod.val_one]
    · have h2' : ¬ (u = (i, t.succ) ∧ v = (i, t.castSucc)) := by
        rintro ⟨hu, hv⟩
        exact h2 ⟨hv, hu⟩
      simp [directSteps, edgeInd, h1, h2, h2']

open Classical in
def unsupported {n : ℕ}
    (u v : RailBridge.Subdivision.City Edge n) : ℝ :=
  if Route rotor u v (directSteps u v) then 0 else 1

private theorem unsupported_symm {n : ℕ}
    (u v : RailBridge.Subdivision.City Edge n) :
    unsupported u v = unsupported v u := by
  classical
  unfold unsupported
  by_cases h : Route rotor u v (directSteps u v)
  · have h' : Route rotor v u (directSteps v u) := by
      rw [directSteps_symm]
      exact h.symm
    simp [h, h']
  · have h' : ¬ Route rotor v u (directSteps v u) := by
      intro h'
      apply h
      rw [directSteps_symm]
      exact h'.symm
    simp [h, h']

private theorem unsupported_nonneg {n : ℕ}
    (u v : RailBridge.Subdivision.City Edge n) : 0 ≤ unsupported u v := by
  classical
  unfold unsupported
  split <;> norm_num

private def directCount {E : Type} [Fintype E] {n : ℕ}
    (ends : E → RailBridge.Subdivision.City Edge n ×
      RailBridge.Subdivision.City Edge n) (i : Edge) (t : Fin n) : ℕ :=
  ∑ e, (directSteps (ends e).1 (ends e).2 i t).val

theorem no_even_value_complements {E : Type}
    [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ}
    (hn : 4 ≤ n) (r : RailBridge.Subdivision.City Edge n)
    (x : RailBridge.Subdivision.City Edge n →
      RailBridge.Subdivision.City Edge n → ℝ)
    (hv : Value r rotor x)
    (ends : E → RailBridge.Subdivision.City Edge n ×
      RailBridge.Subdivision.City Edge n)
    (hdouble : ∀ a b, ∑ e, edgeInd (ends e).1 (ends e).2 a b = 2 * x a b)
    (color : E → Fin 3)
    (hne : ∀ i, Nonempty (Complement color i))
    (hloop : ∀ i (e : Complement color i), (ends e.1).1 ≠ (ends e.1).2)
    (heven : ∀ i v, Even
      (univ.filter fun e : Complement color i ↦
        Incident (fun q : Complement color i ↦ ends q.1) e v).card)
    (hconnected : ∀ i (f : RailBridge.Subdivision.City Edge n → Bool),
      (∃ u v, f u ≠ f v) →
      ∃ e : Complement color i, f (ends e.1).1 ≠ f (ends e.1).2) : False := by
  have hbad : objective unsupported x ≤ 0 := by
    have hcap : ∀ p, unsupported (tip n p) (tip n (rotor p)) = 0 := by
      intro p
      rw [unsupported, directSteps_cap]
      rw [if_pos (route_cap rotor p)]
    have hedge : ∀ i (t : Fin n),
        unsupported (i, t.castSucc) (i, t.succ) ≤ (0 : ℝ) := by
      intro i t
      rw [unsupported, directSteps_step]
      simp [route_step]
    have h := Value.le hv (fun _ ↦ 0) unsupported unsupported_symm hcap hedge
    simpa using h
  have hsum : (∑ e, unsupported (ends e).1 (ends e).2) = 0 := by
    have hid := record_cost_identity ends x hdouble unsupported unsupported_symm
    have hnonneg : 0 ≤ ∑ e, unsupported (ends e).1 (ends e).2 :=
      sum_nonneg fun e _ ↦ unsupported_nonneg _ _
    rw [hid] at hnonneg ⊢
    linarith
  have hp (e : E) : Route rotor (ends e).1 (ends e).2
      (directSteps (ends e).1 (ends e).2) := by
    have hz : unsupported (ends e).1 (ends e).2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun e _ ↦ unsupported_nonneg (ends e).1 (ends e).2).mp
        hsum e (mem_univ e)
    classical
    unfold unsupported at hz
    by_cases h : Route rotor (ends e).1 (ends e).2
      (directSteps (ends e).1 (ends e).2)
    · exact h
    · simp [h] at hz
  have hload (i : Edge) (t : Fin n) :
      directCount ends i t ≤ 2 := by
    have hid := record_cost_identity ends x hdouble
      (edgeInd (i, t.castSucc) (i, t.succ))
      (fun u v ↦ FractionalCuts.edgeInd_symm _ _ u v)
    have hxobj : objective (edgeInd (i, t.castSucc) (i, t.succ)) x ≤ 1 := by
      obtain ⟨y, hy, hval⟩ := uniform_rail_point (by omega) r rotor rotor_ne rotor_four
      have heval := (hv _ (edgeInd_symm (i, t.castSucc) (i, t.succ))).trans
        (hval _ (edgeInd_symm _ _)).symm
      rw [heval, objective_edge_value hy.symm]
      apply HalfCuts.subtour_edge_le_one (rail_card r (by omega)) hy
      intro h
      have := congrArg (fun x => x.2.val) h
      simp at this
    unfold directCount
    have hcast : ((∑ e, (directSteps (ends e).1 (ends e).2 i t).val : ℕ) : ℝ) =
        ∑ e, edgeInd (i, t.castSucc) (i, t.succ) (ends e).1 (ends e).2 := by
      push_cast
      apply sum_congr rfl
      intro e _
      exact directSteps_edgeInd _ _ i t
    have hreal : ((∑ e, (directSteps (ends e).1 (ends e).2 i t).val : ℕ) : ℝ) ≤ 2 := by
      rw [hcast, hid]
      linarith
    exact_mod_cast hreal
  exact no_even_routed_complements hn ends
    (fun e ↦ directSteps (ends e).1 (ends e).2) hp hload color hne hloop heven hconnected

#print axioms no_even_value_complements

end
end Petersen
