import RailPatch
import GraphBoundary
import RailPatternMass

/-!
# A necessary bound on the mass of the rail partition

Each edge between the two rails costs one. No condition restricts the
number of copies or the shape of a local graph.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

variable {W : Bool → Type} (a : ∀ r, Bool → W r)
    {X E F : Type} [Fintype E] [Fintype F]

private theorem corner_sum : ∀ t : Fin 7,
    (∑ i, split t i) = if t = 0 ∨ t = 1 ∨ t = 6 then 0 else 1 := by
  intro t
  fin_cases t <;> simp +decide [split, corner, arity, Fin.sum_univ_succ]

private theorem cut_parity {t : Fin 7}
    {e : E → (Σ r, W r) × (Σ r, W r)} (ha : Attached e (contacts a t)) :
    (boundary e Sigma.fst : ZMod 2) + (∑ i, split t i) = 0 := by
  let f : (Σ r, W r) → ZMod 2 := fun v => if v.1 then 1 else 0
  have hj (u v : Bool) : (jump u v : ZMod 2) =
      (if u then 1 else 0) + (if v then 1 else 0) := by
    cases u <;> cases v <;> decide
  simp only [boundary, Nat.cast_sum, hj]
  exact ha.1 f

private theorem cross_pos {t : Fin 7}
    {e : E → (Σ r, W r) × (Σ r, W r)} {d : F → X × X} {b : Fin (arity t) → X}
    (ha : Attached e (contacts a t)) (hd : Attached d b)
    (hc : Connected (edges e (contacts a t) d b) univ)
    (h : t = 0 ∨ t = 1 ∨ (t = 6 ∧ Obstructs d b (split t))) :
    0 < boundary e Sigma.fst := by
  by_contra! he
  have hh (x : E) : (e x).1.1 = (e x).2.1 := by
    have hle : jump (e x).1.1 (e x).2.1 ≤ boundary e Sigma.fst :=
      single_le_sum (f := fun j => jump (e j).1.1 (e j).2.1)
        (fun _ _ => Nat.zero_le _) (mem_univ x)
    by_contra hn
    simp [jump, hn] at hle
    omega
  rcases h with rfl|rfl|⟨rfl,hb⟩
  · have h0 := ha.2 (fun v => if v.1 then 1 else 0)
      (fun x => by simp only [hh]) (by change ∀ i : Fin 2, _; intro i; fin_cases i <;> rfl)
      ⟨true,a true false⟩
    exact one_ne_zero (α := ZMod 2) h0
  · have h0 := ha.2 (fun v => if v.1 then 0 else 1)
      (fun x => by simp only [hh]) (by change ∀ i : Fin 2, _; intro i; fin_cases i <;> rfl)
      ⟨false,a false false⟩
    exact one_ne_zero (α := ZMod 2) h0
  · apply (connected_iff (arity_pos 6) ha hd).mp hc _ _ hb
    refine ⟨?_, ?_, (fun v => if v.1 then 1 else 0), fun x => ?_, fun _ => rfl⟩
    · intro i hi
      rw [show i = (0 : Fin 4) from Fin.ext hi]
      rfl
    · exact fun h0 => one_ne_zero (α := ZMod 2) (congrFun h0 (2 : Fin 4))
    · simp only [hh]

theorem crossing_charge {t : Fin 7}
    {e : E → (Σ r, W r) × (Σ r, W r)} {d : F → X × X} {b : Fin (arity t) → X}
    (ha : Attached e (contacts a t)) (hd : Attached d b)
    (hc : Connected (edges e (contacts a t) d b) univ)
    (bad : Bool) (hb : bad = true → Obstructs d b (split t)) :
    (if t = 6 then 0 else if t = 0 ∨ t = 1 then 2 else 1) +
      (if t = 6 ∧ bad then 2 else 0) ≤ boundary e Sigma.fst := by
  have hp := cut_parity a ha
  rw [corner_sum] at hp
  have hx := cross_pos a ha hd hc
  by_cases h : t = 0 ∨ t = 1 ∨ t = 6
  · rw [if_pos h, add_zero] at hp
    have hh := (ZMod.natCast_zmod_eq_zero_iff_dvd (boundary e Sigma.fst) 2).mp hp
    by_cases hz : t = 0 ∨ t = 1 ∨ (t = 6 ∧ bad = true)
    · have hi := hx (by tauto)
      split_ifs <;> omega
    · have ht : t = 6 := by tauto
      have ht' : ¬ (t = 6 ∧ bad = true) := by tauto
      rw [if_pos ht, if_neg ht']
      exact Nat.zero_le _
  rw [if_neg h] at hp
  have ht : 0 < boundary e Sigma.fst := by
    apply Nat.pos_of_ne_zero
    intro he0
    simp [he0] at hp
  split_ifs <;> omega

#print axioms crossing_charge

end
end RailBridge.Join.TwoRails
