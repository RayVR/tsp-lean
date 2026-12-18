import HalfCuts
import FactorGadget
import FactorParity
import TourMoments

/-!
# A blossom inequality from half cuts

One cut row for each defect pair gives the blossom lower bound.
-/

namespace FactorGadget
open Finset FractionalCuts CutObjectives
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem defect_ne (S : Finset (V × Option V)) {e : V × V}
    (he : e ∈ defects S) : e.1 ≠ e.2 := by
  intro h
  simp [defects, h] at he

omit [Fintype V] in
private theorem inside_pair {u v a b : V} (huv : u ≠ v) (hab : a ≠ b) :
    HalfCuts.inside {u,v} a b = 1 ↔
      (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  unfold HalfCuts.inside
  by_cases hau : a = u <;> by_cases hav : a = v <;>
    by_cases hbu : b = u <;> by_cases hbv : b = v <;> simp_all [eq_comm]

private theorem inside_defects (S : Finset (V × Option V))
    {a b : V} (hab : a ≠ b) :
    (∑ e ∈ defects S, HalfCuts.inside {e.1,e.2} a b) =
      if decide ((port a b ∈ S) ≠ (port b a ∈ S)) then 1 else 0 := by
  have h (e : V × V) (he : e ∈ defects S) :
      HalfCuts.inside {e.1,e.2} a b =
        (if e = (a,b) then 1 else 0) + (if e = (b,a) then 1 else 0) := by
    by_cases hx : e = (a,b)
    · subst e
      simp [HalfCuts.inside,hab]
    by_cases hy : e = (b,a)
    · subst e
      simp [HalfCuts.inside,hab.symm]
    have hi : HalfCuts.inside {e.1,e.2} a b ≠ 1 := by
      rw [Ne, inside_pair (defect_ne S he) hab]
      exact fun h => h.elim (fun h => hx (Prod.ext h.1 h.2)) (fun h => hy (Prod.ext h.1 h.2))
    rw [if_neg hx, if_neg hy]
    unfold HalfCuts.inside at *
    split <;> simp_all
  rw [sum_congr rfl h, sum_add_distrib]
  simp only [sum_ite_eq', defects, mem_filter, mem_univ, true_and, port]
  by_cases ha : (a,some b) ∈ S <;> by_cases hb : (b,some a) ∈ S <;> simp [ha,hb]

private theorem penalty_pairs (S : Finset (V × Option V)) (A : Finset V)
    {a b : V} (hab : a ≠ b) :
    HalfCuts.penalty
        ((defects S).toList.map fun e => {e.1,e.2})
        (fun v => if v ∈ A then 1 else 0) 0 a b =
      |delta A a b - delta S (port a b) (port b a)| := by
  have hins :
      ((((defects S).toList.map fun e => {e.1,e.2}).map
          fun T => HalfCuts.inside T a b).sum) =
        if decide ((port a b ∈ S) ≠ (port b a ∈ S)) then 1 else 0 := by
    rw [List.map_map]
    change (((defects S).toList.map
      (fun e => HalfCuts.inside {e.1,e.2} a b)).sum) = _
    rw [sum_map_toList]
    exact inside_defects S hab
  unfold HalfCuts.penalty HalfCuts.coeff
  rw [hins]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    by_cases hp : port a b ∈ S <;> by_cases hq : port b a ∈ S <;>
    simp [delta,ha,hb,hp,hq]

private theorem capacity_sum {x : V → V → ℝ} (hx : SubtourFeasible x)
    (S : Finset (V × Option V)) :
    (∑ a, ∑ b, (1 - x a b) * delta S (port a b) (port b a)) =
      2 * ∑ e ∈ defects S, (1 - x e.1 e.2) := by
  let g := fun a b => if (a,b) ∈ defects S then 1 - x a b else 0
  have hterm (a b : V) :
      (1 - x a b) * delta S (port a b) (port b a) = g a b + g b a := by
    by_cases hp : port a b ∈ S <;> by_cases hq : port b a ∈ S <;>
      simp only [port] at hp hq ⊢ <;>
      simp [g,defects,port,delta,hp,hq,hx.symm]
  simp_rw [hterm,Finset.sum_add_distrib]
  have hswap : (∑ a, ∑ b, g b a) = ∑ a, ∑ b, g a b := by rw [sum_comm]
  rw [hswap,← two_mul]
  congr 1
  rw [← Fintype.sum_prod_type (fun e : V × V => g e.1 e.2)]
  unfold g
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp

private theorem pair_large (hn : 4 ≤ Fintype.card V)
    (S : Finset (V × Option V)) {e : V × V} (he : e ∈ defects S) :
    HalfCuts.large {e.1,e.2} := by
  have hne := defect_ne S he
  constructor
  · simp [hne]
  · rw [card_compl]
    simp [hne]
    omega

private theorem slack_pairs {x : V → V → ℝ} (hx : SubtourFeasible x)
    (S : Finset (V × Option V)) :
    (((defects S).toList.map fun e => {e.1,e.2}).map
      (HalfCuts.slack x)).sum =
      ∑ e ∈ defects S, (1 - x e.1 e.2) := by
  rw [List.map_map]
  change (((defects S).toList.map
    (fun e => HalfCuts.slack x {e.1,e.2})).sum) = _
  rw [sum_map_toList]
  apply sum_congr rfl
  intro e he
  unfold HalfCuts.slack
  rw [TourMoments.cut_pair hx (defect_ne S he)]
  ring

/-- The half-cut relaxation satisfies each blossom inequality of the port gadget. -/
theorem half_blossom {x : V → V → ℝ}
    (hx : HalfCuts.Feasible x) (hn : 4 ≤ Fintype.card V)
    (S : Finset (V × Option V)) (ho : Odd (defects S).card)
    (A : Finset V) :
    2 ≤ ∑ a, ∑ b,
      ((1 - x a b) * delta S (port a b) (port b a) +
        x a b * |delta A a b - delta S (port a b) (port b a)|) := by
  let D := defects S
  let L : List (Finset V) := D.toList.map fun e => {e.1,e.2}
  let h : V → ℕ := fun a => if a ∈ A then 1 else 0
  have hlarge : ∀ T ∈ L, HalfCuts.large T := by
    intro T hT
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hT
    exact pair_large hn S (Finset.mem_toList.mp he)
  have hsumh : (∑ a, h a) = A.card := by
    change (∑ a : V, if a ∈ A then 1 else 0) = A.card
    rw [← card_filter]
    congr 1
    ext a
    simp
  have hpairs : (L.map fun T => T.card - 1).sum = D.card := by
    dsimp [L]
    rw [List.map_map]
    rw [sum_map_toList]
    calc
      _ = ∑ _ ∈ D, 1 := sum_congr rfl fun e he => by
        simp [Function.comp_def, defect_ne S he]
      _ = D.card := by simp
  have hrhs : HalfCuts.rhs L h 0 = 2 * A.card + D.card := by
    unfold HalfCuts.rhs
    rw [hsumh,hpairs]
    omega
  have hodd : Odd (HalfCuts.rhs L h 0) := by
    rcases ho with ⟨k,hk⟩
    refine ⟨A.card + k, ?_⟩
    rw [hrhs]
    dsimp [D] at hk ⊢
    omega
  have hmain := hx.2 L h 0 hlarge hodd
  have hslack : (L.map (HalfCuts.slack x)).sum =
      ∑ e ∈ defects S, (1 - x e.1 e.2) := by
    exact slack_pairs hx.1 S
  have hcap := capacity_sum hx.1 S
  have hpenalty (a b : V) :
      HalfCuts.penalty L h 0 a b =
        |delta A a b - delta S (port a b) (port b a)| ∨ a = b := by
    by_cases hab : a = b
    · exact Or.inr hab
    · exact Or.inl (by simpa [L,h] using penalty_pairs S A hab)
  have hpen :
      (∑ a, ∑ b, x a b *
        |delta A a b - delta S (port a b) (port b a)|) =
        2 * objective (HalfCuts.penalty L h 0) x := by
    unfold objective
    ring_nf
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rcases hpenalty a b with hp | hab
    · rw [hp]
      ring
    · subst b
      simp [hx.1.diag_zero]
  simp_rw [Finset.sum_add_distrib]
  calc
    2 ≤ 2 * ((L.map (HalfCuts.slack x)).sum +
        objective (HalfCuts.penalty L h 0) x) := by linarith
    _ = (∑ a, ∑ b, (1 - x a b) * delta S (port a b) (port b a)) +
        ∑ a, ∑ b, x a b *
          |delta A a b - delta S (port a b) (port b a)| := by
      rw [hslack,hcap,hpen]
      ring

#print axioms half_blossom

end
end FactorGadget
