import SubdivisionPoint
import OpenShore
import PairFold
import RegularGraphPoint

/-!
# A quartic graph with two copies of each path step

Each cap arc still has one copy. The incident pair at each port
determines the parity on all steps of the path.
-/

namespace RailBridge.Subdivision.Doubled

open Finset FractionalCuts RailMixture CutParityLaw

abbrev Copy (I : Type) (n : ℕ) := (I × Fin n × Bool) ⊕ (I × Bool)

variable {I : Type} {n : ℕ} {R : Equiv.Perm (I × Bool)}

noncomputable def graph (R : Equiv.Perm (I × Bool)) (n : ℕ) : Copy I n → City I n × City I n
  | .inl (i,s,_) => ((i,s.castSucc),(i,s.succ))
  | .inr p => (tip n p, tip n (R p))

theorem loopless (hR : ∀ p, p.1 ≠ (R p).1) (e : Copy I n) :
    (graph R n e).1 ≠ (graph R n e).2 := by
  rcases e with ⟨i,s,b⟩|p
  · intro he
    have hh : s.castSucc = s.succ := congrArg (fun v : City I n => v.2) he
    simp [Fin.ext_iff] at hh
  exact fun he => hR p (congrArg (fun v : City I n => v.1) he)

def step (w : Copy I n → ℕ) (i : I) (s : Fin n) : ℕ :=
  w (.inl (i,s,true)) + w (.inl (i,s,false))

variable [Fintype I]

theorem crossing_eq (w : Copy I n → ℕ) (z : City I n → Bool) :
    crossing (graph R n) w z =
      (∑ i, ∑ s : Fin n,
        if z (i,s.castSucc) ≠ z (i,s.succ) then step w i s else 0) +
      ∑ p, if z (tip n p) ≠ z (tip n (R p)) then w (.inr p) else 0 := by
  rw [crossing, Fintype.sum_sum_type, Fintype.sum_prod_type]
  apply congrArg (· + ∑ p, if z (tip n p) ≠ z (tip n (R p)) then w (.inr p) else 0)
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_bool]
  simp only [graph,step]
  split <;> simp

/-- The number of copies on a cut equals twice the subtour cut weight. -/
theorem quartic [DecidableEq I] [Nonempty I] (hn : 1 ≤ n) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card) :
    Paired.Quartic (graph R n) := by
  let r : City I n := (Classical.arbitrary I,0)
  obtain ⟨x,hx,hv⟩ := uniform_rail_point hn r R hR h4
  have hcut (S : Finset (City I n)) :
      cutWeight x S = 2 / 4 * (boundary (graph R n) (fun u => decide (u ∈ S)) : ℝ) := by
    rw [show (2 : ℝ)/4 = 2 / ((4 : ℕ) : ℝ) by norm_num, ← graphPoint_cut,
      ← CutObjectives.objective_delta hx.symm,
      ← CutObjectives.objective_delta (graphPoint_symm _ _),
      hv _ (CutObjectives.delta_symm _), graphPoint_cost _ _ _ (CutObjectives.delta_symm _),
      Fintype.sum_sum_type]
    simp only [portSum, portCity_rails, rails, line_ofFn, Fintype.sum_prod_type,
      Fintype.sum_bool, graph, Nat.cast_ofNat, sum_add_distrib]
    ring
  constructor
  · intro v
    have hv' := hcut {v}
    rw [show cutWeight x {v} = 2 from hx.degree_two _] at hv'
    have he : (boundary (graph R n) (fun i => decide (i ∈ ({v} : Finset _))) : ℝ) = 4 := by
      linarith
    have hc : boundary (graph R n) (fun i => decide (i ∈ ({v} : Finset _))) = 4 := by
      exact_mod_cast he
    simpa only [Paired.star, boundary, jump, mem_singleton, card_filter, ite_not] using hc
  · intro z hz
    let S := univ.filter fun i => z i = true
    have hS (i : City I n) : decide (i ∈ S) = z i := by simp [S]
    obtain ⟨u,v,huv⟩ := hz
    have h₁ : S.Nonempty := by
      cases hu : z u
      · exact ⟨v,by simp [S]; cases hv' : z v <;> simp_all only [ne_eq, not_true_eq_false]⟩
      · exact ⟨u,by simp [S,hu]⟩
    have h₂ : S ≠ univ := by
      intro h
      apply huv
      rw [← hS u, ← hS v, h]
      simp
    have hh := hx.subtour S h₁ h₂
    rw [hcut, show (fun i => decide (i ∈ S)) = z from funext hS] at hh
    have : (4 : ℝ) ≤ (boundary (graph R n) z : ℝ) := by linarith
    exact_mod_cast this

#print axioms quartic

end RailBridge.Subdivision.Doubled
