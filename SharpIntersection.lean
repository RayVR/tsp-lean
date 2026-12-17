import JointStrength
import SharpPaths
import SharpCliqueTrees

/-!
# Sharp cost factor for the intersection

The lower bounds use ordinary metrics with a positive price on
each edge. The upper bound also permits zero prices.
-/

namespace FractionalCuts
noncomputable section

/-- A cost factor must work on each metric and each subtour optimum. -/
def jointFactors (k : ℕ) : Set ℝ :=
  {r | ∀ {V : Type} [Fintype V] [DecidableEq V] (c x : V → V → ℝ),
    (∀ v, c v v = 0) → (∀ a b, a ≠ b → 0 < c a b) →
    (∀ a b, c a b = c b a) → (∀ a b d, c a d ≤ c a b + c b d) →
    IsLPOptimum c x → ∃ y, JointFeasible k y ∧ objective c y ≤ r * objective c x}

/-- Clique chains and regular paths give the two lower bounds. -/
theorem joint_sharp {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    IsLeast (jointFactors k) (1 + max (1/7) (1/(k : ℝ))) := by
  constructor
  · intro V _ _ c x _ _ cs ct hx
    obtain ⟨y,hy,hcost⟩ := joint_metric hk hx.1
    exact ⟨y,hy,hcost c cs ct⟩
  · intro r hr
    rw [← max_add_add_left, max_le_iff]
    constructor
    · apply le_of_not_gt
      intro hlt
      obtain ⟨h,_,hx,hbound⟩ := CliqueChain.cliques_approach (r := r) (by linarith)
      obtain ⟨h0,hp,hs,ht⟩ := CliqueChain.price_metric h
      obtain ⟨y,hy,hcost⟩ := hr _ _ h0 hp hs ht hx
      exact not_lt_of_ge hcost (hbound y hy.1)
    · apply le_of_not_gt
      intro hlt
      obtain ⟨p,hp,hx,hbound⟩ := RegularPaths.paths_approach hk ho hlt
      obtain ⟨h0,hpos,hs,ht⟩ := RegularPaths.price_metric (k := k) hp
      obtain ⟨y,hy,hcost⟩ := hr _ _ h0 hpos hs ht hx
      exact not_lt_of_ge hcost (hbound y hy.2.1)

theorem all_paths_sharp : IsLeast (jointFactors 3) (4/3) := by
  have h := joint_sharp (k := 3) le_rfl (by decide)
  norm_num at h
  exact h

theorem five_paths_sharp : IsLeast (jointFactors 5) (6/5) := by
  have h := joint_sharp (k := 5) (by decide) (by decide)
  norm_num at h
  exact h

theorem seven_paths_sharp : IsLeast (jointFactors 7) (8/7) := by
  have h := joint_sharp (k := 7) (by decide) (by decide)
  norm_num at h
  exact h

#print axioms joint_sharp
#print axioms all_paths_sharp
#print axioms five_paths_sharp
#print axioms seven_paths_sharp
end
end FractionalCuts
