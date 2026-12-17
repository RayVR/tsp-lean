import PerturbedSingleLinkage
namespace PerturbedSingleLinkage
variable {V : Type*} {c : V → V → ℝ} {s t : ℝ} {a b z : V}

theorem Reach.mono (h : Reach c s a b) (hst : s ≤ t) : Reach c t a b := by
  induction h with
  | refl => exact .refl _
  | step _ he ih => exact .step ih (he.trans hst)

theorem Reach.join (h : Reach c s a b) (k : Reach c s b z) : Reach c s a z := by
  induction k with
  | refl => exact h
  | step _ he ih => exact .step ih he

theorem Reach.reverse (hs : ∀ i j, c i j = c j i) (h : Reach c s a b) : Reach c s b a := by
  induction h with
  | refl => exact .refl _
  | step _ he ih =>
    exact Reach.join (.step (.refl _) (by rwa [hs])) ih

private theorem heights_nonempty (hn : ∀ i j, 0 ≤ c i j) (i j : V) :
    (heights c i j).Nonempty :=
  ⟨c i j, hn i j, .step (.refl _) le_rfl⟩

private theorem heights_bdd (i j : V) : BddBelow (heights c i j) :=
  ⟨0, fun _ h => h.1⟩

theorem bottleneck_nonneg (hn : ∀ i j, 0 ≤ c i j) (a b : V) : 0 ≤ bottleneck c a b :=
  le_csInf (heights_nonempty hn a b) (fun _ h => h.1)

theorem bottleneck_diag (hn : ∀ i j, 0 ≤ c i j) (a : V) : bottleneck c a a = 0 :=
  le_antisymm (csInf_le (heights_bdd a a) ⟨le_rfl, .refl _⟩) (bottleneck_nonneg hn a a)

theorem bottleneck_symm (hs : ∀ i j, c i j = c j i) (a b : V) :
    bottleneck c a b = bottleneck c b a := by
  unfold bottleneck
  congr 1
  ext s
  exact ⟨fun h => ⟨h.1, h.2.reverse hs⟩, fun h => ⟨h.1, h.2.reverse hs⟩⟩

theorem bottleneck_strong_triangle (hn : ∀ i j, 0 ≤ c i j) (a b z : V) :
    bottleneck c a z ≤ max (bottleneck c a b) (bottleneck c b z) := by
  by_contra hh
  let T := bottleneck c a z
  have hab : bottleneck c a b < T := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hh)
  have hbz : bottleneck c b z < T := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hh)
  obtain ⟨p, hp, hpt⟩ := exists_lt_of_csInf_lt (heights_nonempty hn a b) hab
  obtain ⟨q, hq, hqt⟩ := exists_lt_of_csInf_lt (heights_nonempty hn b z) hbz
  have hmem : max p q ∈ heights c a z :=
    ⟨hp.1.trans (le_max_left _ _), (hp.2.mono (le_max_left _ _)).join (hq.2.mono (le_max_right _ _))⟩
  exact (not_lt_of_ge (csInf_le (heights_bdd a z) hmem)) (max_lt hpt hqt)

/-- The recovered bottleneck and observed inside costs have the separation
needed by the outside-residual cut criterion. -/
theorem planted_margin (u c : V → V → ℝ) (C : Set V) (η h k : ℝ)
    (hzero : ∀ a, u a a = 0) (hn : ∀ a b, 0 ≤ u a b)
    (htri : ∀ a b z, u a z ≤ max (u a b) (u b z))
    (herr : ∀ i j, u i j ≤ c i j ∧ c i j ≤ u i j+η)
    (hin : ∀ i ∈ C, ∀ j ∈ C, u i j ≤ h)
    (hout : ∀ i ∈ C, ∀ j ∉ C, k ≤ u i j)
    (hgap : h+2*η < k) :
    (∀ i ∈ C, ∀ j ∈ C, c i j ≤ h+η) ∧
    (∀ i ∈ C, ∀ j ∉ C, k ≤ bottleneck c i j) ∧
    (∀ i j, c i j-bottleneck c i j ≤ η) ∧ (h+η)+η<k := by
  refine ⟨?_, ?_, ?_, by linarith⟩
  · intro i hi j hj
    linarith [(herr i j).2, hin i hi j hj]
  · intro i hi j hj
    exact (hout i hi j hj).trans (bottleneck_bounds u c η hzero hn htri herr i j).1
  · intro i j
    exact (bottleneck_bounds u c η hzero hn htri herr i j).2.2.2

#print axioms planted_margin
#print axioms bottleneck_nonneg
#print axioms bottleneck_diag
#print axioms bottleneck_symm
#print axioms bottleneck_strong_triangle
end PerturbedSingleLinkage
