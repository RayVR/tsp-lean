import KFiveLift

/-!
# The exact parent region for a complete degree cut on five vertices

One extension realizes all orders of the child ports.
One pair of children gives the necessary condition.
Each split pairs the common edge with the root edge of that child.
-/

namespace CutParityLaw.KFive

open Finset

noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {r : Ω → Pattern}
    {m : Ω → Fin 4 → Fin 4 → ℕ} {w : Fin 4 → Bool → ℝ}

private theorem pair_pattern (f : Fin 4 → Bool) (hf : ∑ j, (f j).toNat = 2) :
    ∃ p : Pattern, ∀ j, f j = parity p j := by
  have h : ∀ a b c d : Bool, let g : Fin 4 → Bool := ![a,b,c,d]
      (g 0).toNat + (g 1).toNat + (g 2).toNat + (g 3).toNat = 2 →
        ∃ p : Pattern, ∀ j, g j = parity p j := by
    decide
  have eg : ![f 0,f 1,f 2,f 3] = f := by ext i; fin_cases i <;> rfl
  have hp := h (f 0) (f 1) (f 2) (f 3)
  dsimp only at hp
  rw [eg] at hp
  exact hp (by simpa only [Fin.sum_univ_four] using hf)

private theorem parity_inj (p q : Pattern) (h : ∀ i, parity p i = parity q i) : p = q := by
  revert p q
  decide

/-- A child has the same boundary distribution in each order of its ports. -/
theorem UniformChildren.reorder (h : UniformChildren μ r m)
    (ht : ∀ x i, (∑ j, (child (r x) (m x) i j).toNat) = 2)
    (i : Fin 4) (e : Equiv.Perm (Fin 4)) :
    ∃ a : Ω → Pattern, Projects μ a (corner 0) ∧
      ∀ x j, parity (a x) j = child (r x) (m x) i (e j) := by
  have he (x) : ∑ j, (child (r x) (m x) i (e j)).toNat = 2 :=
    (Equiv.sum_comp e (fun j => (child (r x) (m x) i j).toNat)).trans (ht x i)
  choose a ha using fun x => pair_pattern _ (he x)
  refine ⟨a,?_,fun x j => (ha x j).symm⟩
  intro s b
  by_cases hs : s = 3
  · subst s
    have hn (x) : a x ≠ (3,b) := by
      intro hx
      have hh := he x
      simp_rw [ha,hx] at hh
      cases b <;> simp +decide [Fin.sum_univ_four,parity,stateBit,baseBit] at hh
    simp +decide [hn,corner]
  have hc : ∑ j, (stateBit s b (e.symm j)).toNat = 2 := by
    rw [Equiv.sum_comp e.symm (fun j => (stateBit s b j).toNat)]
    rw [Fin.sum_univ_four]
    revert s b
    decide
  obtain ⟨⟨s',b'⟩,hp⟩ := pair_pattern _ hc
  have hs' : s' ≠ 3 := by
    intro h3
    subst s'
    simp_rw [hp] at hc
    cases b' <;> simp +decide [Fin.sum_univ_four,parity,stateBit,baseBit] at hc
  have hh (x) : a x = (s,b) ↔ ∀ j, child (r x) (m x) i j = stateBit s' b' j := by
    constructor
    · intro hx j
      apply Eq.trans _ (hp j)
      simpa only [e.apply_symm_apply,hx] using ha x (e.symm j)
    intro hx
    apply parity_inj
    intro j
    rw [← ha,hx]
    exact (hp (e j)).symm.trans (by rw [e.symm_apply_apply]; rfl)
  simp_rw [hh]
  rw [h i s' b']
  have h0 (k : Fin 4) (c : Bool) (hk : k ≠ 3) : corner 0 k c = 1 / 6 := by
    fin_cases k <;> simp +decide [corner] at hk ⊢
  rw [h0 _ _ hs,h0 _ _ hs']

/-- The parity condition at each child. Slot i is the edge to the parent. -/
def SplitDemand (μ : Ω → ℝ) (r : Ω → Pattern) (m : Ω → Fin 4 → Fin 4 → ℕ)
    (p : Fin 4 → Fin 4) : Prop :=
  ∀ i, 2 / 3 ≤ difference μ (fun x => parity (r x) i)
    (fun x => decide (m x i (p i) % 2 = 1))

/-- All child splits can have their two-thirds lower bounds.
This test uses only the parities. -/
def AllSplits (w : Fin 4 → Bool → ℝ) : Prop :=
  ∀ p : Fin 4 → Fin 4, (∀ i, p i ≠ i) →
    ∃ (I : Type) (_ : Fintype I) (ν : I → ℝ) (a : I → Pattern)
      (g : I → Fin 4 → Fin 4 → ℕ),
      (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x = 1) ∧ Projects ν a w ∧
      (∀ x i j, g x i j = g x j i) ∧ SplitDemand ν a g p

/-- The split bounds imply the last parent inequality. -/
theorem necessary (h : AllSplits w) :
    xorMass w 0 3 ≤ 2 / 3 := by
  let p : Fin 4 → Fin 4 := ![3,2,1,0]
  obtain ⟨I,_,ν,a,g,hν,ht,hw,hg,hd⟩ := h p (by unfold p; decide)
  refine shared_edge_bound hν ht hw 0 3 _ (hd 0) ?_
  have he : (fun x => decide (g x 3 (p 3) % 2 = 1)) =
      fun x => decide (g x 0 (p 0) % 2 = 1) := by
    funext x
    change decide (g x 3 0 % 2 = 1) = decide (g x 0 3 % 2 = 1)
    rw [hg x 3 0]
  simpa only [he] using hd 3

theorem corner_xor {i j : Fin 4} (h : i ≠ j) :
    xorMass (corner 0) i j = 2 / 3 := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [xorMass,corner,stateBit,baseBit,Fintype.sum_bool,Fin.sum_univ_four] at h ⊢ <;>
    norm_num

#print axioms corner_xor

/-- A uniform child law gives the bound for each split. -/
theorem UniformChildren.demand (h : UniformChildren μ r m)
    (ht : ∀ x i, (∑ j, (child (r x) (m x) i j).toNat) = 2)
    (p : Fin 4 → Fin 4) (hp : ∀ i, p i ≠ i) :
    SplitDemand μ r m p := by
  intro i
  obtain ⟨a,hw,ha⟩ := h.reorder ht i (Equiv.refl _)
  have hd := hw.difference_eq i (p i)
  rw [corner_xor (hp i).symm] at hd
  simpa only [ha,Equiv.refl_apply,child,if_pos rfl,if_neg (hp i).symm] using hd.ge

/-- The weak parity test and the full connected construction have the same parent region. -/
theorem boundary_iff (hc : Complementary w) (hr : FeasibleRegion w) :
    AllSplits w ↔ xorMass w 0 3 ≤ 2 / 3 := by
  constructor
  · exact necessary
  intro h p hp
  obtain ⟨ν,a,g,hg,hu,ht⟩ := lift ⟨hc,hr,h⟩
  exact ⟨_,_,ν,a,g,hg.nonneg,hg.total,hg.root,hg.symm,hu.demand ht p hp⟩

theorem full_region_fails : ∃ w, Complementary w ∧ FeasibleRegion w ∧ ¬AllSplits w := by
  obtain ⟨w,hc,hr,hd⟩ := forbidden_parent
  refine ⟨w,hc,hr,?_⟩
  rw [boundary_iff hc hr,hd]
  norm_num

#print axioms UniformChildren.reorder
#print axioms UniformChildren.demand
#print axioms boundary_iff
#print axioms full_region_fails
#print axioms necessary

end
end CutParityLaw.KFive
