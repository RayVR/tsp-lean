import ShoreSubstitution
import ShoreRoot

/-!
# Terminal substitution from one rule at corner zero

One rule at `corner 0` gives one law on the joined graph when each child is a shore.
One least-cost choice for each positive-mass pattern gives the `Terminal` bound.
-/
namespace CutParityLaw

open Finset

noncomputable section

/-- Take one least-cost choice for each positive-mass pattern of one law. -/
theorem select_positive {Y : Type} [Nonempty Y]
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {r : Ω → Pattern}
    {w : Fin 4 → Bool → ℝ}
    (valid : Pattern → Y → Prop) (cost : Y → ℝ) (C : ℝ)
    (hn : ∀ x, 0 ≤ μ x) (hp : Projects μ r w)
    {y : Ω → Y} (hv : ∀ x, valid (r x) (y x))
    (hcost : (∑ x, μ x * cost (y x)) ≤ C) :
    ∃ m : Pattern → Y,
      (∀ p, 0 < w p.1 p.2 → valid p (m p)) ∧
      mean w (fun p => cost (m p)) ≤ C := by
  classical
  let S (p : Pattern) := univ.filter fun x : Ω => r x = p
  let pick (p : Pattern) (hs : (S p).Nonempty) :=
    exists_min_image (S p) (fun x => cost (y x)) hs
  let m (p : Pattern) : Y :=
    if hs : (S p).Nonempty then y (pick p hs).choose else Classical.arbitrary Y
  refine ⟨m, ?_, ?_⟩
  · intro p hw
    rw [← hp p.1 p.2] at hw
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
    have hne : (S p).Nonempty :=
      ⟨x, mem_filter.mpr ⟨mem_univ _, Classical.byContradiction fun h' => hx (if_neg h')⟩⟩
    let a := (pick p hne).choose
    have hr : r a = p := (mem_filter.mp (pick p hne).choose_spec.1).2
    have hval := hv a
    rw [hr] at hval
    have hm : m p = y a := dif_pos hne
    rw [hm]
    exact hval
  · rw [hp.mean_eq]
    refine le_trans (sum_le_sum fun x _ => ?_) hcost
    have hne : (S (r x)).Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hmin := (pick (r x) hne).choose_spec.2 x (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have hm : m (r x) = y (pick (r x) hne).choose := dif_pos hne
    rw [hm]
    exact mul_le_mul_of_nonneg_left hmin (hn x)

variable {I B : Type} [Fintype I] [Fintype B]
    {V E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {r : Ω → Pattern}
    {t : Ω → I → Pattern} {m : Ω → B → ℕ}

/-- Replace each child of a rule at `corner 0` with a shore. -/
theorem Rule.terminal (h : Rule u e 0 μ r t m) (hs : ∀ i, Shore (g i) (a i)) :
    Terminal (join g a e) (locate a ∘ u) := by
  intro c hc
  obtain ⟨z, hz, hcost⟩ := h.substitute_law hs hc
  exact select_positive (Fills (join g a e) (locate a ∘ u)) (price c)
    (2 / 3 * ∑ b, c b) h.nonneg h.root hz hcost

#print axioms select_positive
#print axioms Rule.terminal

end
end CutParityLaw
