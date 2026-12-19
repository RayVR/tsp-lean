import SubdivisionPoint
import EndCycle
import TightCapDirection
import TourCertificate
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extreme subtour points from cap equations

The strictly fractional edges lie on disjoint cycles.
In a strict mixture, the two points agree on each edge of value zero or one.
The degree equations then force alternation on each cycle.
Tight cuts can remove the remaining freedom on even cycles.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture RailBridge

noncomputable section

private theorem odd_zero {P : Type} {R : Equiv.Perm P}
    (ho : ∀ p, ∃ m : ℕ, Odd m ∧ (R ^ m) p = p)
    (d : P → ℝ) (hd : ∀ p, d (R p) = -d p) (p : P) : d p = 0 := by
  have he (m : ℕ) : d ((R ^ m) p) = (-1 : ℝ) ^ m * d p := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hd, ih, pow_succ', neg_one_mul, neg_mul]
  obtain ⟨m, hm, hp⟩ := ho p
  have h := he m
  rw [hp, hm.neg_one_pow] at h
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

private theorem cap_row (d : V → ℝ) (a b : V) (hz : ∑ v, d v = 0)
    (hd : ∀ v, v ≠ a → v ≠ b → d v = 0) : d a + d b = 0 := by
  have h : ∑ v ∈ ({a, b} : Finset V), d v = 0 := by
    refine (sum_subset (subset_univ _) ?_).trans hz
    intro v _ hv
    simp at hv
    exact hd v hv.1 hv.2
  by_cases he : a = b
  · subst b
    simp at h
    rw [h, add_zero]
  simpa [he] using h

theorem extreme_of_cap_equations {P : Type} [Fintype P] (hn : 3 ≤ Fintype.card V) (hx : SubtourFeasible x)
    (v : P → V) (hv : Function.Injective v) (R : Equiv.Perm P)
    (hzero : ∀ d : P → ℝ, (∀ p, d (R p) = -d p) →
      ((∀ p, R (R p) ≠ p) → ∀ f : V → Bool, PathSubtour.Nonconstant f →
        objective (fun u v => if f u ≠ f v then 1 else 0) x = 2 →
        ∑ p ∈ univ.filter (fun p => f (v p) ≠ f (v (R p))), d p = 0) →
      ∀ p, d p = 0)
    (hc : ∀ a b, 0 < x a b → x a b < 1 →
      ∃ p, (a = v p ∧ b = v (R p)) ∨ (a = v (R p) ∧ b = v p)) :
    x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} := by
  refine ⟨hx, ?_⟩
  rintro y hy z hz ⟨s, t, hs, ht, hst, he⟩
  change SubtourFeasible y at hy
  change SubtourFeasible z at hz
  have hm (a b) : s * y a b + t * z a b = x a b := congrFun (congrFun he a) b
  have hsupp (a b) (hab : y a b ≠ x a b) :
      ∃ p, (a = v p ∧ b = v (R p)) ∨ (a = v (R p) ∧ b = v p) := by
    have hne : a ≠ b := by rintro rfl; exact hab ((hy.diag_zero a).trans (hx.diag_zero a).symm)
    apply hc
    · have h₁ := mul_nonneg hs.le (hy.nonneg a b)
      have h₂ := mul_nonneg ht.le (hz.nonneg a b)
      refine lt_of_le_of_ne (hx.nonneg _ _) ?_
      intro h
      have hu : s * y a b = 0 := by linarith [hm a b]
      exact hab (((mul_eq_zero.mp hu).resolve_left hs.ne').trans h)
    · refine lt_of_le_of_ne (HalfCuts.subtour_edge_le_one hn hx hne) ?_
      intro h
      have h₁ := mul_le_mul_of_nonneg_left (HalfCuts.subtour_edge_le_one hn hy hne) hs.le
      have h₂ := mul_le_mul_of_nonneg_left (HalfCuts.subtour_edge_le_one hn hz hne) ht.le
      have hu : s * y a b = s * 1 := by linarith [hm a b]
      exact hab ((mul_left_cancel₀ hs.ne' hu).trans h.symm)
  let d := fun p => y (v p) (v (R p)) - x (v p) (v (R p))
  have halt (p) : d (R p) = -d p := by
    have hrow := cap_row (fun u => y (v (R p)) u - x (v (R p)) u)
      (v (R (R p))) (v p) (by rw [sum_sub_distrib, hy.row_sum, hx.row_sum, sub_self])
    have heq : d (R p) + d p = 0 := by
      unfold d
      rw [hy.symm (v p), hx.symm (v p)]
      apply hrow
      intro u hu hvp
      apply sub_eq_zero.mpr
      by_contra h
      obtain ⟨q, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hsupp _ _ h
      · exact hu (h₂.trans (congrArg (v ∘ R) (hv h₁).symm))
      · exact hvp (h₂.trans (congrArg v (R.injective (hv h₁)).symm))
    exact eq_neg_of_add_eq_zero_left heq
  have hz' : ∀ p, d p = 0 := by
    classical
    exact hzero d halt fun hR => tight_cap_direction v hv R hR hx hy hz hs ht hst hm hsupp
  have hxy : y = x := by
    funext a b
    by_contra h
    obtain ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hsupp _ _ h
    · exact h (sub_eq_zero.mp (hz' p))
    · rw [hy.symm, hx.symm] at h
      exact h (sub_eq_zero.mp (hz' p))
  refine ⟨hxy, ?_⟩
  funext a b
  apply mul_left_cancel₀ ht.ne'
  have heq := hm a b
  rw [hxy] at heq
  linarith only [heq, congrArg (fun u => u * x a b) hst]

theorem extreme_of_odd_cycles {P : Type} (hn : 3 ≤ Fintype.card V) (hx : SubtourFeasible x)
    (v : P → V) (hv : Function.Injective v) (R : Equiv.Perm P)
    (ho : ∀ p, ∃ m : ℕ, Odd m ∧ (R ^ m) p = p)
    (hc : ∀ a b, 0 < x a b → x a b < 1 →
      ∃ p, (a = v p ∧ b = v (R p)) ∨ (a = v (R p) ∧ b = v p)) :
    x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} := by
  letI := Fintype.ofInjective v hv
  exact extreme_of_cap_equations hn hx v hv R (fun d hd _ => odd_zero ho d hd) hc

#print axioms extreme_of_odd_cycles

open TourCertificate

omit [Fintype V] in
private theorem line_integral (a b : V) : ∀ L : List V,
    ∃ m : ℕ, line (edgeInd a b) L = m
  | [] => ⟨0, by simp [line]⟩
  | [_] => ⟨0, by simp [line]⟩
  | u :: v :: L => by
    obtain ⟨m, hm⟩ := line_integral a b (v :: L)
    exact ⟨edgeUse a b u v + m, by simp [line, hm, edgeInd, edgeUse]⟩

theorem cap_entries {I : Type} [Fintype I] (r : V) (L : I → List V)
    (R : Equiv.Perm (I × Bool)) (hsize : 3 ≤ Fintype.card V)
    {y : V → V → ℝ} (hx : SubtourFeasible y)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c y = (∑ i, line c (L i)) + portSum r L R c / 2)
    (a b : V) :
    y a b = 0 ∨ y a b = 1 ∨
      y a b = 1 / 2 ∧ ∃ p, (a = portCity r L p ∧ b = portCity r L (R p)) ∨
        (a = portCity r L (R p) ∧ b = portCity r L p) := by
  by_cases hab : a = b
  · subst b
    exact Or.inl (hx.diag_zero a)
  have hup := HalfCuts.subtour_edge_le_one hsize hx hab
  choose m hm using fun i => line_integral a b (L i)
  let u := fun p => edgeUse a b (portCity r L p) (portCity r L (R p))
  have heq : y a b = ((∑ i, m i : ℕ) : ℝ) + ((∑ p, u p : ℕ) : ℝ) / 2 := by
    rw [← CutObjectives.objective_edge_value hx.symm a b, hv _ (edgeInd_symm _ _)]
    simp only [portSum, hm, u, edgeUse, edgeInd, Nat.cast_sum, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have bound : 2 * (∑ i, m i) + (∑ p, u p) ≤ 2 := by
    exact_mod_cast (show 2 * ((∑ i, m i : ℕ) : ℝ) + ((∑ p, u p : ℕ) : ℝ) ≤ 2 by linarith)
  by_cases h : ∑ p, u p = 1
  · have hz : ∑ i, m i = 0 := by omega
    refine Or.inr (Or.inr ⟨by rw [heq, h, hz]; norm_num, ?_⟩)
    obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero
      (s := univ) (f := u) (by rw [h]; decide)
    refine ⟨p, ?_⟩
    unfold u edgeUse at hp
    split_ifs at hp with h₁ h₂ <;> first | omega | tauto
  rcases (show (∑ p, u p) = 2 ∧ (∑ i, m i) = 0 ∨
      (∑ p, u p) = 0 ∧ ((∑ i, m i) = 0 ∨ (∑ i, m i) = 1) by omega) with
    ⟨hu, h₀⟩ | ⟨hu, h₀ | h₀⟩ <;> norm_num [heq, hu, h₀]

theorem cap_extreme {I : Type} [Fintype I] (r : V) (L : I → List V)
    (R : Equiv.Perm (I × Bool)) (hsize : 3 ≤ Fintype.card V)
    (hi : Function.Injective (portCity r L))
    (ho : ∀ p, ∃ m : ℕ, Odd m ∧ (R ^ m) p = p)
    {y : V → V → ℝ} (hx : SubtourFeasible y)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c y = (∑ i, line c (L i)) + portSum r L R c / 2) :
    y ∈ Set.extremePoints ℝ {z | SubtourFeasible z} ∧
    ∀ a b, y a b = 0 ∨ y a b = 1 / 2 ∨ y a b = 1 := by
  have h := cap_entries r L R hsize hx hv
  refine ⟨extreme_of_odd_cycles hsize hx _ hi R ho ?_, ?_⟩
  · intro a b ha hb
    exact ((h a b).resolve_left ha.ne' |>.resolve_left hb.ne).2
  intro a b
  exact (h a b).imp_right fun he => he.symm.imp_left And.left

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n} {y : City I n → City I n → ℝ}

omit [DecidableEq I] in
theorem rail_card (r : City I n) (hn : 2 ≤ n) : 3 ≤ Fintype.card (City I n) := by
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨r.1⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  exact (show 3 ≤ n + 1 by omega).trans (Nat.le_mul_of_pos_left _ hi)

theorem rail_entries (hsize : 3 ≤ Fintype.card (City I n)) (hx : SubtourFeasible y) (hv : Value r R y)
    (a b : City I n) :
    y a b = 0 ∨ y a b = 1 ∨
      y a b = 1 / 2 ∧ ∃ p, (a = tip n p ∧ b = tip n (R p)) ∨
        (a = tip n (R p) ∧ b = tip n p) := by
  simpa only [portCity_rails] using cap_entries r (rails n) R hsize hx hv a b

theorem rail_extreme (hn : 1 ≤ n) (hsize : 3 ≤ Fintype.card (City I n))
    (ho : ∀ p, ∃ m : ℕ, Odd m ∧ (R ^ m) p = p)
    (hx : SubtourFeasible y) (hv : Value r R y) :
    y ∈ Set.extremePoints ℝ {z | SubtourFeasible z} ∧
    ∀ a b, y a b = 0 ∨ y a b = 1 / 2 ∨ y a b = 1 := by
  let s := fun _ : I => (⟨0, by omega⟩ : Fin n)
  have hi : Function.Injective (tip n : I × Bool → City I n) :=
    Function.LeftInverse.injective (endOf_tip s)
  apply cap_extreme r (rails n) R hsize _ ho hx hv
  rw [funext (portCity_rails r)]
  exact hi

#print axioms rail_extreme

end
end RailBridge.Subdivision
