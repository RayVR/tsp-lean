import MatchJoin
import FundamentalTable
import CutObjectives

/-!
# The external matching and cuts of the initial cities

An unmixed cut is a cut of the initial point.
For one mixed city, the two cuts that put the city on opposite sides
give a lower bound on the external contribution.
-/

namespace FundamentalMatch
open Finset FractionalCuts CutObjectives
noncomputable section

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {M H L : W → W} {a : ℝ} {pi : W → V} {x : V → V → ℝ}

/-- Contribution of the light edges. Each edge occurs in two directions. -/
def outside (L : W → W) (a : ℝ) (S : Finset W) : ℝ :=
  a * (∑ p, delta S p (L p)) / 2

theorem outside_nonneg (L : W → W) (ha : 0 < a) (S : Finset W) :
    0 ≤ outside L a S :=
  div_nonneg (mul_nonneg ha.le (sum_nonneg fun _ _ => delta_nonneg _ _ _)) (by norm_num)

omit [Fintype V] in
theorem outside_one_fiber (hL : IsMatching L) (he : ∀ p, pi (L p) ≠ pi p)
    (ha : 0 < a) (S : Finset W) (v : V) :
    a * (∑ p ∈ univ.filter (fun p => pi p = v), delta S p (L p)) ≤ outside L a S := by
  let g := fun p => if pi p = v then delta S p (L p) else 0
  have h (p) : g p + g (L p) ≤ delta S p (L p) := by
    have h₁ : delta S (L p) (L (L p)) = delta S p (L p) := by rw [hL.1, delta_symm]
    by_cases hp : pi p = v
    · simp [g, hp, show pi (L p) ≠ v from hp ▸ he p]
    by_cases hp' : pi (L p) = v
    · simp [g, hp, hp', h₁]
    simpa [g, hp, hp'] using delta_nonneg S p (L p)
  have hsum := sum_le_sum (s := univ) (fun p _ => h p)
  have perm : ∑ p, g (L p) = ∑ p, g p :=
    Fintype.sum_equiv (hL.1.toPerm _) _ _ fun _ => rfl
  rw [sum_add_distrib, perm, ← two_mul] at hsum
  rw [outside, sum_filter]
  change a * ∑ p, g p ≤ _
  linarith only [mul_le_mul_of_nonneg_left hsum ha.le]

theorem outside_lift (hx : SubtourFeasible x)
    (hp : ∀ c : V → V → ℝ, a * (∑ p, c (pi p) (pi (L p))) / 2 = objective c x)
    (A : Finset V) :
    outside L a (univ.filter fun p => pi p ∈ A) = cutWeight x A := by
  rw [← objective_delta hx.symm, ← hp]
  simp [outside, delta]

/-- Two distinct colors off one mixed circle give a unit of external cost. -/
theorem outside_split (hx : SubtourFeasible x) (ha : 0 < a)
    (hp : ∀ c : V → V → ℝ, a * (∑ p, c (pi p) (pi (L p))) / 2 = objective c x)
    (S : Finset W) (v : V)
    (hmono : ∀ p q, pi p ≠ v → pi p = pi q → (p ∈ S ↔ q ∈ S))
    (hdiff : ∃ p q, pi p ≠ v ∧ pi q ≠ v ∧ p ∈ S ∧ q ∉ S) :
    1 ≤ outside L a S := by
  let A := (S.image pi).erase v
  have hA (p) (hv : pi p ≠ v) : pi p ∈ A ↔ p ∈ S := by
    unfold A
    rw [ mem_erase, and_iff_right hv, mem_image]
    exact ⟨fun ⟨q,hq,e⟩ => (hmono p q hv e.symm).mpr hq, fun h => ⟨p,h,rfl⟩⟩
  obtain ⟨p,q,hp',hq,hs,ht⟩ := hdiff
  have hne : A.Nonempty := ⟨_, (hA p hp').mpr hs⟩
  have hv : v ∉ A := by simp [A]
  have hprop : A ≠ univ := fun he => hv (he.symm ▸ mem_univ _)
  have hu : insert v A ≠ univ := by
    intro he
    have hw : pi q ∈ insert v A := he.symm ▸ mem_univ _
    exact ht ((hA q hq).mp ((mem_insert.mp hw).resolve_left hq))
  let C := fun B : Finset V => univ.filter fun p => pi p ∈ B
  have ht1 := hx.subtour A hne hprop
  have ht2 := hx.subtour (insert v A) (insert_nonempty _ _) hu
  have ht3 : cutWeight x {v} = 2 := hx.degree_two v
  rw [← outside_lift hx hp] at ht1 ht2 ht3
  have bound (i j : W) :
      delta (C A) i j + delta (C (insert v A)) i j ≤
      2 * delta S i j + delta (C {v}) i j := by
    by_cases hi : pi i = v <;> by_cases hj : pi j = v
    · simp [C, delta, hi, hj, hv]
      split <;> norm_num
    · simp [C, delta, hi, hj, hv, hA j hj]
      split_ifs <;> simp_all only [Bool.false_eq_true, not_false_eq_true] <;> norm_num
    · simp [C, delta, hi, hj, hv, hA i hi]
      split_ifs <;> simp_all only [Bool.false_eq_true, not_false_eq_true] <;> norm_num
    simp [C, delta, hi, hj, hA i hi, hA j hj]
    split <;> norm_num
  have hsum := sum_le_sum (s := univ) (fun i _ => bound i (L i))
  simp only [C, sum_add_distrib, ← mul_sum] at hsum
  unfold outside at ht1 ht2 ht3 ⊢
  linarith only [ht1, ht2, ht3, mul_le_mul_of_nonneg_left hsum ha.le]


/-- A color which respects each city and the external edges cannot split the graph. -/
theorem base_connected (hx : SubtourFeasible x)
    (hp : ∀ c : V → V → ℝ, a * (∑ p, c (pi p) (pi (L p))) / 2 = objective c x) :
    ∀ b : W → Bool, FiberConstant pi b → Invariant L b → GloballyConstant b := by
  intro b hb hL p q
  by_contra hne
  let S := (univ.filter fun w => b w = b p).image pi
  have he (w) : pi w ∈ S ↔ b w = b p := by
    simp only [S, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨u,hc,e⟩ => (hb w u e.symm).trans hc, fun h => ⟨w,h,rfl⟩⟩
  have hq : S ≠ univ := fun h => hne ((he q).mp (h.symm ▸ mem_univ _)).symm
  have h := hx.subtour S ⟨_, (he p).mpr rfl⟩ hq
  rw [← outside_lift hx hp] at h
  norm_num [outside, delta, he, hL _] at h

/-- Each full circle has the same cut weight as its city. -/
theorem lifted_cut (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hx : SubtourFeasible x)
    (hp : ∀ c : V → V → ℝ, a * (∑ p, c (pi p) (pi (L p))) / 2 = objective c x)
    (A : Finset V) :
    cutWeight (table M H L a) (univ.filter fun p => pi p ∈ A) = cutWeight x A := by
  rw [← objective_delta (table_symm hM.1 hH.1 hL.1 a), objective_table,
    ← outside_lift hx hp]
  simp [outside, delta, hMi _, hHi _]

#print axioms base_connected
#print axioms lifted_cut
#print axioms outside_split
#print axioms outside_one_fiber

end
end FundamentalMatch
