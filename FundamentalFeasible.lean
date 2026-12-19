import FundamentalInside
import FundamentalOutside
import FundamentalExtreme

/-!
# Feasibility of the expanded matching table

A cut divides a circle or gives a cut of the initial cities.
The contributions of two divided circles suffice. With one such circle,
the external matching supplies the rest.
-/

namespace FundamentalMatch
open Finset FractionalCuts CutObjectives
noncomputable section

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {M H L : W → W} {a : ℝ} {pi : W → V} {x : V → V → ℝ}

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
private theorem same_color {S : Finset W} {i j : W}
    (h : ¬ mixed pi S (pi i)) (he : pi i = pi j) : i ∈ S ↔ j ∈ S := by
  exact ⟨fun hi => Classical.byContradiction fun hj => h ⟨i,j,rfl,he.symm,hi,hj⟩,
    fun hj => Classical.byContradiction fun hi => h ⟨j,i,he.symm,rfl,hj,hi⟩⟩

/-- Internal matching circles and a valid external projection suffice for all cuts. -/
theorem table_subtour
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hx : SubtourFeasible x)
    (hp : ∀ c : V → V → ℝ, a * (∑ p, c (pi p) (pi (L p))) / 2 = objective c x) :
    SubtourFeasible (table M H L a) := by
  have hs := table_symm hM.1 hH.1 hL.1 a
  have hd := table_diag a hM.2 hH.2 hL.2
  refine ⟨hs, hd, table_nonneg ha.le (by linarith), ?_, ?_⟩
  · intro v
    rw [degree, cutWeight, crossWeight, sum_singleton]
    rw [← table_row_sum M H L a v]
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    simp only [mem_compl, mem_singleton, not_not] at hj
    exact hj.symm ▸ hd v
  intro S hS hproper
  by_cases hmix : ∃ v, mixed pi S v
  swap
  · push_neg at hmix
    have hid : univ.filter (fun p => pi p ∈ S.image pi) = S := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun ⟨q,hq,e⟩ => (same_color (hmix _) e.symm).mpr hq, fun h => ⟨p,h,rfl⟩⟩
    have hne : S.image pi ≠ univ := by
      intro hall
      rw [hall] at hid
      exact hproper (by simpa using hid.symm)
    rw [← hid, lifted_cut hM hH hL hMi hHi hx hp]
    exact hx.subtour _ (hS.image pi) hne
  obtain ⟨v, hv⟩ := hmix
  have total : cutWeight (table M H L a) S =
      (∑ u, inside pi M H a S u) + outside L a S := by
    rw [← objective_delta hs, objective_table, sum_inside, outside, add_div]
  rw [total]
  have hin (u) : 0 ≤ inside pi M H a S u := inside_nonneg ha' S u
  have hv1 := inside_mixed hM hH hMi hHi hc ha ha' S hv
  by_cases hsecond : ∃ w, w ≠ v ∧ mixed pi S w
  · obtain ⟨w, hwv, hw⟩ := hsecond
    have hw1 := inside_mixed hM hH hMi hHi hc ha ha' S hw
    have hsum := add_le_sum (s := univ) (fun u _ => hin u)
      (mem_univ v) (mem_univ w) hwv.symm
    linarith only [hv1, hw1, hsum, outside_nonneg L ha S]
  push_neg at hsecond
  have hle := single_le_sum (s := univ) (fun u _ => hin u) (mem_univ v)
  by_cases hdiff : ∃ p q, pi p ≠ v ∧ pi q ≠ v ∧ p ∈ S ∧ q ∉ S
  · have ho := outside_split hx ha hp S v
      (fun _ _ hi eq => same_color (hsecond _ hi) eq) hdiff
    linarith only [hv1, hle, ho]
  have hmono : ∀ p q, pi p ≠ v → pi q ≠ v → (p ∈ S ↔ q ∈ S) :=
    fun p q hpi hqi =>
      ⟨fun h => Classical.byContradiction fun hq => hdiff ⟨p,q,hpi,hqi,h,hq⟩,
       fun h => Classical.byContradiction fun hp => hdiff ⟨q,p,hqi,hpi,h,hp⟩⟩
  have h2 := inside_add_external hM hH hMi hHi hc ha he S hv hmono
  exact h2.trans (add_le_add hle (outside_one_fiber hL he ha S v))

#print axioms table_subtour

end
end FundamentalMatch
