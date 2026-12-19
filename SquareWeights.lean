import SplitFiber

/-!
# Weights on individual squares

The light and heavy sides have complementary weights.
The two light edges of a square connect the same pair of fibers.
-/

namespace FundamentalMatch

open Finset FractionalCuts

noncomputable section

variable {I W F : Type} [DecidableEq W] (v : (I × Bool × Bool) ≃ W)

/-- Each square has its own light weight. -/
def squareTable (M H L : W → W) (a : I → ℝ) (p q : W) : ℝ :=
  table M H L (a (v.symm p).1) p q

/-- One quotient edge represents the two light edges of a square. -/
def squareEnds (pi : W → F) (i : I) : F × F :=
  (pi (v (i,false,false)), pi (v (i,true,false)))

/-- A cut of full fibers gets its weight from the two light sides of each square. -/
theorem square_outer_cut {I W F : Type} [Fintype I] [Fintype W] [DecidableEq W]
    {v : (I × Bool × Bool) ≃ W} {M H L : W → W} {pi : W → F}
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (a : I → ℝ) (g : F → Bool) :
    cutWeight (squareTable v M H L a) (univ.filter fun p => g (pi p)) =
      ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 2 * a i else 0 := by
  let S : Finset W := univ.filter fun p => g (pi p)
  have hrow (p : W) (hp : p ∈ S) :
      ∑ q ∈ Sᶜ, squareTable v M H L a p q =
        if g (pi (L p)) = false then a (v.symm p).1 else 0 := by
    have hgp : g (pi p) = true := by simpa [S] using hp
    have hM : M p ∉ Sᶜ := by simp [S, hMi p, hgp]
    have hH : H p ∉ Sᶜ := by simp [S, hHi p, hgp]
    have hL : L p ∈ Sᶜ ↔ g (pi (L p)) = false := by simp [S]
    simp only [squareTable, table, sum_add_distrib, sum_ite_eq', hM, hH, hL,
      ite_false, zero_add]
  calc
    cutWeight (squareTable v M H L a) S
      = ∑ p ∈ S, ∑ q ∈ Sᶜ, squareTable v M H L a p q := rfl
    _ = ∑ p ∈ S, if g (pi (L p)) = false then a (v.symm p).1 else 0 :=
        sum_congr rfl hrow
    _ = ∑ p : W, if g (pi p) = true then
          (if g (pi (L p)) = false then a (v.symm p).1 else 0) else 0 := by
        rw [sum_filter]
    _ = ∑ x : I × Bool × Bool,
          if g (pi (v x)) = true then
            (if g (pi (L (v x))) = false then a (v.symm (v x)).1 else 0) else 0 :=
        (Equiv.sum_comp v _).symm
    _ = ∑ i : I, ∑ b : Bool, ∑ d : Bool,
          if g (pi (v (i, b, d))) = true then
            (if g (pi (L (v (i, b, d)))) = false then a i else 0) else 0 := by
        simp only [Fintype.sum_prod_type, v.symm_apply_apply]
    _ = ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 2 * a i else 0 := by
        refine sum_congr rfl fun i _ => ?_
        have ht (b : Bool) : pi (v (i, b, true)) = pi (v (i, b, false)) := by
          simpa [hv i b false] using hHi (v (i, b, false))
        simp only [hw, Fintype.sum_bool, Bool.not_true, Bool.not_false, ht, squareEnds]
        rcases Bool.eq_false_or_eq_true (g (pi (v (i, false, false)))) with h0 | h0 <;>
          rcases Bool.eq_false_or_eq_true (g (pi (v (i, true, false)))) with h1 | h1 <;>
          simp [h0, h1] <;> ring


/-- The necessary cut inequality has no restriction on the weights. -/
theorem square_outer_min {I W F : Type} [Fintype I] [Fintype W] [DecidableEq W]
    {v : (I × Bool × Bool) ≃ W} {M H L : W → W} {pi : W → F}
    (hs : Function.Surjective pi) (hMi : Internal pi M) (hHi : Internal pi H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    {a : I → ℝ} (hx : SubtourFeasible (squareTable v M H L a))
    (g : F → Bool) (hg : ∃ i j, g i ≠ g j) :
    2 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 2 * a i else 0 := by
  obtain ⟨i,j,hij⟩ := hg
  obtain ⟨p,rfl⟩ := hs i
  obtain ⟨q,rfl⟩ := hs j
  rw [← square_outer_cut hMi hHi hv hw]
  apply hx.subtour
  · by_contra hn
    have hzero := not_nonempty_iff_eq_empty.mp hn
    have hf (r) : g (pi r) = false := by
      have h : r ∉ univ.filter fun k => g (pi k) := by rw [hzero]; simp
      simpa using h
    exact hij ((hf p).trans (hf q).symm)
  · intro h
    have ht (r) : g (pi r) = true := by
      have h' : r ∈ univ.filter fun k => g (pi k) := by rw [h]; simp
      simpa using h'
    exact hij ((ht p).trans (ht q).symm)

/-- The degree and sign conditions hold on the full unit interval. -/
theorem square_of_cuts {I W : Type} [Fintype W] [DecidableEq W]
    {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1)
    (bh : ∀ p, a (v.symm (H p)).1 = a (v.symm p).1)
    (bl : ∀ p, a (v.symm (L p)).1 = a (v.symm p).1)
    (hcuts : ∀ S : Finset W, S.Nonempty → S ≠ univ →
      2 ≤ cutWeight (squareTable v M H L a) S) :
    SubtourFeasible (squareTable v M H L a) := by
  have hd (p) : squareTable v M H L a p p = 0 := table_diag _ hM.2 hH.2 hL.2 p
  refine ⟨var_table_symm hM hH hL bh bl,hd,fun p q => table_nonneg (ha _) (hu _) p q,?_,hcuts⟩
  intro p
  rw [degree, cutWeight, crossWeight, sum_singleton]
  rw [← table_row_sum M H L (a (v.symm p).1) p]
  refine sum_subset (subset_univ _) ?_
  intro q _ h
  simp only [mem_compl, mem_singleton, not_not] at h
  exact h.symm ▸ hd p

/-- The two matchings in each square keep its light weight. -/
theorem square_constants {I W : Type} {v : (I × Bool × Bool) ≃ W} {H L : W → W}
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d)) (a : I → ℝ) :
    (∀ p, a (v.symm (H p)).1 = a (v.symm p).1) ∧
    (∀ p, a (v.symm (L p)).1 = a (v.symm p).1) := by
  constructor <;> intro p <;> obtain ⟨⟨i,r,d⟩,rfl⟩ := v.surjective p <;> simp [hv,hw]

/-- A cut of weight less than two is a union of fibers. -/
theorem square_cut_cases {I W F : Type} [Fintype I] [Fintype W] [DecidableEq W]
    [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F}
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1/2)
    (S : Finset W) :
    2 ≤ cutWeight (squareTable v M H L a) S ∨
      ∃ g : F → Bool, ∀ p, g (pi p) ↔ p ∈ S := by
  obtain ⟨bh,bl⟩ := square_constants hv hw a
  by_cases hm : ∃ i j, pi i = pi j ∧ i ∈ S ∧ j ∉ S
  · exact Or.inl (split_fiber_bound hM hH hL hMi hHi he hc hcomm (fun p => a (v.symm p).1) (fun _ => ha _)
      (fun _ => hu _) bh bl S hm)
  let g := fun t => decide (t ∈ S.image pi)
  have hmem (p) : g (pi p) ↔ p ∈ S := by
    simp only [g,decide_eq_true_eq,mem_image]
    exact ⟨fun ⟨i,hi,h⟩ => Classical.byContradiction fun hp => hm ⟨i,p,h,hi,hp⟩,
      fun h => ⟨p,h,rfl⟩⟩
  exact Or.inr ⟨g,hmem⟩

/-- It suffices to test cuts of complete circles when light edges connect different circles. -/
theorem square_subtour_iff {I W F : Type} [Fintype I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1/2) :
    SubtourFeasible (squareTable v M H L a) ↔
      ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
        2 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 2 * a i else 0 := by
  constructor
  · exact square_outer_min hs hMi hHi hv hw
  intro hcut
  obtain ⟨bh,bl⟩ := square_constants hv hw a
  apply square_of_cuts hM hH hL ha (fun i => by linarith [hu i]) bh bl
  intro S hne hproper
  rcases square_cut_cases hM hH hL hMi hHi he hc hcomm hv hw a ha hu S with h | ⟨g,hmem⟩
  · exact h
  have heq : S = univ.filter fun p => g (pi p) := by
    ext p
    simp only [mem_filter,mem_univ,true_and,hmem]
  rw [heq,square_outer_cut hMi hHi hv hw]
  obtain ⟨p,hp⟩ := hne
  obtain ⟨q,hq⟩ : ∃ q, q ∉ S := by
    by_contra! h
    exact hproper (eq_univ_of_forall h)
  exact hcut g ⟨pi p,pi q,fun h => hq ((hmem q).mp (h ▸ (hmem p).mpr hp))⟩

#print axioms square_cut_cases
#print axioms square_subtour_iff

end
end FundamentalMatch
