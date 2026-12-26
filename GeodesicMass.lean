import SplitPoint

/-!
# Select one unit of symmetric weight

The selection works at all real weights. At fixed denominator d it
selects d copies, even when several pairs share the last price.
-/

namespace FractionalCuts
open Finset PairMeanCost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ}

omit [DecidableEq V] in
private theorem capacity_fill (hs : ∀ i j, x i j = x j i) (hd : ∀ i, x i i = 0)
    (hn : ∀ i j, 0 ≤ x i j) (S : Finset (V × V)) :
    ∃ w : V → V → ℝ, (∀ i j, w i j = w j i) ∧ (∀ i j, 0 ≤ w i j) ∧
      (∀ i j, w i j ≤ x i j) ∧ (∀ d, NatScaled d x → NatScaled d w) ∧
      (∑ i, ∑ j, w i j) ≤ 2 ∧
        ((∑ i, ∑ j, w i j) = 2 ∨ ∀ p ∈ S, w p.1 p.2 = x p.1 p.2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0,fun _ _ => rfl,fun _ _ => le_rfl,hn,
      fun _ _ _ _ => ⟨0,by simp⟩,by simp,Or.inr (by simp)⟩
  | @insert p S _ ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨w,ws,wn,wl,wi,ht,he⟩ := ih
    rcases he with he | he
    · exact ⟨w,ws,wn,wl,wi,ht,Or.inl he⟩
    have wd (i : V) : w i i = 0 := le_antisymm ((wl i i).trans (hd i).le) (wn i i)
    by_cases h : a = b
    · subst b
      refine ⟨w,ws,wn,wl,wi,ht,.inr ?_⟩
      intro p hp
      rcases mem_insert.mp hp with h | h
      · subst p; exact (wd a).trans (hd a).symm
      exact he p h
    let t := min (x a b - w a b) (1 - (∑ i, ∑ j, w i j)/2)
    have hn' : 0 ≤ t := le_min (sub_nonneg.mpr (wl a b)) (by linarith)
    have hl : t ≤ x a b - w a b := min_le_left _ _
    have hu : t ≤ 1 - (∑ i, ∑ j, w i j)/2 := min_le_right _ _
    let y := fun i j => w i j + t * edgeInd a b i j
    have hle (i j : V) : w i j ≤ y i j :=
      le_add_of_nonneg_right (mul_nonneg hn' (edgeInd_nonneg _ _ _ _))
    have hy (i j : V) : 0 ≤ y i j := (wn i j).trans (hle i j)
    have hy' (i j : V) : y i j ≤ x i j := by
      by_cases hij : i = a ∧ j = b
      · obtain ⟨rfl,rfl⟩ := hij
        simp [y,edgeInd,h]
        linarith
      by_cases hji : i = b ∧ j = a
      · obtain ⟨rfl,rfl⟩ := hji
        simp [y,edgeInd,h,Ne.symm h]
        linarith [hs i j,ws i j]
      simpa [y,edgeInd,hij,hji] using wl i j
    have hsum : (∑ i, ∑ j, y i j) = (∑ i, ∑ j, w i j) + 2*t := by
      simp only [y,sum_add_distrib,← mul_sum,sum_edgeInd]
      simp
      ring
    refine ⟨y,fun i j => by simp [y,ws,edgeInd_symm],hy,hy',?_,by linarith,?_⟩
    · intro d hdx
      refine scaled_edge_add (wi d hdx) ?_ hy
      unfold t
      rcases min_choice (x a b - w a b) (1 - (∑ i, ∑ j, w i j)/2) with he | he <;> rw [he]
      · obtain ⟨k,hk⟩ := hdx a b
        obtain ⟨j,hj⟩ := wi d hdx a b
        exact ⟨(k : ℤ)-j,by simp [mul_sub,hk,hj]⟩
      obtain ⟨k,hk⟩ := scaled_cross_self_even ws wd (wi d hdx) univ
      refine ⟨(d : ℤ)-k,?_⟩
      unfold crossWeight at hk
      push_cast
      linarith
    rcases (show t = x a b - w a b ∨ t = 1 - (∑ i, ∑ j, w i j)/2 from min_choice _ _) with ht' | ht'
    · right
      intro p hp
      rcases mem_insert.mp hp with hp | hp
      · subst p; simp [y,ht',edgeInd,h]
      exact le_antisymm (hy' _ _) ((he p hp).symm.le.trans (hle _ _))
    exact Or.inl (by linarith)

omit [DecidableEq V] in
/-- A symmetric table of unordered weight at least one has a unit
subtable. The same choice preserves all denominators of the table. -/
theorem unit_subtable (hs : ∀ i j, x i j = x j i) (hd : ∀ i, x i i = 0)
    (hn : ∀ i j, 0 ≤ x i j) (ht : 2 ≤ ∑ i, ∑ j, x i j) :
    ∃ w : V → V → ℝ, (∀ i j, w i j = w j i) ∧ (∀ i j, 0 ≤ w i j) ∧
      (∀ i j, w i j ≤ x i j) ∧ (∑ i, ∑ j, w i j) = 2 ∧
        ∀ d, NatScaled d x → NatScaled d w := by
  obtain ⟨w,ws,wn,wl,wi,hw,he⟩ := capacity_fill hs hd hn univ
  refine ⟨w,ws,wn,wl,?_,wi⟩
  rcases he with h | h
  · exact h
  have h' : w = x := funext fun i => funext fun j => h (i,j) (mem_univ _)
  exact le_antisymm hw (by rw [h']; exact ht)

#print axioms unit_subtable

/-- Retain the weight of each pair whose distance is the sum of the
distances to the additional city. Each unordered pair has two entries. -/
def through (c : Option V → Option V → ℝ) (x : V → V → ℝ) (i j : V) : ℝ :=
  if c (some i) (some j) = c none (some i) + c none (some j) then x i j else 0

/-- At the minimum old price B, insertion at no cost is equivalent to
one unit of geodesic weight at a single old optimum. For d = 0 the
scaling condition imposes no restriction. For d = 2 it keeps halves. -/
theorem free_insertion_iff (hn : 2 ≤ Fintype.card V) (d : ℕ) (B : ℝ)
    (c : Option V → Option V → ℝ) (hs : ∀ i j, c i j = c j i)
    (ht : ∀ i j, c (some i) (some j) ≤ c none (some i) + c none (some j))
    (hl : ∀ z : V → V → ℝ, SubtourFeasible z → NatScaled d z →
      B ≤ objective (fun i j => c (some i) (some j)) z) :
    (∃ y, SubtourFeasible y ∧ NatScaled d y ∧ objective c y ≤ B) ↔
    ∃ z, SubtourFeasible z ∧ NatScaled d z ∧
      objective (fun i j => c (some i) (some j)) z = B ∧ 2 ≤ ∑ i, ∑ j, through c z i j := by
  let e := fun i j : V => c none (some i) + c none (some j) - c (some i) (some j)
  have hpos (i j) : 0 ≤ e i j := sub_nonneg.mpr (ht i j)
  constructor
  · rintro ⟨y,hy,hdy,hc⟩
    obtain ⟨z,w,hz,ws,wn,wl,hw,rfl,hd⟩ := exists_subdivision hn hy
    obtain ⟨hz',_⟩ := hd d hdy
    rw [objective_subdivide _ _ ws c hs] at hc
    have hb := hl z hz hz'
    have hw0 (i j : V) : 0 ≤ e i j * w i j := mul_nonneg (hpos i j) (wn i j)
    have h0 : 0 ≤ objective e w :=
      mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => hw0 i j)
    change objective _ z + objective e w ≤ B at hc
    refine ⟨z,hz,hz',by linarith,?_⟩
    have hzero : objective e w = 0 := by linarith
    have hsum : (∑ i, ∑ j, e i j * w i j) = 0 := by
      unfold objective at hzero
      linarith
    rw [← hw]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold through
    split
    · exact wl i j
    next h =>
      have hcon : e i j * w i j ≤ 0 := calc
        _ ≤ ∑ k, e i k * w i k := single_le_sum (fun k _ => hw0 i k) (mem_univ j)
        _ ≤ ∑ k, ∑ l, e k l * w k l :=
          single_le_sum (fun k _ => sum_nonneg fun l _ => hw0 k l) (mem_univ i)
        _ = 0 := hsum
      have hlt : 0 < e i j := sub_pos.mpr (lt_of_le_of_ne (ht i j) h)
      exact le_of_not_gt fun h' => not_lt_of_ge hcon (mul_pos hlt h')
  rintro ⟨z,hz,hz',hcost,htot⟩
  have hs' (i j : V) : through c z i j = through c z j i := by
    unfold through
    rw [hs (some i) (some j),hz.symm i j,add_comm]
  have hd' (i : V) : through c z i i = 0 := by simp [through,hz.diag_zero]
  have hn' (i j : V) : 0 ≤ through c z i j := by
    unfold through
    split
    · exact hz.nonneg i j
    · exact le_rfl
  obtain ⟨w,ws,wn,wl,wt,wd⟩ := unit_subtable hs' hd' hn' htot
  have hle (i j : V) : w i j ≤ z i j := by
    refine (wl i j).trans ?_
    unfold through
    split
    · exact le_rfl
    · exact hz.nonneg i j
  have hds : NatScaled d (through c z) := by
    intro i j
    unfold through
    split
    · exact hz' _ _
    · exact ⟨0,by simp⟩
  refine ⟨subdivide z w,subdivide_feasible z w hz ws wn hle wt,
    scaled_subdivide hz' (wd d hds) hle,?_⟩
  rw [objective_subdivide _ _ ws c hs,hcost]
  have hzero : objective e w = 0 := by
    unfold objective
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases h : c (some i) (some j) = c none (some i) + c none (some j)
    · simp [e,h]
    have : w i j = 0 := le_antisymm (by simpa [through,h] using wl i j) (wn i j)
    rw [this,mul_zero]
  exact le_of_eq ((congrArg (B + ·) hzero).trans (add_zero _))

#print axioms free_insertion_iff

end
end FractionalCuts
