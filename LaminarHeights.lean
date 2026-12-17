import CutObjectives
import UltrametricUnanchoredCut
import TreeBalance

namespace LaminarHeights
open Finset CutObjectives TreeBalance UltrametricOutsideCut UltrametricUnanchoredCut
open TSPRealTours SelectedCutTours FractionalCuts

variable {W : Type*} [DecidableEq W]

/-- The cuts that contain the specified vertices. -/
def above (F : Finset (Finset W)) (P : Finset W) := F.filter fun Q => P ⊆ Q

@[simp] theorem mem_above {F : Finset (Finset W)} {P Q : Finset W} :
    Q ∈ above F P ↔ Q ∈ F ∧ P ⊆ Q := mem_filter

variable (F : Finset (Finset W))

private theorem count_delta (u v : W) :
    (∑ P ∈ F, delta P u v) =
      ((above F {u}).card : ℝ) + (above F {v}).card - 2 * (above F {u,v}).card := by
  have he (P : Finset W) : ((above F P).card : ℝ) =
      ∑ Q ∈ F, if P ⊆ Q then 1 else 0 := by
    rw [← sum_filter]
    simp [above]
  rw [he,he,he,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun P _ => by
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;> norm_num [delta,insert_subset_iff,hu,hv]

variable [Fintype W]

/-- The number of edges necessary to put all leaves at the same depth. -/
def padding (u : W) : ℕ :=
  univ.sup (fun v : W => (above F {v}).card) - (above F {u}).card

/-- Each tree edge has length three. The padding changes the objective
by a constant on all points with degree two. -/
noncomputable def treeCost (u v : W) : ℝ :=
  3 * ((∑ P ∈ F, delta P u v) + ∑ w : W, (padding F w : ℝ) * delta {w} u v)

/-- The height is the distance between leaves in different children
of the specified cluster. -/
noncomputable def height (P : Finset W) : ℝ :=
  6 * ((univ.sup (fun v : W => (above F {v}).card) : ℕ) -
    ((above F P).card : ℝ))

theorem treeCost_nonneg (u v : W) : 0 ≤ treeCost F u v :=
  mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun _ _ => delta_nonneg _ _ _)
    (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (delta_nonneg _ _ _)))

theorem treeCost_symm (u v : W) : treeCost F u v = treeCost F v u := by
  simp only [treeCost,delta_symm _ u v]

@[simp] theorem treeCost_self (u : W) : treeCost F u u = 0 := by
  simp [treeCost,delta]

theorem treeCost_eq {u v : W} (h : u ≠ v) : treeCost F u v = height F {u,v} := by
  have hp : (∑ w : W, (padding F w : ℝ) * delta {w} u v) =
      (padding F u : ℝ) + padding F v := by
    calc
      _ = ∑ w : W, ((if w = u then (padding F w : ℝ) else 0) +
                      (if w = v then (padding F w : ℝ) else 0)) := by
        refine sum_congr rfl fun w _ => ?_
        by_cases hw : w = u
        · simp [hw,delta,h,h.symm]
        by_cases hw' : w = v
        · simp [hw',delta,h,h.symm]
        simp [delta,hw,hw',Ne.symm hw,Ne.symm hw']
      _ = _ := by simp [sum_add_distrib]
  have le (v : W) : (above F {v}).card ≤ univ.sup (fun w : W => (above F {w}).card) :=
    le_sup (f := fun w : W => (above F {w}).card) (mem_univ v)
  unfold treeCost height
  rw [hp,count_delta]
  simp only [padding,Nat.cast_sub (le _)]
  ring

private theorem height_le {P Q : Finset W} (h : above F Q ⊆ above F P) :
    height F P ≤ height F Q := by
  unfold height
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr (card_le_card h)) _) (by norm_num)

theorem strong (hl : ∀ P ∈ F, ∀ Q ∈ F, P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q) :
    StrongTriangle (treeCost F) := by
  intro u v w
  by_cases hu : u = v
  · subst v; exact le_max_right _ _
  by_cases hv : v = w
  · subst w; exact le_max_left _ _
  by_cases hw : u = w
  · subst w; rw [treeCost_self]; exact (treeCost_nonneg F _ _).trans (le_max_left _ _)
  rw [treeCost_eq F hu,treeCost_eq F hv,treeCost_eq F hw]
  by_cases h : above F {u,v} ⊆ above F {u,w}
  · exact (height_le F h).trans (le_max_left _ _)
  obtain ⟨P,hP,hP'⟩ := not_subset.mp h
  simp only [mem_above,insert_subset_iff,singleton_subset_iff] at hP hP'
  have hn : w ∉ P := fun h => hP' ⟨hP.1,hP.2.1,h⟩
  apply le_trans _ (le_max_right _ _)
  apply height_le
  intro Q hQ
  simp only [mem_above,insert_subset_iff,singleton_subset_iff] at hQ ⊢
  refine ⟨hQ.1,?_,hQ.2.2⟩
  rcases hl P hP.1 Q hQ.1 with he|he|he
  · exact he hP.2.1
  · exact (hn (he hQ.2.2)).elim
  · exact (disjoint_left.mp he hP.2.2 hQ.2.1).elim

theorem inside (P : Finset W) {u v : W} (hu : u ∈ P) (hv : v ∈ P) :
    treeCost F u v ≤ height F P := by
  by_cases h : u = v
  · subst v
    rw [treeCost_self]
    have hd : (above F P).card ≤ univ.sup (fun w : W => (above F {w}).card) := by
      refine le_trans ?_ (le_sup (f := fun w : W => (above F {w}).card) (mem_univ u))
      exact card_le_card fun Q hQ => mem_above.mpr
        ⟨(mem_above.mp hQ).1,singleton_subset_iff.mpr ((mem_above.mp hQ).2 hu)⟩
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr hd))
  rw [treeCost_eq F h]
  apply height_le
  intro Q hQ
  obtain ⟨hQ,hPQ⟩ := mem_above.mp hQ
  simp [insert_subset_iff,hQ,hPQ hu,hPQ hv]

theorem across (hl : ∀ P ∈ F, ∀ Q ∈ F, P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q)
    {P : Finset W} (hp : P ∈ F) {u v : W} (hu : u ∉ P) (hv : v ∈ P) :
    height F P + 6 ≤ treeCost F u v := by
  have h : above F {u,v} ⊂ above F P := by
    have hs : above F {u,v} ⊆ above F P := by
      intro Q hQ
      simp only [mem_above,insert_subset_iff,singleton_subset_iff] at hQ
      refine mem_above.mpr ⟨hQ.1,?_⟩
      rcases hl P hp Q hQ.1 with he|he|he
      · exact he
      · exact (hu (he hQ.2.1)).elim
      · exact (disjoint_left.mp he hv hQ.2.2).elim
    exact (ssubset_iff_of_subset hs).mpr ⟨P,by simp [hp],by simp [insert_subset_iff,hu]⟩
  have he : ((above F {u,v}).card : ℝ) + 1 ≤ (above F P).card :=
    by exact_mod_cast Nat.succ_le_of_lt (card_lt_card h)
  rw [treeCost_eq F (show u ≠ v from fun h => hu (h.symm ▸ hv))]
  unfold height
  linarith

/-- A residual in `[0,2]` leaves two units of strict margin at each cut.
The same cost table applies to all anchors. -/
theorem certified (hl : ∀ P ∈ F, ∀ Q ∈ F, P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q)
    (hn : ∀ P ∈ F, P.Nonempty ∧ P ≠ univ)
    (c : W → W → ℝ) (hs : ∀ u v, c u v = c v u)
    (he : ∀ u v, treeCost F u v ≤ c u v ∧ c u v ≤ treeCost F u v + 2)
    {r : W} {l : List W} (ht : IsTour r l)
    (ho : ∀ m, IsTour r m → pathCost c r l r ≤ pathCost c r m r) :
    ∀ P ∈ F, crossing (fun v => decide (v ∈ P)) r l r = 2 := by
  let cuts := fun s : W → Bool => ∃ P ∈ F, s = (fun v => decide (v ∈ P))
  refine fun P hp => every_optimum_all_cuts c (treeCost F) hs (strong F hl)
    (treeCost_symm F) (fun u v => (he u v).1) cuts r l ht ?_ ho _ ⟨P,hp,rfl⟩
  rintro _ ⟨Q,hq,rfl⟩
  obtain ⟨⟨v,hv⟩,hune⟩ := hn Q hq
  obtain ⟨u,hu⟩ := not_forall.mp (show ¬ ∀ v, v ∈ Q from fun h => hune (eq_univ_of_forall h))
  refine ⟨⟨u,by simp [hu]⟩,⟨v,by simp [hv]⟩,height F Q + 6,height F Q + 2,2,
    by linarith,?_,?_,?_,?_⟩
  · intro i j hi hj
    simp only [decide_eq_true_eq] at hi hj
    linarith [inside F Q hi hj]
  · intro i j hi hj
    simp at hi hj
    exact across F hl hq hi hj
  · intro i j hi hj _
    simp at hi hj
    exact (he i j).2.trans (add_le_add_right (inside F Q hi hj) _)
  · intro i j _ _ _
    linarith [(he i j).2]

/-- The cut penalties and the leaf padding give the full LP objective. -/
theorem objective_treeCost {x : W → W → ℝ} (hx : SubtourFeasible x) :
    objective (treeCost F) x =
    3 * ((∑ P ∈ F, cutWeight x P) + 2 * ∑ w : W, (padding F w : ℝ)) := by
  unfold treeCost
  rw [objective_mul,objective_add,objective_sum,objective_sum]
  have h (w : W) : cutWeight x {w} = 2 := hx.degree_two w
  simp only [objective_mul,objective_delta hx.symm,h]
  simp only [mul_comm _ (2 : ℝ),mul_sum]

#print axioms strong
#print axioms across
#print axioms certified
#print axioms objective_treeCost

end LaminarHeights
