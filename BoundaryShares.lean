import CorrelatedBoundary

/-!
# A two-column condition for the boundary of a triple

The two successors of the markers are distinct. Their predecessors are also distinct.
Each pair can supply half a unit of each label, even if one share is zero.
The assignment to an internal end is free.
-/

namespace FractionalCuts
open Finset TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Complete the marginals at internal ends or at cities with zero boundary weight. -/
private theorem complete_end_shares {W : Type} (a b : W) (hab : a ≠ b)
    (P : Equiv.Perm W) (B : W → ℝ) (p : W → Fin 3 → ℝ)
    (hrow : ∀ u, 0 < B u → ∑ i, p u i = 1)
    (hb : ∀ u, 0 < B u → ∀ i, 0 ≤ p u i ∧ p u i ≤ 1 / 2)
    (hpair : ∀ u v, u ≠ v → 0 < B u → 0 < B v → ∀ i, 1 / 2 ≤ p u i + p v i) :
    ∃ t : Fin 4 → Fin 3 → ℝ, (∀ s i, 0 ≤ t s i ∧ t s i ≤ 1 / 2) ∧
      (∀ s, ∑ i, t s i = 1) ∧ (∀ i, 1 ≤ ∑ s, t s i) ∧
      ∀ s, 0 < B (markerEnd P a b s) → t s = p (markerEnd P a b s) := by
  let u := markerEnd P a b
  let v := ![P b, P.symm a, P a, P.symm b]
  let d := fun (x y : W) (i : Fin 3) =>
    if 0 < B x then p x i else if 0 < B y then (1 - p y i) / 2 else 1 / 3
  have hsum (x y : W) : ∑ i, d x y i = 1 := by
    by_cases hx : 0 < B x
    · simpa [d,hx] using hrow x hx
    by_cases hy : 0 < B y
    · simp only [d,if_neg hx,if_pos hy,← sum_div,sum_sub_distrib,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,hrow y hy]
      norm_num
    norm_num [d,hx,hy]
  have hmass (x y : W) (h : x ≠ y) (i : Fin 3) : 1 / 2 ≤ d x y i + d y x i := by
    by_cases hx : 0 < B x <;> by_cases hy : 0 < B y <;> simp only [d,hx,hy,↓reduceIte]
    · exact hpair x y h hx hy i
    · linarith [(hb x hx i).1]
    · linarith [(hb y hy i).1]
    · norm_num
  refine ⟨fun s => d (u s) (v s),?_,fun s => hsum _ _,?_,?_⟩
  · intro s i
    dsimp only [d]
    split_ifs with hx hy
    · exact hb _ hx i
    · constructor <;> linarith [(hb _ hy i).1,(hb _ hy i).2]
    norm_num
  · intro i
    rw [Fin.sum_univ_four]
    change 1 ≤ d (P a) (P b) i + d (P.symm b) (P.symm a) i +
      d (P b) (P a) i + d (P.symm a) (P.symm b) i
    linarith [hmass _ _ (P.injective.ne hab) i,hmass _ _ (P.symm.injective.ne hab.symm) i]
  intro s hs
  funext i
  exact if_pos hs

private theorem average_end_share {W I : Type} [DecidableEq W] [Fintype I]
    (a b x : W) (P : I → Equiv.Perm W) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j)
    (B : ℝ) (hb : 0 ≤ B) (ho : (∑ j, w j *
      ((permEdge (P j) a x : ℝ) + permEdge (P j) b x)) = B)
    (t : I → Fin 4 → ℝ) (ht : ∀ j s, 0 ≤ t j s ∧ t j s ≤ 1 / 2)
    (p : ℝ) (hp : ∀ j s, 0 < B → markerEnd (P j) a b s = x → t j s = p) :
    (∑ j, w j * ∑ s, if markerEnd (P j) a b s = x then t j s else 0) = B * p := by
  have he : (∑ j, w j * ∑ s, if markerEnd (P j) a b s = x then (1 : ℝ) else 0) = B := by
    refine Eq.trans (sum_congr rfl fun j _ => congrArg (w j * ·) ?_) ho
    exact_mod_cast markerEnd_count (P j) a b x
  rcases hb.eq_or_lt with h | h
  · rw [← h,zero_mul]
    refine le_antisymm ?_ (sum_nonneg fun j _ => mul_nonneg (hw j) (sum_nonneg fun s _ =>
      ite_nonneg (ht j s).1 le_rfl))
    refine le_trans ?_ (he.trans h.symm).le
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (hw j)
    split_ifs
    · linarith [(ht j s).2]
    exact le_rfl
  rw [← he, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc,sum_mul]
  refine congrArg (w j * ·) (sum_congr rfl fun s _ => ?_)
  split_ifs with hs
  · rw [one_mul,hp j s h hs]
  rw [zero_mul]

/-- Each share is at most one half. Each pair of distinct columns with positive total
supplies a minimum of one half of each label. The three rows can be independent. -/
theorem hull_of_boundary_pairs (r : V) (S : Finset V) (hs : S.card = 3) (hc : 2 ≤ Sᶜ.card)
    {y : V → V → ℝ} (hy : SubtourFeasible y)
    {x : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) → ℝ}
    (hx : x ∈ convexHull ℝ (points (.inl (0 : Fin 2))))
    (he : ∀ a b : {v // v ∉ S}, x (.inr a) (.inr b) = y a b)
    (hb : ∀ b : {v // v ∉ S}, x (.inl 0) (.inr b) + x (.inl 1) (.inr b) = ∑ a ∈ S, y a b)
    (hcap : ∀ i ∈ S, ∀ b ∉ S, 2 * y i b ≤ ∑ a ∈ S, y a b)
    (hpair : ∀ i ∈ S, ∀ b ∉ S, ∀ c ∉ S, b ≠ c →
      0 < ∑ a ∈ S, y a b → 0 < ∑ a ∈ S, y a c →
      1 / 2 ≤ y i b / (∑ a ∈ S, y a b) + y i c / (∑ a ∈ S, y a c)) :
    y ∈ convexHull ℝ (points r) := by
  let g : Fin 3 ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hs)).symm
  let W := Fin 2 ⊕ {v // v ∉ S}
  let B : W → ℝ := Sum.elim (fun _ => 0) (fun b => ∑ a ∈ S, y a b)
  let p : W → Fin 3 → ℝ := Sum.elim (fun _ _ => 0) (fun b i => y (g i) b / B (.inr b))
  have hrow : ∀ u, 0 < B u → ∑ i, p u i = 1 := by
    rintro (a|b) hu
    · exact (lt_irrefl (0:ℝ) hu).elim
    change ∑ i, y (g i) b / B (.inr b) = 1
    have hg := g.sum_comp (fun a => y a.val b)
    have hv := sum_subtype (F := inferInstanceAs (Fintype ↥S)) S (fun _ => Iff.rfl) (fun a => y a b)
    rw [← sum_div,hg,← hv]
    exact div_self hu.ne'
  have hhalf : ∀ u, 0 < B u → ∀ i, 0 ≤ p u i ∧ p u i ≤ 1 / 2 := by
    rintro (a|b) hu i
    · exact (lt_irrefl (0:ℝ) hu).elim
    refine ⟨div_nonneg (hy.nonneg _ _) hu.le, (div_le_iff₀ hu).mpr ?_⟩
    change y (g i) b ≤ 1 / 2 * ∑ a ∈ S, y a b
    linarith [hcap _ (g i).property b b.property]
  have htwo : ∀ u v, u ≠ v → 0 < B u → 0 < B v → ∀ i, 1 / 2 ≤ p u i + p v i := by
    rintro (a|b) (d|c) h hu hv i
    · exact (lt_irrefl (0:ℝ) hu).elim
    · exact (lt_irrefl (0:ℝ) hu).elim
    · exact (lt_irrefl (0:ℝ) hv).elim
    exact hpair _ (g i).property _ b.property _ c.property
      (fun hbc => h (congrArg _ (Subtype.ext hbc))) hu hv
  have hn : 3 ≤ Fintype.card W := by unfold W; rw [card_two_markers]; omega
  obtain ⟨I,hI,w,X,hw,hsum,hX,havg⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose P hp hedge using fun j => (point_iff_cycle hn).mp (hX j)
  have hmarg (u v : W) : (∑ j, w j * permEdge (P j) u v) = x u v := by
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,hedge] using congrFun (congrFun havg u) v
  have hne : (Sum.inl (0 : Fin 2) : W) ≠ .inl 1 := by simp
  choose t ht hsumt hcover heq using fun j =>
    complete_end_shares _ _ hne (P j) B p hrow hhalf htwo
  refine hull_of_marker_marginals r S hs hc g hy w hw hsum P hp
    (fun a b => (hmarg _ _).trans (he a b)) t (fun j s i => (ht j s i).1)
    hsumt ?_ ?_ hcover ?_
  · intro j i
    linarith [(ht j 0 i).2,(ht j 1 i).2]
  · intro j i
    linarith [(ht j 2 i).2,(ht j 3 i).2]
  intro i b
  have hB : 0 ≤ B (.inr b) := sum_nonneg fun _ _ => hy.nonneg _ _
  have hav : (∑ j, w j * ((permEdge (P j) (.inl 0) (.inr b) : ℝ) +
      permEdge (P j) (.inl 1) (.inr b))) = B (.inr b) := by
    simp only [mul_add,sum_add_distrib,hmarg]
    exact hb b
  refine (average_end_share _ _ _ P w hw _ hB hav (fun j s => t j s i)
    (fun j s => ht j s i) (p (.inr b) i) ?_).trans ?_
  · intro j s hu h
    have hpos : 0 < B (markerEnd (P j) (.inl 0) (.inl 1) s) := by rwa [h]
    exact congrFun ((heq j s hpos).trans (congrArg p h)) i
  change B (.inr b) * (y (g i) b / B (.inr b)) = y (g i) b
  rcases hB.eq_or_lt with h | h
  · have hu : 2 * y (g i) b ≤ B (.inr b) := hcap _ (g i).property b b.property
    rw [← h,zero_mul]
    linarith [hy.nonneg (g i) b]
  field_simp

#print axioms hull_of_boundary_pairs

/-- The lower bound of one quarter for each share gives the two pair conditions. -/
theorem hull_of_boundary_quarters (r : V) (S : Finset V) (hs : S.card = 3) (hc : 2 ≤ Sᶜ.card)
    {y : V → V → ℝ} (hy : SubtourFeasible y)
    {x : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) → ℝ}
    (hx : x ∈ convexHull ℝ (points (.inl (0 : Fin 2))))
    (he : ∀ a b : {v // v ∉ S}, x (.inr a) (.inr b) = y a b)
    (hb : ∀ b : {v // v ∉ S}, x (.inl 0) (.inr b) + x (.inl 1) (.inr b) = ∑ a ∈ S, y a b)
    (hquarter : ∀ i ∈ S, ∀ b ∉ S, (∑ a ∈ S, y a b) ≤ 4 * y i b) :
    y ∈ convexHull ℝ (points r) := by
  refine hull_of_boundary_pairs r S hs hc hy hx he hb ?_ ?_
  · intro i hi b h
    have hrest := sum_le_sum (s := S.erase i)
      fun j hj => hquarter j (mem_of_mem_erase hj) b h
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,hs,← mul_sum] at hrest
    norm_num at hrest
    linarith [add_sum_erase S (fun a => y a b) hi]
  intro i hi b hb' c hc' _ hpos hpos'
  have h₁ : 1 / 4 ≤ y i b / ∑ a ∈ S, y a b :=
    (le_div_iff₀ hpos).mpr (by linarith [hquarter i hi b hb'])
  have h₂ : 1 / 4 ≤ y i c / ∑ a ∈ S, y a c :=
    (le_div_iff₀ hpos').mpr (by linarith [hquarter i hi c hc'])
  linarith

#print axioms hull_of_boundary_quarters

end
end FractionalCuts
