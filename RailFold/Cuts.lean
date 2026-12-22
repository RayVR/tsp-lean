import RailFold.Repair
import MetricSplit

/-!
# Real edge weights and Boolean cuts

The sums include both kinds of exterior contacts even if they have the same ends.
The objective and the cut constraints use their total weight.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open FractionalCuts CutObjectives PathSubtour
variable {V E : Type} [Fintype E]

def cross (g : E → V × V) (w : E → ℝ) (f : V → Bool) :=
  ∑ e, if f (g e).1 ≠ f (g e).2 then w e else 0

theorem cross_nonneg (g : E → V × V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (f : V → Bool) :
    0 ≤ cross g w f := sum_nonneg fun e _ => ite_nonneg (hw e) le_rfl

theorem cross_le {g : E → V × V} {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {f : V → Bool} {i : E} (hi : f (g i).1 ≠ f (g i).2) : w i ≤ cross g w f := by
  have h := single_le_sum (s := univ)
    (f := fun e => if f (g e).1 ≠ f (g e).2 then w e else 0)
    (fun e _ => ite_nonneg (hw e) le_rfl) (mem_univ i)
  simpa only [if_pos hi] using h

theorem cross_union (g : E → V × V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (f t : V → Bool) (u : V) :
    cross g w (fun v => (f v != f u) || (t v != t u)) ≤ cross g w f + cross g w t := by
  unfold cross
  rw [← sum_add_distrib]
  refine sum_le_sum (fun e _ => ?_)
  have hn := hw e
  by_cases hf : f (g e).1 = f (g e).2
  · by_cases ht : t (g e).1 = t (g e).2
    · simp [hf,ht]
    · rw [if_neg (not_not.mpr hf),if_pos ht,zero_add]
      split <;> first | exact le_rfl | exact hn
  · rw [if_pos hf]
    exact (show _ ≤ w e by split <;> first | exact le_rfl | exact hn).trans
      (le_add_of_nonneg_right (ite_nonneg hn le_rfl))

variable [DecidableEq V]

def edges (g : E → V × V) (w : E → ℝ) (v t : V) : ℝ :=
  ∑ e, w e * edgeInd (g e).1 (g e).2 v t

theorem edges_symm (g : E → V × V) (w : E → ℝ) (v t : V) :
    edges g w v t = edges g w t v :=
  sum_congr rfl fun e _ => by rw [edgeInd_symm]

theorem edges_diag {g : E → V × V} (hg : ∀ e, (g e).1 ≠ (g e).2) (w : E → ℝ) (v : V) :
    edges g w v v = 0 :=
  sum_eq_zero fun e _ => by rw [edgeInd_diag_zero (hg e),mul_zero]

theorem edges_nonneg (g : E → V × V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (v t : V) :
    0 ≤ edges g w v t := sum_nonneg fun e _ => mul_nonneg (hw e) (edgeInd_nonneg _ _ _ _)

variable [Fintype V]

theorem edges_cost (g : E → V × V) (w : E → ℝ)
    {c : V → V → ℝ} (hs : ∀ v t, c v t = c t v) :
    objective c (edges g w) = ∑ e, w e * c (g e).1 (g e).2 := by
  rw [objective_comm]
  unfold edges
  simp only [objective_sum,objective_mul,objective_edge_value hs]

theorem edges_cut (g : E → V × V) (w : E → ℝ) (U : Finset V) :
    cutWeight (edges g w) U = cross g w (fun v => decide (v ∈ U)) := by
  rw [← objective_delta (edges_symm g w),edges_cost g w (delta_symm _)]
  simp only [cross,delta,mul_ite,mul_one,mul_zero]

theorem cut_nonconstant {U : Finset V} (hu : U.Nonempty) (hne : U ≠ univ) :
    Nonconstant (fun v => decide (v ∈ U)) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := not_forall.mp (fun h => hne (eq_univ_of_forall h))
  exact ⟨u,v,by simp [hu,hv]⟩

theorem cut_side {f : V → Bool} (hf : Nonconstant f) :
    ∃ U : Finset V, U.Nonempty ∧ U ≠ univ ∧ (fun v => decide (v ∈ U)) = f := by
  let U := univ.filter fun v => f v
  have hU : (fun v => decide (v ∈ U)) = f := by funext v; simp [U]
  obtain ⟨u,v,huv⟩ := hf
  have hn : U.Nonempty := by
    by_cases h : f u = true
    · exact ⟨u,by simp [U,h]⟩
    · exact ⟨v,by simp [U,Bool.eq_not_of_ne (Ne.symm huv),h]⟩
  have hp : U ≠ univ := by
    intro h
    rw [h] at hU
    rw [← hU] at huv
    simp at huv
  exact ⟨U,hn,hp,hU⟩

theorem cross_bound {g : E → V × V} {w : E → ℝ}
    (H : SubtourFeasible (edges g w)) (f : V → Bool) (hf : Nonconstant f) :
    2 ≤ cross g w f := by
  obtain ⟨U,hn,hp,hU⟩ := cut_side hf
  have := H.subtour U hn hp
  rwa [edges_cut,hU] at this

theorem full_connected {g : E → V × V} {w : E → ℝ}
    (H : SubtourFeasible (edges g w)) : Connected g univ := by
  intro f hf v t
  by_contra h
  have hb := cross_bound H f ⟨v,t,h⟩
  have hz : cross g w f = 0 := sum_eq_zero fun e he => if_neg (not_not.mpr (hf e he))
  linarith

theorem lower_cost [Nontrivial V] {x c : V → V → ℝ} (ho : IsLPOptimum c x)
    (hs : ∀ u v, c u v = c v u) (ht : ∀ u v z, c u z ≤ c u v + c v z)
    {g : E → V × V} (hg : ∀ e, (g e).1 ≠ (g e).2)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hc : ∀ f : V → Bool, Nonconstant f → 2 ≤ cross g w f) :
    objective c x ≤ ∑ e, w e * c (g e).1 (g e).2 := by
  have hu (U : Finset V) (hn : U.Nonempty) (hp : U ≠ univ) :
      2 ≤ cutWeight (edges g w) U := by
    rw [edges_cut]
    exact hc _ (cut_nonconstant hn hp)
  obtain ⟨y,hy,_,hb⟩ := exists_subtourFeasible_of_cuts
    (edges_symm g w) (edges_diag hg w) (edges_nonneg g hw) hu
  exact (ho.2 y hy).trans ((hb c hs ht).trans_eq (edges_cost g w hs))

end
end RailFold

/-!
## Cuts at the two tips

The exterior cut after the move uses the same label for the two tips.
Paint one side of a path gap with the label of the new city.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open PathSubtour FractionalCuts
variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {h : E → ℝ} {d : Fin n → ℝ} {m : ℝ}

theorem front_cut (S : Site V E n) (h : E → ℝ) (d : Fin n → ℝ) (m : ℝ) (f : V → Bool) :
    cross S.front (pack h d (fun _ => m)) f =
      cross S.move h f + (cross S.step d f + if f S.u ≠ f S.a then m else 0) := by
  simp [cross,Site.front,pack,Fintype.sum_sum_type]

omit [DecidableEq V] in
theorem back_cut (S : Site V E n) (h : E → ℝ) (d : Fin n → ℝ) (s t : ℝ) (f : V → Bool) :
    cross S.back (pack h d (fun b : Bool => if b then s else t)) f =
      cross S.g h f + (cross S.step d f +
        ((if f S.u ≠ f S.a then s else 0) + if f S.u ≠ f S.b then t else 0)) := by
  simp [cross,Site.back,pack,Fintype.sum_sum_type,Fintype.sum_bool]

theorem cross_same (h : E → ℝ) {f : V → Bool} (he : f S.a = f S.b) :
    cross S.move h f = cross S.g h f := by
  refine sum_congr rfl (fun e _ => ?_)
  simp only [Site.move]
  split
  · rename_i hv
    rw [hv,he]
  · rfl

theorem cross_paint (S : Site V E n) (h : E → ℝ) (f : V → Bool) (j : Fin n) :
    cross S.g h (S.paint j (f S.b) (f S.b) f) = cross S.move h f := by
  refine sum_congr rfl (fun e _ => ?_)
  simp only [Site.move,S.paint_off _ _ _ _ (S.left e)]
  rcases S.end_cases e with ha | hb | ho
  · simp [ha,Site.paint_a]
  · simp [hb,Ne.symm S.ne,Site.paint_b]
  · simp only [if_neg (show (S.g e).2 ≠ S.a from ho 0),S.paint_off _ _ _ _ ho]

theorem move_paint (S : Site V E n) (h : E → ℝ) (f : V → Bool) (j : Fin n) (z : Bool) :
    cross S.move h (S.paint j z (f S.b) f) = cross S.move h f := by
  refine sum_congr rfl (fun e _ => ?_)
  simp only [Site.move,S.paint_off _ _ _ _ (S.left e)]
  rcases S.end_cases e with ha | hb | ho
  · simp [ha,Site.paint_b]
  · simp [hb,Ne.symm S.ne,Site.paint_b]
  · simp only [if_neg (show (S.g e).2 ≠ S.a from ho 0),S.paint_off _ _ _ _ ho]

omit [Fintype E] in
theorem step_paint (S : Site V E n) (d : Fin n → ℝ) (i : Fin n)
    (x y : Bool) (f : V → Bool) :
    cross S.step d (S.paint i x y f) = if x ≠ y then d i else 0 := by
  unfold cross
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [Site.step,Site.paint_path]
  · intro j _ hj
    rw [S.paint_step _ _ _ _ hj,if_neg (not_not.mpr rfl)]

omit [Fintype E] [DecidableEq V] in
theorem crosses (hd : ∀ i, 0 ≤ d i) {f : V → Bool}
    (ht : f S.a ≠ f S.b) : ∃ i, d i ≤ cross S.step d f := by
  by_contra! hn
  exact ht (path_agrees (fun i => by
    by_contra he
    exact (not_le_of_gt (hn i)) (cross_le hd he)))

theorem tip_cut (S : Site V E n) (w : E → ℝ) (i : Fin (n+1)) :
    cross S.g w (fun v => decide (v = S.p i)) = S.mass w (S.p i) := by
  apply sum_congr rfl
  intro e _
  simp [S.left e i]

theorem first_cut (S : Site V E n) (w : E → ℝ) :
    cross S.move w (fun v => decide (v = S.a)) = 0 := by
  refine sum_eq_zero (fun e _ => ?_)
  have hn : (S.g e).1 ≠ S.a := S.left e 0
  dsimp only [Site.move]
  by_cases he : (S.g e).2 = S.a <;> simp [hn,he,Ne.symm S.ne]

end
end RailFold

/-!
## Cut requirements on the two restored links

For cuts between the tips, each side needs a lower bound on its link weight.
The union of two minimum exterior cuts gives the joint bound.
-/

namespace RailFold
open Finset RailBridge
noncomputable section

open PathSubtour FractionalCuts
variable {V E : Type} {n : ℕ} [DecidableEq V] [Fintype E]
    {S : Site V E n} {h : E → ℝ} {d : Fin n → ℝ} {m : ℝ}

variable (H : ∀ f, Nonconstant f → 2 ≤ cross S.front (pack h d (fun _ => m)) f)

include H in
private theorem prefix_bound (i : Fin n) : 2 ≤ d i + m := by
  let z := fun _ : V => false
  have hh := H (S.paint i true (z S.b) z) ⟨S.a,S.b,by simp [Site.paint_a,Site.paint_b,z]⟩
  rw [front_cut,move_paint,step_paint,S.paint_off _ _ _ _ S.off,S.paint_a] at hh
  simpa [cross,z] using hh

include H in
private theorem common_bound (i : Fin n) (f : V → Bool)
    (he : f S.a = f S.b) (hne : f S.u ≠ f S.b) :
    2 ≤ d i + cross S.g h f := by
  have hh := H (S.paint i (f S.u) (f S.b) f)
    ⟨S.a,S.b,by simpa only [Site.paint_a,Site.paint_b] using hne⟩
  rw [front_cut,move_paint,step_paint,S.paint_off _ _ _ _ S.off,S.paint_a,
    cross_same h he, if_pos hne, if_neg (not_not.mpr rfl),add_zero,add_comm] at hh
  exact hh

private theorem tip_min [Fintype V] (S : Site V E n) (h : E → ℝ)
    (j k : Fin (n+1)) (hne : S.p j ≠ S.p k) :
    ∃ f : V → Bool, f (S.p j) ≠ f S.u ∧ f (S.p k) = f S.u ∧
      cross S.g h f ≤ S.mass h (S.p j) ∧
      ∀ q : V → Bool, q (S.p j) ≠ q S.u → q (S.p k) = q S.u →
        cross S.g h f ≤ cross S.g h q := by
  let B := univ.filter fun f : V → Bool => f (S.p j) ≠ f S.u ∧ f (S.p k) = f S.u
  let t := fun v => decide (v = S.p j)
  have ht : t ∈ B := by simp [B,t,Ne.symm hne,S.off]
  obtain ⟨f,hf,hmin⟩ := exists_min_image B (cross S.g h) ⟨t,ht⟩
  have he := (mem_filter.mp hf).2
  exact ⟨f,he.1,he.2,(hmin t ht).trans_eq (tip_cut S h j),
    fun q hq hq' => hmin q (mem_filter.mpr ⟨mem_univ q,hq,hq'⟩)⟩

/-- The link lower bounds fit the individual contact totals and the common total. -/
theorem link_bounds [Fintype V] (hn : ∀ e, 0 ≤ h e) (hd : ∀ i, 0 ≤ d i) (hm : 0 ≤ m)
    (H : ∀ f, Nonconstant f → 2 ≤ cross S.front (pack h d (fun _ => m)) f) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s ≤ S.mass h S.b ∧ t ≤ S.mass h S.a ∧ s+t ≤ m ∧
      ∀ p q : ℝ, s ≤ p → t ≤ q → p+q=m →
      ∀ f, Nonconstant f → 2 ≤ cross S.back
        (pack h d (fun z : Bool => if z then p else q)) f := by
  obtain ⟨i,_,hmin⟩ := exists_min_image univ d ⟨⟨0,S.pos⟩,mem_univ _⟩
  obtain ⟨f,fa,fb,hA,la⟩ := tip_min S h 0 (Fin.last n) S.ne
  obtain ⟨t,tb,ta,hB,lb⟩ := tip_min S h (Fin.last n) 0 (Ne.symm S.ne)
  change f S.a ≠ f S.u at fa
  change f S.b = f S.u at fb
  change t S.b ≠ t S.u at tb
  change t S.a = t S.u at ta
  have hAB : 2 ≤ d i + (cross S.g h f + cross S.g h t) := by
    refine le_trans (common_bound H i (fun v => (f v != f S.u) || (t v != t S.u)) ?_ ?_)
      (add_le_add le_rfl (cross_union S.g hn f t S.u))
    · simp [Bool.eq_not_of_ne fa,fb,ta,Bool.eq_not_of_ne tb]
    · simp [fb,tb]
  have hu := prefix_bound H i
  have hf := cross_nonneg S.g hn f
  have ht := cross_nonneg S.g hn t
  change cross S.g h f ≤ S.mass h S.a at hA
  change cross S.g h t ≤ S.mass h S.b at hB
  let x := max 0 (2 - d i - cross S.g h f)
  let y := max 0 (2 - d i - cross S.g h t)
  refine ⟨x,y,le_max_left _ _,le_max_left _ _,max_le (by linarith) (by linarith),
    max_le (by linarith) (by linarith),?_,?_⟩
  · dsimp only [x,y]
    rcases le_total 0 (2 - d i - cross S.g h f) with ha|ha <;>
    rcases le_total 0 (2 - d i - cross S.g h t) with hb|hb <;>
      simp only [max_eq_right, max_eq_left,ha,hb] <;> linarith
  intro p q hp hq hpq z hz
  rw [back_cut]
  by_cases he : z S.a = z S.b
  · have h_old := H z hz
    rw [front_cut,cross_same h he,he] at h_old
    rw [he]
    rw [ite_add_ite,add_zero,hpq]
    exact h_old
  obtain ⟨j,hj⟩ := crosses hd he
  have hl := hmin j (mem_univ j)
  by_cases hza : z S.a = z S.u
  · have hzb : z S.b ≠ z S.u := fun hh => he (hza.trans hh.symm)
    rw [if_pos (Ne.symm hzb),if_neg (not_not.mpr hza.symm)]
    linarith only [lb z hzb hza,(le_max_right _ _).trans hq,hj,hl]
  · have hzb : z S.b = z S.u :=
      (Bool.eq_not_of_ne (Ne.symm he)).trans (Bool.eq_not_of_ne (Ne.symm hza)).symm
    rw [if_neg (not_not.mpr hzb.symm),if_pos (Ne.symm hza)]
    linarith only [la z hza hzb,(le_max_right _ _).trans hp,hj,hl]

#print axioms link_bounds

end
end RailFold
