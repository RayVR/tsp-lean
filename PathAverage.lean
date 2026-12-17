import AnchorTree
import PathMinimum
import TightConditioning
import TripleMoments

namespace PathAverage
open Finset FractionalCuts LiftedSubtour TripleMoments PathMinimum TreeBalance TSPRealTours

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {m : Finset (V × V) → ℝ} {c : V → V → ℝ}

/-- Mean minimum path cost for the two incident cut edges. -/
noncomputable def mean (m : Finset (V × V) → ℝ) (c : V → V → ℝ) (A : Finset V) : ℝ :=
  off m (A ×ˢ Aᶜ) (fun p q => best c A p.1 q.1)

/-- The contribution of the internal edges to the linear objective. -/
noncomputable def inside (m : Finset (V × V) → ℝ) (c : V → V → ℝ) (A : Finset V) : ℝ :=
  (1 / 2 : ℝ) * crossWeight (fun u v => m {(u,v)} * c u v) A A

theorem inside_union (h : Signed 2 m) (hc : ∀ u v, c u v = c v u)
    {A B : Finset V} (hd : Disjoint A B) :
    inside m c (A ∪ B) = inside m c A + inside m c B +
      ∑ z ∈ A ×ˢ B, m {z} * c z.1 z.2 := by
  have hs : ∀ u v, m {(u,v)} * c u v = m {(v,u)} * c v u := by
    intro u v
    rw [h.base.symm u v,hc u v]
  unfold inside
  rw [crossWeight_union_left hd,crossWeight_union_right hd,crossWeight_union_right hd,
    crossWeight_symm hs B A,crossWeight_eq_sum_product _ A B]
  ring

theorem inside_singleton (h : Signed 2 m) (v : V) :
    inside m c {v} = 0 := by
  simp [inside,crossWeight,h.base.diag]

omit [DecidableEq V] in
theorem inside_univ (m : Finset (V × V) → ℝ) (c : V → V → ℝ) :
    inside m c univ = objective c (fun u v => m {(u,v)}) := by
  simp [inside,crossWeight,objective,mul_comm]

private theorem pair_swap (h : Signed 2 m) (Y : Finset (V × V)) (A B : Finset V)
    (f : V → V → ℝ) :
    pair m Y (B ×ˢ A) (fun y z => f y.1 z.1) =
    pair m Y (A ×ˢ B) (fun y z => f y.1 z.2) := by
  unfold pair
  refine sum_congr rfl fun y _ => ?_
  rw [sum_product_right,sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  dsimp only
  have he : m {y,(v,u)} = m {y,(u,v)} := by
    rw [Finset.pair_comm y (v,u),Finset.pair_comm y (u,v)]
    exact (h.positive {y} (by simp)).symm v u
  rw [he]

/-- A binary join needs only the three local edge groups.
The same three-edge moments give the pair distributions at all three cuts. -/
theorem mean_union_le (h : Signed 2 m) (hc : ∀ u v, c u v = c v u)
    {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hp : A ∪ B ≠ univ)
    (hA : cutWeight (fun u v => m {(u,v)}) A = 2)
    (hB : cutWeight (fun u v => m {(u,v)}) B = 2)
    (hU : cutWeight (fun u v => m {(u,v)}) (A ∪ B) = 2) :
    mean m c (A ∪ B) ≤ mean m c A + mean m c B +
      ∑ z ∈ A ×ˢ B, m {z} * c z.1 z.2 := by
  let K := (A ∪ B)ᶜ
  let X := A ×ˢ K
  let Y := B ×ˢ K
  let Z := A ×ˢ B
  have hAK : Disjoint A K := disjoint_left.mpr fun _ hu hk =>
    mem_compl.mp hk (mem_union_left _ hu)
  have hBK : Disjoint B K := disjoint_left.mpr fun _ hv hk =>
    mem_compl.mp hk (mem_union_right _ hv)
  have hpart : IsPartition3 A B K := ⟨hd,hAK,hBK,sup_compl_eq_top⟩
  have hs := fun S hS => h.three_sides ha hb hd hp hA hB hU (S := S) hS
  have hX : GroupEq m X := by
    intro S hS
    simpa only [crossWeight_eq_sum_product] using (hs S hS).2.1
  have hY : GroupEq m Y := by
    intro S hS
    simpa only [crossWeight_eq_sum_product] using (hs S hS).2.2
  have hZ : GroupEq m Z := by
    intro S hS
    simpa only [crossWeight_eq_sum_product] using (hs S hS).1
  have hZ' : GroupEq m (B ×ˢ A) := by
    intro S hS
    have he := (hs S hS).1
    rw [crossWeight_symm (h.positive S hS).symm,crossWeight_eq_sum_product] at he
    exact he
  have hm := fun S hS => (h.positive S hS).nonneg_q
  have hparent : mean m c (A ∪ B) = pair m X Y (fun x y => best c (A ∪ B) x.1 y.1) := by
    rw [mean,union_product]
    exact off_union_eq_pair m X Y (disjoint_product.mpr (.inl hd)) hX hY hm _
      (fun p _ q _ => best_symm c hc _ p.1 q.1)
  have hleft : mean m c A = pair m X Z (fun x z => best c A x.1 z.1) := by
    rw [mean,← hpart.union_right_eq_compl,union_comm B K,product_union]
    exact off_union_eq_pair m X Z (disjoint_product.mpr (.inr hBK.symm)) hX hZ hm _
      (fun p _ q _ => best_symm c hc _ p.1 q.1)
  have hright : mean m c B = pair m Y Z (fun y z => best c B y.1 z.2) := by
    rw [mean,← hpart.symm12.union_right_eq_compl,union_comm A K,product_union,
      ← pair_swap h Y A B (best c B)]
    exact off_union_eq_pair m Y _ (disjoint_product.mpr (.inr hAK.symm)) hY hZ' hm _
      (fun p _ q _ => best_symm c hc _ p.1 q.1)
  rw [hparent,hleft,hright]
  refine pair_le_add_add_sum m X Y Z hX hY hZ h.nonneg _ _ _ (fun z => c z.1 z.2) ?_
  intro x hx y hy z hz
  rw [best_symm c hc B y.1 z.2,add_right_comm]
  exact best_union_le c hd (mem_product.mp hx).1 (mem_product.mp hz).1
    (mem_product.mp hz).2 (mem_product.mp hy).1

/-- On a binary subtree, the internal cost bounds the mean path minimum. -/
theorem mean_le_inside (h : Signed 2 m) (hc : ∀ u v, c u v = c v u) (t : BinTree V)
    (ht : t.DisjointSubtrees) (hp : t.leaves ≠ univ)
    (hF : ∀ A ∈ t.subtrees, A.Nonempty → cutWeight (fun u v => m {(u,v)}) A = 2) :
    mean m c t.leaves ≤ inside m c t.leaves := by
  induction t with
  | leaf v =>
    rw [BinTree.leaves,inside_singleton h,mean,off]
    have hz : ∀ p ∈ ({v} : Finset V) ×ˢ {v}ᶜ, p.1 = v :=
      fun _ hp => mem_singleton.mp (mem_product.mp hp).1
    apply le_of_eq
    rw [← mul_zero (1 / 2 : ℝ)]
    congr 1
    refine sum_eq_zero fun p hP => sum_eq_zero fun q hQ => ?_
    rw [hz p hP,hz q (mem_of_mem_erase hQ),best_singleton,mul_zero]
  | node l r il ir =>
    obtain ⟨hd,hl,hr⟩ := ht
    rw [BinTree.leaves] at hp ⊢
    rw [BinTree.subtrees] at hF
    have hL := fun A hA => hF A (mem_insert_of_mem (mem_union_left _ hA))
    have hR := fun A hA => hF A (mem_insert_of_mem (mem_union_right _ hA))
    have hpl : l.leaves ≠ univ := fun e => hp (by ext; simp [e])
    have hpr : r.leaves ≠ univ := fun e => hp (by ext; simp [e])
    have hU := hF _ (mem_insert_self _ _) (l.leaves_nonempty.mono subset_union_left)
    rw [inside_union h hc hd]
    exact (mean_union_le h hc l.leaves_nonempty r.leaves_nonempty hd hp
      (hL _ l.leaves_mem_subtrees l.leaves_nonempty)
      (hR _ r.leaves_mem_subtrees r.leaves_nonempty) hU).trans
        (add_le_add (add_le_add (il hl hpl hL) (ir hr hpr hR)) le_rfl)

/-- Level two gives the exact tour bound when each proper binary cut has weight two.
The costs can be negative. No triangle inequality is necessary. -/
theorem exists_tour_le [Nontrivial V] (h : Signed 2 m) (hc : ∀ u v, c u v = c v u)
    (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (hF : ∀ A ∈ T.sides, A.Nonempty → A ≠ univ → cutWeight (fun u v => m {(u,v)}) A = 2)
    (r : V) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ objective c (fun u v => m {(u,v)}) := by
  obtain ⟨t,ht,he,hs⟩ := T.at_anchor hT hu r
  let C := t.leaves
  let R := C ×ˢ Cᶜ
  have hproper : C ≠ univ := by
    intro heq
    have hr : r ∈ C := heq.symm ▸ mem_univ _
    exact not_mem_erase r univ (he ▸ hr)
  have hside : ∀ A ∈ t.subtrees, A.Nonempty → cutWeight (fun u v => m {(u,v)}) A = 2 := by
    intro A hA hne
    refine hF A (hs hA) hne (fun heq => hproper ?_)
    exact Subset.antisymm (subset_univ _) (heq ▸ BinTree.subset_leaves_of_mem_subtrees hA)
  have htight := hside _ t.leaves_mem_subtrees t.leaves_nonempty
  have htot : ∑ p ∈ R, m {p} = 2 := by
    simpa only [cutWeight,crossWeight_eq_sum_product] using htight
  have hdeg : ∀ p ∈ R, ∑ q ∈ R, m {p,q} = 2 * m {p} := by
    intro p _
    have hcond := h.tight t.leaves_nonempty hproper htight (S := {p}) (by simp)
    rw [cutWeight,crossWeight_eq_sum_product] at hcond
    refine Eq.trans ?_ hcond
    exact sum_congr rfl fun q _ => congrArg m (Finset.pair_comm _ _)
  let F := fun p q : V × V => best c C p.1 q.1 + (c p.1 p.2 + c q.1 q.2)
  obtain ⟨p,hp,q,hq,_,hcost⟩ := exists_pair_le_off m R hdeg htot
    (fun p _ q _ _ => (h.positive {q} (by simp)).nonneg_x p.1 p.2) F
  have hcc : Cᶜ = {r} := by simp [C,he,compl_erase]
  have hoff : off m R F ≤ objective c (fun u v => m {(u,v)}) := by
    have hadd : off m R F = mean m c C +
        off m R (fun p q => c p.1 p.2 + c q.1 q.2) := by
      simp only [mean,off,R,F,mul_add,sum_add_distrib]
    rw [hadd,off_add m R hdeg (fun p => c p.1 p.2),← inside_univ,← show C ∪ Cᶜ = univ
      from sup_compl_eq_top,inside_union h hc disjoint_compl_right]
    rw [show inside m c Cᶜ = 0 by rw [hcc,inside_singleton h],add_zero]
    exact add_le_add (mean_le_inside h hc t ht hproper hside) le_rfl
  have hpr : p.2 = r := mem_singleton.mp (hcc ▸ (mem_product.mp hp).2)
  have hqr : q.2 = r := mem_singleton.mp (hcc ▸ (mem_product.mp hq).2)
  obtain ⟨l,hl,hbound⟩ := exists_tour_le_best c (a := p.1) (b := q.1) he
  refine ⟨l,hl,hbound.trans (le_trans ?_ (hcost.trans hoff))⟩
  dsimp only [F,C]
  rw [hpr,hqr,hc r p.1]
  exact le_of_eq (by ring)

#print axioms mean_union_le
#print axioms mean_le_inside
#print axioms exists_tour_le

end PathAverage
