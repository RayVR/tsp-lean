import PrismGap

namespace PrismRatio
open Finset TreeBalance TreeBalance.BinTree LaminarHeights PrismGap PrismPoint
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The number of tree clusters that contain a leaf. -/
def depth (t : BinTree I) (x : I) : ℕ := (above t.subtrees {x}).card

omit [Fintype I] in
theorem depth_node_left {l r : BinTree I} (hd : Disjoint l.leaves r.leaves)
    {x : I} (hx : x ∈ l.leaves) : depth (.node l r) x = depth l x + 1 := by
  unfold depth above
  rw [subtrees, filter_insert, if_pos]
  · rw [card_insert_of_not_mem]
    · congr 1
      have he :
          (l.subtrees ∪ r.subtrees).filter (fun Q => {x} ⊆ Q) =
            l.subtrees.filter (fun Q => {x} ⊆ Q) := by
        apply Finset.ext
        intro P
        simp only [mem_filter, mem_union, singleton_subset_iff]
        constructor
        · rintro ⟨hp | hp, hxP⟩
          · exact ⟨hp, hxP⟩
          · exact (Finset.disjoint_left.mp hd hx
              (subset_leaves_of_mem_subtrees hp hxP)).elim
        · exact fun h => ⟨Or.inl h.1, h.2⟩
      exact congrArg card he
    · intro h
      exact parent_not_in_children hd (mem_filter.mp h).1
  · exact singleton_subset_iff.mpr (mem_union_left _ hx)

omit [Fintype I] in
theorem depth_node_right {l r : BinTree I} (hd : Disjoint l.leaves r.leaves)
    {x : I} (hx : x ∈ r.leaves) : depth (.node l r) x = depth r x + 1 := by
  unfold depth above
  rw [subtrees, filter_insert, if_pos]
  · rw [card_insert_of_not_mem]
    · congr 1
      have he :
          (l.subtrees ∪ r.subtrees).filter (fun Q => {x} ⊆ Q) =
            r.subtrees.filter (fun Q => {x} ⊆ Q) := by
        apply Finset.ext
        intro P
        simp only [mem_filter, mem_union, singleton_subset_iff]
        constructor
        · rintro ⟨hp | hp, hxP⟩
          · exact (Finset.disjoint_left.mp hd
              (subset_leaves_of_mem_subtrees hp hxP) hx).elim
          · exact ⟨hp, hxP⟩
        · exact fun h => ⟨Or.inr h.1, h.2⟩
      exact congrArg card he
    · intro h
      exact parent_not_in_children hd (mem_filter.mp h).1
  · exact singleton_subset_iff.mpr (mem_union_right _ hx)

omit [Fintype I] in
@[simp] theorem depth_leaf (i : I) : depth (.leaf i) i = 1 := by
  have he : above (BinTree.leaf i).subtrees {i} = {{i}} := by
    ext Q
    simp only [above,subtrees,mem_filter,mem_singleton]
    constructor
    · rintro ⟨rfl,_⟩
      rfl
    · rintro rfl
      exact ⟨rfl,subset_rfl⟩
  rw [depth,he,card_singleton]

omit [Fintype I] in
/-- A power-sized finite set has a binary tree with one leaf depth. -/
theorem exists_uniform_tree (S : Finset I) (d : ℕ) (hc : S.card = 2^d) :
    ∃ t : BinTree I, t.DisjointSubtrees ∧ t.leaves = S ∧
      ∀ i ∈ S, depth t i = d+1 := by
  induction d generalizing S with
  | zero =>
      rw [pow_zero] at hc
      obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      refine ⟨.leaf i,trivial,rfl,?_⟩
      intro j hj
      rw [mem_singleton] at hj
      subst j
      exact depth_leaf i
  | succ d ih =>
      have hhalf : 2^d ≤ S.card := by
        rw [hc,Nat.two_pow_succ]
        omega
      obtain ⟨A,hAS,hAc⟩ := exists_subset_card_eq hhalf
      let B := S \ A
      have hBc : B.card = 2^d := by
        change (S \ A).card = 2^d
        rw [card_sdiff hAS,hc,Nat.two_pow_succ,hAc]
        omega
      obtain ⟨l,hl,hll,hld⟩ := ih A hAc
      obtain ⟨r,hr,hrl,hrd⟩ := ih B hBc
      have hAB : A ∪ B = S := union_sdiff_of_subset hAS
      refine ⟨.node l r,?_,?_,?_⟩
      · exact ⟨by rw [hll,hrl]; exact disjoint_sdiff,hl,hr⟩
      · rw [leaves,hll,hrl,hAB]
      · intro i hi
        rw [← hAB,mem_union] at hi
        rcases hi with hi | hi
        · rw [depth_node_left (by rw [hll,hrl]; exact disjoint_sdiff)
              (by rwa [hll]),hld i hi]
        · rw [depth_node_right (by rw [hll,hrl]; exact disjoint_sdiff)
              (by rwa [hrl]),hrd i hi]

omit [Fintype I] in
/-- A set between adjacent powers of two has two adjacent leaf depths. -/
theorem exists_near_uniform_tree (S : Finset I) (d : ℕ)
    (hlo : 2^d ≤ S.card) (hhi : S.card ≤ 2^(d+1)) :
    ∃ t : BinTree I, t.DisjointSubtrees ∧ t.leaves = S ∧
      ∀ i ∈ S, depth t i = d+1 ∨ depth t i = d+2 := by
  induction d generalizing S with
  | zero =>
      norm_num at hhi ⊢
      have hc : S.card = 1 ∨ S.card = 2 := by omega
      rcases hc with hc | hc
      · obtain ⟨i,rfl⟩ := card_eq_one.mp hc
        refine ⟨.leaf i,trivial,rfl,?_⟩
        intro j hj
        rw [mem_singleton] at hj
        subst j
        left
        exact depth_leaf i
      · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
        have hd : Disjoint ({i} : Finset I) {j} := disjoint_singleton.mpr hij
        refine ⟨.node (.leaf i) (.leaf j),⟨hd,trivial,trivial⟩,rfl,?_⟩
        intro q hq
        rw [mem_insert,mem_singleton] at hq
        rcases hq with hqi | hqj
        · right
          rw [hqi,depth_node_left hd (mem_singleton_self i),depth_leaf]
        · right
          rw [hqj,depth_node_right hd (mem_singleton_self j),depth_leaf]
  | succ d ih =>
      have hpow1 : 2^(d+1) = 2^d + 2^d := Nat.two_pow_succ d
      have hpow2 : 2^(d+2) = 2^(d+1) + 2^(d+1) := by
        simpa [Nat.add_assoc] using Nat.two_pow_succ (d+1)
      have hhalf : S.card / 2 ≤ S.card := Nat.div_le_self _ _
      obtain ⟨A,hAS,hAc⟩ := exists_subset_card_eq hhalf
      let B := S \ A
      have hBc : B.card = S.card - S.card / 2 := by
        change (S \ A).card = _
        rw [card_sdiff hAS,hAc]
      have hAlow : 2^d ≤ A.card := by rw [hAc]; omega
      have hAhigh : A.card ≤ 2^(d+1) := by rw [hAc]; omega
      have hBlow : 2^d ≤ B.card := by rw [hBc]; omega
      have hBhigh : B.card ≤ 2^(d+1) := by rw [hBc]; omega
      obtain ⟨l,hl,hll,hld⟩ := ih A hAlow hAhigh
      obtain ⟨r,hr,hrl,hrd⟩ := ih B hBlow hBhigh
      have hAB : A ∪ B = S := union_sdiff_of_subset hAS
      refine ⟨.node l r,?_,?_,?_⟩
      · exact ⟨by rw [hll,hrl]; exact disjoint_sdiff,hl,hr⟩
      · rw [leaves,hll,hrl,hAB]
      · intro i hi
        rw [← hAB,mem_union] at hi
        rcases hi with hi | hi
        · rw [depth_node_left (by rw [hll,hrl]; exact disjoint_sdiff)
              (by rwa [hll])]
          rcases hld i hi with h | h <;> omega
        · rw [depth_node_right (by rw [hll,hrl]; exact disjoint_sdiff)
              (by rwa [hrl])]
          rcases hrd i hi with h | h <;> omega

/-- Prism expansion adds two or three levels below each base leaf. -/
private theorem depth_prismBlock (i : I) (j : Fin 3) (b : Bool) :
    depth (prismBlock i) (i,(j,b)) = if j = 2 then 3 else 4 := by
  have ht : (prismBlock i).DisjointSubtrees := by
    simpa [prismExpand] using
      (prismExpand_disjointSubtrees (t := BinTree.leaf i) (by trivial))
  rcases ht with ⟨hroot,⟨hdouble,hch0,hch1⟩,hch2⟩
  have hch (j : Fin 3) :
      Disjoint (BinTree.leaf (i,j,false)).leaves (BinTree.leaf (i,j,true)).leaves := by
    simp [leaves]
  unfold prismBlock prismCherry at hroot hdouble ⊢
  fin_cases j <;> cases b
  all_goals
    simp only [Fin.isValue,if_false,if_true]
  · rw [depth_node_left hroot,depth_node_left hdouble,depth_node_left (hch 0)]
    all_goals simp [leaves,depth_leaf]
  · rw [depth_node_left hroot,depth_node_left hdouble,depth_node_right (hch 0)]
    all_goals simp [leaves,depth_leaf]
  · rw [depth_node_left hroot,depth_node_right hdouble,depth_node_left (hch 1)]
    all_goals simp [leaves,depth_leaf]
  · rw [depth_node_left hroot,depth_node_right hdouble,depth_node_right (hch 1)]
    all_goals simp [leaves,depth_leaf]
  · rw [depth_node_right hroot,depth_node_left (hch 2)]
    all_goals simp [leaves,depth_leaf]
  · rw [depth_node_right hroot,depth_node_right (hch 2)]
    all_goals simp [leaves,depth_leaf]

/-- Prism expansion adds two or three levels below each base leaf. -/
theorem depth_prismExpand {t : BinTree I} (ht : t.DisjointSubtrees)
    {i : I} (hi : i ∈ t.leaves) (j : Fin 3) (b : Bool) :
    depth t.prismExpand (i,(j,b)) = depth t i + if j = 2 then 2 else 3 := by
  induction t with
  | leaf q =>
      simp only [leaves,mem_singleton] at hi
      subst i
      rw [prismExpand,depth_prismBlock]
      rw [depth_leaf]
      split <;> omega
  | node l r ihl ihr =>
      rcases ht with ⟨hd,hl,hr⟩
      have hdexp : Disjoint l.prismExpand.leaves r.prismExpand.leaves := by
        rw [prismExpand_leaves,prismExpand_leaves,disjoint_left]
        intro v hvl hvr
        simp only [mem_filter,mem_univ,true_and] at hvl hvr
        exact Finset.disjoint_left.mp hd hvl hvr
      simp only [leaves,mem_union] at hi
      rcases hi with hi | hi
      · have hv : (i,(j,b)) ∈ l.prismExpand.leaves := by
          rw [prismExpand_leaves]
          simp [hi]
        rw [prismExpand,depth_node_left hdexp hv,ihl hl hi,depth_node_left hd hi]
        omega
      · have hv : (i,(j,b)) ∈ r.prismExpand.leaves := by
          rw [prismExpand_leaves]
          simp [hi]
        rw [prismExpand,depth_node_right hdexp hv,ihr hr hi,depth_node_right hd hi]
        omega

/-- Root removal decreases each expanded leaf depth by one. -/
theorem family_depth {t : BinTree I} (hc : t.leaves = univ) (v : V I) :
    (above (family t) {v}).card + 1 = depth t.prismExpand v := by
  unfold family depth above
  rw [filter_erase]
  have hm : univ ∈ t.prismExpand.subtrees.filter (fun Q => {v} ⊆ Q) := by
    rw [mem_filter]
    exact ⟨by rw [← prismExpand_leaves_univ hc]; exact leaves_mem_subtrees _,subset_univ _⟩
  rw [card_erase_of_mem hm]
  have hp : 0 < (t.prismExpand.subtrees.filter (fun Q => {v} ⊆ Q)).card :=
    card_pos.mpr ⟨univ,hm⟩
  omega

private theorem family_card {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) : (family t).card = 12 * Fintype.card I - 2 := by
  unfold family
  rw [card_erase_of_mem]
  · have h := subtrees_card t.prismExpand (prismExpand_disjointSubtrees ht)
    rw [prismExpand_leaves_univ hc,card_univ,Fintype.card_prod,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
    omega
  · rw [← prismExpand_leaves_univ hc]
    exact leaves_mem_subtrees _

/-- Two adjacent depth values give two units of padding for each prism. -/
theorem padding_sum_of_depths (t : BinTree I) (h : ℕ)
    (hd : ∀ v : V I, (above (family t) {v}).card =
      if v.2.1 = 2 then h else h + 1) :
    ∑ v : V I, (padding (family t) v : ℝ) = 2 * Fintype.card I := by
  by_cases hI : Nonempty I
  swap
  · letI : IsEmpty I := not_nonempty_iff.mp hI
    have hz : Fintype.card I = 0 := Fintype.card_eq_zero
    simp [hz]
  letI := hI
  have hs : univ.sup (fun v : V I => (above (family t) {v}).card) = h+1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro v _
      rw [hd]
      split <;> omega
    · obtain ⟨i⟩ := ‹Nonempty I›
      have hz : (0 : Fin 3) ≠ 2 := by decide
      calc
        h+1 = (above (family t) {(i,(0,false))}).card := by
          rw [hd,if_neg hz]
        _ ≤ univ.sup (fun v : V I => (above (family t) {v}).card) :=
          le_sup (f := fun v : V I => (above (family t) {v}).card)
            (show (i,(0,false)) ∈ univ by simp)
  have hp : ∀ v : V I, padding (family t) v = if v.2.1 = 2 then 1 else 0 := by
    intro v
    rw [padding,hs,hd]
    split <;> omega
  calc
    ∑ v : V I, (padding (family t) v : ℝ) =
        ∑ i : I, ∑ a : Fin 3, ∑ b : Bool,
          (padding (family t) (i,(a,b)) : ℝ) := by
      rw [Fintype.sum_prod_type]
      congr 1
      funext i
      rw [Fintype.sum_prod_type]
    _ = ∑ _i : I, (2 : ℝ) := by
      apply sum_congr rfl
      intro i _
      norm_num [hp,Fin.sum_univ_succ,Fin.reduceFinMk,Fin.val_succ]
    _ = 2 * Fintype.card I := by simp; ring

/-- Equal leaf depths give two padding units for each prism. -/
theorem padding_sum_of_uniform_depth (t : BinTree I) (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) (d : ℕ) (hd : ∀ i : I, depth t i = d) :
    ∑ v : V I, (padding (family t) v : ℝ) = 2 * Fintype.card I := by
  apply padding_sum_of_depths t (d+1)
  rintro ⟨i,j,b⟩
  have hi : i ∈ t.leaves := by rw [hc]; simp
  have he := family_depth hc (i,(j,b))
  rw [depth_prismExpand ht hi,hd] at he
  by_cases hj : j = 2 <;> simp [hj] at he ⊢ <;> omega

/-- Two adjacent leaf depths add at most eight padding units for each prism. -/
theorem padding_sum_of_near_uniform_depth (t : BinTree I) (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) (d : ℕ)
    (hd : ∀ i : I, depth t i = d+1 ∨ depth t i = d+2) :
    ∑ v : V I, (padding (family t) v : ℝ) ≤ 8 * Fintype.card I := by
  have hs : univ.sup (fun v : V I => (above (family t) {v}).card) ≤ d+4 := by
    apply Finset.sup_le
    rintro ⟨i,j,b⟩ _
    have hi : i ∈ t.leaves := by rw [hc]; simp
    have he := family_depth hc (i,(j,b))
    rw [depth_prismExpand ht hi] at he
    rcases hd i with hid | hid <;> rw [hid] at he
    all_goals by_cases hj : j = 2 <;> simp [hj] at he ⊢ <;> omega
  have hp : ∀ v : V I, padding (family t) v ≤ if v.2.1 = 2 then 2 else 1 := by
    rintro ⟨i,j,b⟩
    have hi : i ∈ t.leaves := by rw [hc]; simp
    have he := family_depth hc (i,(j,b))
    rw [depth_prismExpand ht hi] at he
    rcases hd i with hid | hid <;> rw [hid] at he
    all_goals
      by_cases hj : j = 2
      · subst j
        rw [if_pos rfl]
        unfold padding
        simp at he
        apply Nat.sub_le_iff_le_add.mpr
        omega
      · rw [if_neg hj]
        unfold padding
        simp [hj] at he
        apply Nat.sub_le_iff_le_add.mpr
        omega
  calc
    ∑ v : V I, (padding (family t) v : ℝ) ≤
        ∑ i : I, ∑ j : Fin 3, ∑ b : Bool,
          (if j = 2 then (2 : ℝ) else 1) := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro i _
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun j _ => sum_le_sum fun b _ => by
        exact_mod_cast hp (i,(j,b))
    _ = 8 * Fintype.card I := by
      norm_num [Fin.sum_univ_succ,Fin.reduceFinMk,Fin.val_succ,
        show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
      ring

/-- The padding equation gives the exact LP value and tour value. -/
theorem exact_gap_of_padding {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ)
    (hpad : ∑ v : V I, (padding (family t) v : ℝ) = 2 * Fintype.card I) :
    (∃ y, FractionalCuts.IsLPOptimum (cost t) y ∧
      FractionalCuts.objective (cost t) y = 87 * Fintype.card I - 12) ∧
    (∃ r l, TSPRealTours.IsTour r l ∧
      (∀ a m, TSPRealTours.IsTour a m →
        TSPRealTours.pathCost (cost t) r l r ≤ TSPRealTours.pathCost (cost t) a m a) ∧
      TSPRealTours.pathCost (cost t) r l r = 88 * Fintype.card I - 12) := by
  have hbase : baseline t = 84 * Fintype.card I - 12 := by
    letI : Nonempty I := by
      obtain ⟨i,hi⟩ := t.leaves_nonempty
      exact ⟨i⟩
    have hk : 0 < Fintype.card I := Fintype.card_pos
    have h2 : 2 ≤ 12 * Fintype.card I := by omega
    unfold baseline
    rw [family_card ht hc,hpad]
    push_cast [Nat.cast_sub h2]
    ring
  obtain ⟨sigma,r,l,ho,hLP,hT,hTour⟩ := sharp ht hc
  refine ⟨⟨x sigma,ho,?_⟩,⟨(r,0,false),PrismTour.expand r l,hT,?_,?_⟩⟩
  · rw [hLP,hbase]
    ring
  · intro a m hm
    exact hTour.le.trans (tour_lower hc hm)
  · rw [hTour,hbase]
    ring

/-- A uniform-depth tree gives exact LP and tour values. -/
theorem exact_gap_of_uniform_depth {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) (d : ℕ) (hd : ∀ i : I, depth t i = d) :
    (∃ y, FractionalCuts.IsLPOptimum (cost t) y ∧
      FractionalCuts.objective (cost t) y = 87 * Fintype.card I - 12) ∧
    (∃ r l, TSPRealTours.IsTour r l ∧
      (∀ a m, TSPRealTours.IsTour a m →
        TSPRealTours.pathCost (cost t) r l r ≤ TSPRealTours.pathCost (cost t) a m a) ∧
      TSPRealTours.pathCost (cost t) r l r = 88 * Fintype.card I - 12) :=
  exact_gap_of_padding ht hc (padding_sum_of_uniform_depth t ht hc d hd)

/-- All power-sized index types have the 88 to 87 prism gap. -/
theorem power_gap (d : ℕ) (hc : Fintype.card I = 2^d) :
    ∃ t : BinTree I, t.DisjointSubtrees ∧ t.leaves = univ ∧
      (∃ y, FractionalCuts.IsLPOptimum (cost t) y ∧
        FractionalCuts.objective (cost t) y = 87 * Fintype.card I - 12) ∧
      (∃ r l, TSPRealTours.IsTour r l ∧
        (∀ a m, TSPRealTours.IsTour a m →
          TSPRealTours.pathCost (cost t) r l r ≤ TSPRealTours.pathCost (cost t) a m a) ∧
        TSPRealTours.pathCost (cost t) r l r = 88 * Fintype.card I - 12) := by
  obtain ⟨t,ht,htl,hd⟩ := exists_uniform_tree (univ : Finset I) d (by simpa using hc)
  refine ⟨t,ht,htl,?_⟩
  exact exact_gap_of_uniform_depth ht htl (d+1) (fun i => hd i (mem_univ i))

/-- The power-sized construction has an optimal tour and the 88 to 87 ratio. -/
theorem power_ratio (d : ℕ) (hc : Fintype.card I = 2^d) :
    ∃ t : BinTree I, ∃ y r l,
      t.DisjointSubtrees ∧ t.leaves = univ ∧
      FractionalCuts.IsLPOptimum (cost t) y ∧ TSPRealTours.IsTour r l ∧
      (∀ a m, TSPRealTours.IsTour a m →
        TSPRealTours.pathCost (cost t) r l r ≤ TSPRealTours.pathCost (cost t) a m a) ∧
      FractionalCuts.objective (cost t) y = 87 * Fintype.card I - 12 ∧
      TSPRealTours.pathCost (cost t) r l r = 88 * Fintype.card I - 12 ∧
      88 * FractionalCuts.objective (cost t) y ≤
        87 * TSPRealTours.pathCost (cost t) r l r := by
  obtain ⟨t,ht,htl,⟨y,hLP,hLPval⟩,⟨r,l,hTour,hopt,hTourval⟩⟩ := power_gap d hc
  refine ⟨t,y,r,l,ht,htl,hLP,hTour,hopt,hLPval,hTourval,?_⟩
  rw [hLPval,hTourval]
  linarith

/-- Adjacent-power limits give the constant 124 to 123 ratio. -/
theorem near_uniform_ratio (d : ℕ) (hlo : 2^d ≤ Fintype.card I)
    (hhi : Fintype.card I ≤ 2^(d+1)) :
    ∃ t : BinTree I, ∃ y r l,
      t.DisjointSubtrees ∧ t.leaves = univ ∧
      FractionalCuts.IsLPOptimum (cost t) y ∧ TSPRealTours.IsTour r l ∧
      (∀ a m, TSPRealTours.IsTour a m →
        TSPRealTours.pathCost (cost t) r l r ≤ TSPRealTours.pathCost (cost t) a m a) ∧
      FractionalCuts.objective (cost t) y ≤ 123 * Fintype.card I - 12 ∧
      124 * FractionalCuts.objective (cost t) y ≤
        123 * TSPRealTours.pathCost (cost t) r l r := by
  obtain ⟨t,ht,htl,hd⟩ := exists_near_uniform_tree (univ : Finset I) d
    (by simpa using hlo) (by simpa using hhi)
  have hpad := padding_sum_of_near_uniform_depth t ht htl d (fun i => hd i (mem_univ i))
  have hbase : baseline t ≤ 120 * Fintype.card I - 12 := by
    have hk : 0 < Fintype.card I := by
      have hp : 0 < 2^d := pow_pos (by omega) _
      omega
    have h2 : 2 ≤ 12 * Fintype.card I := by omega
    unfold baseline
    rw [family_card ht htl]
    push_cast [Nat.cast_sub h2]
    linarith
  obtain ⟨sigma,q,blocks,hLP,hLPval,hTour,hTourval⟩ := sharp ht htl
  let r : V I := (q,0,false)
  let l : List (V I) := PrismTour.expand q blocks
  have hLPbound : FractionalCuts.objective (cost t) (x sigma) ≤
      123 * Fintype.card I - 12 := by
    rw [hLPval]
    linarith
  have hopt : ∀ a m, TSPRealTours.IsTour a m →
      TSPRealTours.pathCost (cost t) r l r ≤ TSPRealTours.pathCost (cost t) a m a := by
    intro a m hm
    exact hTourval.le.trans (tour_lower htl hm)
  refine ⟨t,x sigma,r,l,ht,htl,hLP,hTour,hopt,hLPbound,?_⟩
  change 124 * FractionalCuts.objective (cost t) (x sigma) ≤
    123 * TSPRealTours.pathCost (cost t) (q,0,false)
      (PrismTour.expand q blocks) (q,0,false)
  rw [hLPval,hTourval]
  linarith

/-- All nonempty finite index types have the constant 124 to 123 ratio. -/
theorem finite_ratio [Nonempty I] :
    ∃ t : BinTree I, ∃ y r l,
      t.DisjointSubtrees ∧ t.leaves = univ ∧
      FractionalCuts.IsLPOptimum (cost t) y ∧ TSPRealTours.IsTour r l ∧
      (∀ a m, TSPRealTours.IsTour a m →
        TSPRealTours.pathCost (cost t) r l r ≤ TSPRealTours.pathCost (cost t) a m a) ∧
      FractionalCuts.objective (cost t) y ≤ 123 * Fintype.card I - 12 ∧
      124 * FractionalCuts.objective (cost t) y ≤
        123 * TSPRealTours.pathCost (cost t) r l r := by
  have hk : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  apply near_uniform_ratio (Nat.log2 (Fintype.card I))
  · exact Nat.log2_self_le hk
  · exact Nat.le_of_lt ((Nat.log2_lt hk).mp (Nat.lt_succ_self _))

/-- The minimum ratio from the exact values is 88 to 87. -/
theorem ratio_of_padding {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ)
    (hpad : ∑ v : V I, (padding (family t) v : ℝ) = 2 * Fintype.card I) :
    ∃ y r l, FractionalCuts.IsLPOptimum (cost t) y ∧ TSPRealTours.IsTour r l ∧
      88 * FractionalCuts.objective (cost t) y ≤
        87 * TSPRealTours.pathCost (cost t) r l r := by
  obtain ⟨⟨y,hy,hLP⟩,⟨r,l,hT,_ho,hTour⟩⟩ := exact_gap_of_padding ht hc hpad
  exact ⟨y,r,l,hy,hT,by rw [hLP,hTour]; linarith⟩

#print axioms exact_gap_of_padding
#print axioms power_gap
#print axioms power_ratio
#print axioms finite_ratio
#print axioms ratio_of_padding
end PrismRatio
