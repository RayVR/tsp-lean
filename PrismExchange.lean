import PrismScale

namespace PrismExchange
open Finset TreeBalance TreeBalance.BinTree LaminarHeights CutObjectives
open PrismPoint PrismGap PrismScale

variable {I : Type*} [DecidableEq I] [Fintype I]

private def margin (A : Finset (V I)) (u x v y : V I) : ℝ :=
  delta A u v + delta A x y - delta A u x - delta A v y

omit [Fintype I] in
private theorem margin_self {P : Finset (V I)} {u x v y : V I}
    (hu : u ∉ P) (hx : x ∉ P) (hv : v ∈ P) (hy : y ∈ P) :
    margin P u x v y = 2 := by
  simp [margin,delta,hu,hx,hv,hy]
  norm_num

omit [Fintype I] in
private theorem margin_lower (Q : Finset (V I)) (u x v y : V I) :
    -2 ≤ margin Q u x v y := by
  unfold margin delta
  by_cases hu : u ∈ Q <;> by_cases hx : x ∈ Q <;>
    by_cases hv : v ∈ Q <;> by_cases hy : y ∈ Q <;>
      simp [hu,hx,hv,hy] <;> norm_num

omit [Fintype I] in
private theorem margin_nonneg {P Q : Finset (V I)} {u x v y : V I}
    (hu : u ∉ P) (hx : x ∉ P) (hv : v ∈ P) (hy : y ∈ P)
    (hc : P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q) :
    0 ≤ margin Q u x v y := by
  rcases hc with hPQ | hQP | hd
  · have hvQ := hPQ hv
    have hyQ := hPQ hy
    unfold margin delta
    by_cases huQ : u ∈ Q <;> by_cases hxQ : x ∈ Q <;>
      simp [huQ,hxQ,hvQ,hyQ]
  · have huQ : u ∉ Q := fun h => hu (hQP h)
    have hxQ : x ∉ Q := fun h => hx (hQP h)
    unfold margin delta
    by_cases hvQ : v ∈ Q <;> by_cases hyQ : y ∈ Q <;>
      simp [huQ,hxQ,hvQ,hyQ]
  · have hvQ : v ∉ Q := fun h => Finset.disjoint_left.mp hd hv h
    have hyQ : y ∉ Q := fun h => Finset.disjoint_left.mp hd hy h
    unfold margin delta
    by_cases huQ : u ∈ Q <;> by_cases hxQ : x ∈ Q <;>
      simp [huQ,hxQ,hvQ,hyQ]

omit [Fintype I] in
private theorem singleton_compatible (P : Finset (V I)) (w : V I) :
    {w} ⊆ P ∨ Disjoint P {w} := by
  by_cases hw : w ∈ P
  · exact Or.inl (by simpa using hw)
  · exact Or.inr (Finset.disjoint_singleton_right.mpr hw)

private theorem column_mem_family {t : BinTree I} (hc : t.leaves = univ)
    (i : I) (j : Fin 3) : column i j ∈ family t := by
  refine mem_erase.mpr ⟨?_,(mem_prismExpand_subtrees hc _).mpr (.inr (.inl ⟨i,j,?_⟩))⟩
  · intro he
    have hbad : (i,j + 1,false) ∈ column i j := by rw [he]; simp
    fin_cases j <;> simp at hbad
  · ext q
    simp

private theorem ab_mem_family {t : BinTree I} (hc : t.leaves = univ)
    (i : I) : abColumns i ∈ family t := by
  refine mem_erase.mpr ⟨?_,(mem_prismExpand_subtrees hc _).mpr (.inr (.inr (.inl ⟨i,?_⟩)))⟩
  · intro he
    have hbad : (i,2,false) ∈ abColumns i := by rw [he]; simp
    simp at hbad
  · ext ⟨a,j,b⟩
    fin_cases j <;> simp

private theorem tree_margin {t : BinTree I} (ht : t.DisjointSubtrees)
    {P : Finset (V I)} (hP : P ∈ family t)
    {u x v y : V I} (hu : u ∉ P) (hx : x ∉ P) (hv : v ∈ P) (hy : y ∈ P) :
    6 ≤ treeCost (family t) u v + treeCost (family t) x y -
      treeCost (family t) u x - treeCost (family t) v y := by
  have hfamily : 2 ≤ ∑ Q ∈ family t, margin Q u x v y := by
    calc
      _ = margin P u x v y := (margin_self hu hx hv hy).symm
      _ ≤ _ := single_le_sum (fun Q hQ => margin_nonneg hu hx hv hy
        (PrismGap.laminar ht P hP Q hQ)) hP
  have hpadding : 0 ≤ ∑ w : V I, (padding (family t) w : ℝ) * margin {w} u x v y := by
    apply sum_nonneg
    intro w _
    apply mul_nonneg (Nat.cast_nonneg _)
    rcases singleton_compatible P w with hw | hw
    · exact margin_nonneg hu hx hv hy (.inr (.inl hw))
    · exact margin_nonneg hu hx hv hy (.inr (.inr hw))
  have hcut_eq : (∑ Q ∈ family t, margin Q u x v y) =
      (∑ Q ∈ family t, delta Q u v) + (∑ Q ∈ family t, delta Q x y) -
      (∑ Q ∈ family t, delta Q u x) - (∑ Q ∈ family t, delta Q v y) := by
    simp_rw [margin]
    simp only [sum_add_distrib,sum_sub_distrib]
  have hpad_eq : (∑ w : V I, (padding (family t) w : ℝ) * margin {w} u x v y) =
      (∑ w : V I, (padding (family t) w : ℝ) * delta {w} u v) +
      (∑ w : V I, (padding (family t) w : ℝ) * delta {w} x y) -
      (∑ w : V I, (padding (family t) w : ℝ) * delta {w} u x) -
      (∑ w : V I, (padding (family t) w : ℝ) * delta {w} v y) := by
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    unfold margin
    ring
  calc
    _ = 3 * ((∑ Q ∈ family t, margin Q u x v y) +
        ∑ w : V I, (padding (family t) w : ℝ) * margin {w} u x v y) := by
      unfold treeCost
      rw [hcut_eq,hpad_eq]
      ring
    _ ≥ 6 := by linarith

private theorem structural_margin {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {P : Finset (V I)} (hP : P ∈ family t)
    {β : ℝ} (hβ : 0 ≤ β)
    {u x v y : V I} (hu : u ∉ P) (hx : x ∉ P) (hv : v ∈ P) (hy : y ∈ P)
    (hvy : v ≠ y) :
    min 0 (2 * β - 2) ≤ (∑ i : I, ∑ j : Fin 3, margin (column i j) u x v y) +
      β * (∑ i : I, margin (abColumns i) u x v y) +
      ∑ i : I, margin (blueHandle i) u x v y := by
  have htooth (i : I) (j : Fin 3) : 0 ≤ margin (column i j) u x v y :=
    margin_nonneg hu hx hv hy
      (PrismGap.laminar ht P hP _ (column_mem_family hc i j))
  have hab (i : I) : 0 ≤ margin (abColumns i) u x v y :=
    margin_nonneg hu hx hv hy (PrismGap.laminar ht P hP _ (ab_mem_family hc i))
  have htooth_sum : 0 ≤ ∑ i : I, ∑ j : Fin 3, margin (column i j) u x v y :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => htooth i j
  have hab_sum : 0 ≤ ∑ i : I, margin (abColumns i) u x v y :=
    sum_nonneg fun i _ => hab i
  have hterm := mul_nonneg hβ hab_sum
  have hlow : min 0 (2 * β - 2) ≤ 0 := min_le_left _ _
  obtain hsub := (mem_erase.mp hP).2
  rcases (mem_prismExpand_subtrees hc P).mp hsub with
    ⟨q,rfl⟩ | ⟨i,j,hPcol⟩ | ⟨i,hPab⟩ | ⟨T,hT,hPblock⟩
  · have hvq : v = q := mem_singleton.mp hv
    have hyq : y = q := mem_singleton.mp hy
    exact (hvy (hvq.trans hyq.symm)).elim
  · have heq : P = column i j := by
      rw [hPcol]
      ext q
      simp
    have hown : margin (column i j) u x v y = 2 := by
      rw [← heq]
      exact margin_self hu hx hv hy
    have htooth_two : 2 ≤ ∑ a : I, ∑ b : Fin 3, margin (column a b) u x v y := by
      calc
        _ = margin (column i j) u x v y := hown.symm
        _ ≤ ∑ b : Fin 3, margin (column i b) u x v y :=
          single_le_sum (fun b _ => htooth i b) (mem_univ j)
        _ ≤ _ := single_le_sum (fun a _ => sum_nonneg fun b _ => htooth a b) (mem_univ i)
    have hhandle_other : 0 ≤ ∑ k ∈ univ.erase i, margin (blueHandle k) u x v y := by
      exact sum_nonneg fun k hk => margin_nonneg hu hx hv hy (.inr (.inr (by
        rw [heq,Finset.disjoint_left]
        intro q hqP hqH
        have hki : k ≠ i := (mem_erase.mp hk).1
        exact hki ((mem_blueHandle.mp hqH).1.symm.trans (mem_column.mp hqP).1))))
    rw [← add_sum_erase univ (fun k => margin (blueHandle k) u x v y) (mem_univ i)]
    linarith [margin_lower (blueHandle i) u x v y]
  · have heq : P = abColumns i := by
      rw [hPab]
      ext ⟨a,j,b⟩
      fin_cases j <;> simp
    have hown : margin (abColumns i) u x v y = 2 := by
      rw [← heq]
      exact margin_self hu hx hv hy
    have hab_two : 2 ≤ ∑ a : I, margin (abColumns a) u x v y := by
      rw [← hown]
      exact single_le_sum (fun a _ => hab a) (mem_univ i)
    have hhandle_other : 0 ≤ ∑ k ∈ univ.erase i, margin (blueHandle k) u x v y := by
      exact sum_nonneg fun k hk => margin_nonneg hu hx hv hy (.inr (.inr (by
        rw [heq,Finset.disjoint_left]
        intro q hqP hqH
        have hki : k ≠ i := (mem_erase.mp hk).1
        exact hki ((mem_blueHandle.mp hqH).1.symm.trans (mem_abColumns.mp hqP).1))))
    rw [← add_sum_erase univ (fun k => margin (blueHandle k) u x v y) (mem_univ i)]
    linarith [margin_lower (blueHandle i) u x v y, mul_le_mul_of_nonneg_left hab_two hβ,
      min_le_right (0 : ℝ) (2 * β - 2)]
  · have heq : P = blockUnion T := by
      rw [hPblock]
      ext q
      simp [blockUnion]
    have hhandles : 0 ≤ ∑ i : I, margin (blueHandle i) u x v y := by
      apply sum_nonneg
      intro i _
      by_cases hi : i ∈ T
      · apply margin_nonneg hu hx hv hy (.inr (.inl ?_))
        rw [heq]
        intro q hq
        have hqi := (mem_blueHandle.mp hq).1
        exact mem_blockUnion.mpr (by rwa [hqi])
      · apply margin_nonneg hu hx hv hy (.inr (.inr ?_))
        rw [heq,Finset.disjoint_left]
        intro q hqP hqH
        apply hi
        have hqi := (mem_blueHandle.mp hqH).1
        rw [← hqi]
        exact mem_blockUnion.mp hqP
    linarith

/-- Each expanded subtree in the family has a strict clean exchange. -/
theorem clean_exchange {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {P : Finset (V I)} (hP : P ∈ family t)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (hg : 1 < β + 3 * ε) {u x v y : V I}
    (hu : u ∉ P) (hx : x ∉ P) (hv : v ∈ P) (hy : y ∈ P)
    (hvy : v ≠ y) :
    PrismScale.cost t ε β u x + PrismScale.cost t ε β v y <
      PrismScale.cost t ε β u v + PrismScale.cost t ε β x y := by
  have htree := tree_margin ht hP hu hx hv hy
  have hstruct := structural_margin ht hc hP hβ hu hx hv hy hvy
  have hdiff :
      (PrismScale.cost t ε β u v + PrismScale.cost t ε β x y) -
          (PrismScale.cost t ε β u x + PrismScale.cost t ε β v y) =
        ε * (treeCost (family t) u v + treeCost (family t) x y -
          treeCost (family t) u x - treeCost (family t) v y) +
        ((∑ i : I, ∑ j : Fin 3, margin (column i j) u x v y) +
          β * (∑ i : I, margin (abColumns i) u x v y) +
          ∑ i : I, margin (blueHandle i) u x v y) := by
    unfold PrismScale.cost bias
    simp_rw [margin]
    simp only [sum_add_distrib,sum_sub_distrib,one_mul]
    ring
  have hpos : -(ε * 6) < min 0 (2 * β - 2) := lt_min (by linarith) (by linarith)
  linarith only [hdiff,hpos,hstruct,mul_le_mul_of_nonneg_left htree hε.le]

/-- Each nontrivial side of the expanded tree has a strict clean exchange. -/
theorem sides_exchange {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {P : Finset (V I)} (hP : P ∈ t.prismExpand.sides)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (hg : 1 < β + 3 * ε) {u x v y : V I}
    (hu : u ∉ P) (hx : x ∉ P) (hv : v ∈ P) (hy : y ∈ P)
    (hux : u ≠ x) (hvy : v ≠ y) :
    PrismScale.cost t ε β u x + PrismScale.cost t ε β v y <
      PrismScale.cost t ε β u v + PrismScale.cost t ε β x y := by
  rw [sides,mem_union] at hP
  rcases hP with hP | hP
  · have hproper : P ≠ univ := by
      intro he
      exact hu (by rw [he]; exact mem_univ u)
    exact clean_exchange ht hc (mem_erase.mpr ⟨hproper,hP⟩) hε hβ hg hu hx hv hy hvy
  · obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hP
    have hproper : Q ≠ univ := by
      intro he
      have : v ∈ (Qᶜ : Finset (V I)) := hv
      rw [he,compl_univ] at this
      exact not_mem_empty v this
    have huQ : u ∈ Q := by simpa using hu
    have hxQ : x ∈ Q := by simpa using hx
    have hvQ : v ∉ Q := by simpa using hv
    have hyQ : y ∉ Q := by simpa using hy
    have he := clean_exchange ht hc (mem_erase.mpr ⟨hproper,hQ⟩) hε hβ hg
      hvQ hyQ huQ hxQ hux
    rw [PrismScale.symm t ε β v u,PrismScale.symm t ε β y x] at he
    linarith

#print axioms clean_exchange
#print axioms sides_exchange

end PrismExchange
