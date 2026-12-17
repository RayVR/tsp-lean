import PrismLimits

namespace PrismMarginLimit
open Finset TreeBalance TreeBalance.BinTree LaminarHeights CutObjectives
open PrismPoint PrismGap PrismScale

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [DecidableEq I] [Fintype I]

private def margin (A : Finset (V I)) (u x v y : V I) : ℝ :=
  delta A u v + delta A x y - delta A u x - delta A v y

private theorem tooth_cost (u v : V I) :
    (∑ i : I, ∑ j : Fin 3, delta (column i j) u v) =
      if (u.1,u.2.1) = (v.1,v.2.1) then 0 else 2 := by
  let p := (u.1,u.2.1)
  let q := (v.1,v.2.1)
  let f := fun a : I × Fin 3 => delta (column a.1 a.2) u v
  change (∑ i, ∑ j, f (i,j)) = if p = q then 0 else 2
  rw [← Fintype.sum_prod_type]
  have hf (a : I × Fin 3) :
      f a = if decide (p = a) ≠ decide (q = a) then 1 else 0 := by
    simp [f,delta,Prod.ext_iff,p,q]
  by_cases h : p = q
  · simp [hf,h]
  calc
    _ = ∑ a, ((if p = a then (1:ℝ) else 0) + (if q = a then 1 else 0)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [hf]
      by_cases hp : p = a
      · simp [← hp,Ne.symm h]
      by_cases hq : q = a <;> simp [hp,hq]
    _ = _ := by norm_num [sum_add_distrib,h]

/-- The tree contribution for the exchange that tests the AB coefficient. -/
def treeMargin (t : BinTree I) (i k : I) : ℝ :=
  treeCost (family t) (i,2,true) (i,0,true) +
    treeCost (family t) (k,2,true) (i,1,false) -
    treeCost (family t) (i,2,true) (k,2,true) -
    treeCost (family t) (i,0,true) (i,1,false)

omit [Fintype I] in
private theorem singleton_margin (q : V I) {i k : I} (hik : i ≠ k) :
    margin {q} (i,2,true) (k,2,true) (i,0,true) (i,1,false) = 0 := by
  by_cases hqu : q = (i,2,true)
  · subst q
    simp [margin,delta,hik,Ne.symm hik]
  by_cases hqx : q = (k,2,true)
  · subst q
    simp [margin,delta,hik,Ne.symm hik]
  by_cases hqv : q = (i,0,true)
  · subst q
    simp [margin,delta,hik,Ne.symm hik]
  by_cases hqy : q = (i,1,false)
  · subst q
    simp [margin,delta,hik,Ne.symm hik]
  simp [margin,delta,hqu,hqx,hqv,hqy,Ne.symm hqu,Ne.symm hqx,
    Ne.symm hqv,Ne.symm hqy]

private theorem family_margin_other {t : BinTree I} (hc : t.leaves = univ)
    {i k : I} (hik : i ≠ k) {Q : Finset (V I)} (hQ : Q ∈ family t)
    (hne : Q ≠ abColumns i) :
    margin Q (i,2,true) (k,2,true) (i,0,true) (i,1,false) = 0 := by
  obtain hsub := (mem_erase.mp hQ).2
  rcases (mem_prismExpand_subtrees hc Q).mp hsub with
    ⟨q,rfl⟩ | ⟨a,j,hcol⟩ | ⟨a,hab⟩ | ⟨T,hT,hblock⟩
  · exact singleton_margin q hik
  · have heq : Q = column a j := by
      rw [hcol]
      ext q
      simp
    have hki : k ≠ i := Ne.symm hik
    rw [heq]
    fin_cases j <;> by_cases hai : i = a <;> by_cases hak : k = a
      <;> simp_all [margin,delta,hki]
  · have heq : Q = abColumns a := by
      rw [hab]
      ext ⟨b,j,c⟩
      fin_cases j <;> simp
    rw [heq]
    have hai : a ≠ i := by
      intro h
      subst a
      exact hne heq
    simp [margin,delta,hai,Ne.symm hai]
  · have heq : Q = blockUnion T := by
      rw [hblock]
      ext q
      simp [blockUnion]
    rw [heq]
    by_cases hi : i ∈ T <;> by_cases hk : k ∈ T
      <;> simp [margin,delta,blockUnion,hi,hk,hik,Ne.symm hik]

/-- The tree margin of the witness is six. -/
theorem treeMargin_eq_six {t : BinTree I} (hc : t.leaves = univ)
    {i k : I} (hik : i ≠ k) : treeMargin t i k = 6 := by
  have hab : abColumns i ∈ family t := by
    refine mem_erase.mpr ⟨?_,(mem_prismExpand_subtrees hc _).mpr
      (.inr (.inr (.inl ⟨i,?_⟩)))⟩
    · intro he
      have hbad : (i,2,false) ∈ abColumns i := by rw [he]; simp
      simp at hbad
    · ext ⟨a,j,b⟩
      fin_cases j <;> simp
  have habmargin :
      margin (abColumns i) (i,2,true) (k,2,true) (i,0,true) (i,1,false) = 2 := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [margin,delta,hik,Ne.symm hik,h20,h21]
  have hfamily : (∑ Q ∈ family t,
      margin Q (i,2,true) (k,2,true) (i,0,true) (i,1,false)) = 2 := by
    calc
      _ = margin (abColumns i) (i,2,true) (k,2,true)
          (i,0,true) (i,1,false) := by
        apply sum_eq_single (abColumns i)
        · intro Q hQ hne
          exact family_margin_other hc hik hQ hne
        · intro hnot
          exact (hnot hab).elim
      _ = 2 := habmargin
  have hpadding : (∑ q : V I, (padding (family t) q : ℝ) *
      margin {q} (i,2,true) (k,2,true) (i,0,true) (i,1,false)) = 0 := by
    apply sum_eq_zero
    intro q _
    rw [singleton_margin q hik,mul_zero]
  have hfamily' :
      (∑ Q ∈ family t, delta Q (i,2,true) (i,0,true)) +
        (∑ Q ∈ family t, delta Q (k,2,true) (i,1,false)) -
        (∑ Q ∈ family t, delta Q (i,2,true) (k,2,true)) -
        (∑ Q ∈ family t, delta Q (i,0,true) (i,1,false)) = 2 := by
    rw [← hfamily]
    simp only [margin,sum_add_distrib,sum_sub_distrib]
  have hpadding' :
      (∑ q : V I, (padding (family t) q : ℝ) * delta {q} (i,2,true) (i,0,true)) +
        (∑ q : V I, (padding (family t) q : ℝ) * delta {q} (k,2,true) (i,1,false)) -
        (∑ q : V I, (padding (family t) q : ℝ) * delta {q} (i,2,true) (k,2,true)) -
        (∑ q : V I, (padding (family t) q : ℝ) * delta {q} (i,0,true) (i,1,false)) = 0 := by
    rw [← hpadding]
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    unfold margin
    ring
  unfold treeMargin treeCost
  linarith

/-- The witness exchange has a handle loss of two and an AB gain of `2 * β`. -/
theorem witness_gap (t : BinTree I) {i k : I} (hik : i ≠ k) (ε β : ℝ) :
    PrismScale.cost t ε β (i,2,true) (i,0,true) +
        PrismScale.cost t ε β (k,2,true) (i,1,false) -
        PrismScale.cost t ε β (i,2,true) (k,2,true) -
        PrismScale.cost t ε β (i,0,true) (i,1,false) =
      ε * treeMargin t i k + 2 * β - 2 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have habuv : (∑ a : I,
      delta (abColumns a) (i,2,true) (i,0,true)) = 1 := by
    rw [sum_eq_single i]
    · norm_num [delta,h20,h21]
    · intro a _ hai
      simp [delta,hai,Ne.symm hai,h20,h21]
    · simp
  have habxy : (∑ a : I,
      delta (abColumns a) (k,2,true) (i,1,false)) = 1 := by
    rw [sum_eq_single i]
    · norm_num [delta,hik,Ne.symm hik,h20,h21]
    · intro a _ hai
      simp [delta,hai,Ne.symm hai,h20,h21]
    · simp
  have habux : (∑ a : I,
      delta (abColumns a) (i,2,true) (k,2,true)) = 0 := by
    apply sum_eq_zero
    intro a _
    simp [delta]
  have habvy : (∑ a : I,
      delta (abColumns a) (i,0,true) (i,1,false)) = 0 := by
    apply sum_eq_zero
    intro a _
    simp [delta]
  unfold PrismScale.cost treeMargin
  rw [tooth_cost,tooth_cost,tooth_cost,tooth_cost]
  rw [habuv,habxy,habux,habvy]
  rw [PrismGap.bias_eq,PrismGap.bias_eq,PrismGap.bias_eq,PrismGap.bias_eq]
  simp [hik,Ne.symm hik,delta]
  ring

private theorem ab_mem_family {t : BinTree I} (hc : t.leaves = univ) (i : I) :
    abColumns i ∈ family t := by
  refine mem_erase.mpr ⟨?_,(mem_prismExpand_subtrees hc _).mpr
    (.inr (.inr (.inl ⟨i,?_⟩)))⟩
  · intro he
    have hbad : (i,2,false) ∈ abColumns i := by rw [he]; simp
    simp at hbad
  · ext ⟨a,j,b⟩
    fin_cases j <;> simp

private theorem ab_mem_sides {t : BinTree I} (hc : t.leaves = univ) (i : I) :
    abColumns i ∈ t.prismExpand.sides := by
  rw [TreeBalance.BinTree.sides,mem_union]
  exact .inl (mem_erase.mp (ab_mem_family hc i)).2

/-- The AB witness has the required positions on its tree side. -/
theorem witness_positions (i k : I) :
    (i,2,true) ∉ abColumns i ∧
    (k,2,true) ∉ abColumns i ∧
    (i,0,true) ∈ abColumns i ∧
    (i,1,false) ∈ abColumns i := by
  simp

/-- The exchange gives a lower bound on `β` that tends to one as `ε` tends to zero. -/
theorem beta_lower_of_witness {t : BinTree I} {i k : I} (hik : i ≠ k)
    {ε β : ℝ}
    (hexchange :
      PrismScale.cost t ε β (i,2,true) (k,2,true) +
          PrismScale.cost t ε β (i,0,true) (i,1,false) <
        PrismScale.cost t ε β (i,2,true) (i,0,true) +
          PrismScale.cost t ε β (k,2,true) (i,1,false)) :
    1 - ε * treeMargin t i k / 2 < β := by
  have hgap := witness_gap t hik ε β
  linarith

/-- Strict exchanges on all sides imply the same necessary lower bound. -/
theorem beta_lower_of_all_sides {t : BinTree I} (hc : t.leaves = univ)
    {i k : I} (hik : i ≠ k) {ε β : ℝ}
    (hexchange : ∀ {P : Finset (V I)}, P ∈ t.prismExpand.sides →
      ∀ {u x v y : V I}, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ≠ x → v ≠ y →
        PrismScale.cost t ε β u x + PrismScale.cost t ε β v y <
          PrismScale.cost t ε β u v + PrismScale.cost t ε β x y) :
    1 - ε * treeMargin t i k / 2 < β := by
  have hp := witness_positions i k
  apply beta_lower_of_witness hik
  exact hexchange (ab_mem_sides hc i) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    (by simp [hik]) (by simp)

/-- With two or more blocks, one scalar inequality characterizes all strict exchanges.
The two-column cut gives the necessary inequality. -/
theorem all_sides_iff {t : BinTree I} (ht : t.DisjointSubtrees) (hc : t.leaves = univ)
    {i k : I} (hik : i ≠ k) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) :
    (∀ {P : Finset (V I)}, P ∈ t.prismExpand.sides →
      ∀ {u x v y : V I}, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ≠ x → v ≠ y →
        PrismScale.cost t ε β u x + PrismScale.cost t ε β v y <
          PrismScale.cost t ε β u v + PrismScale.cost t ε β x y) ↔
      1 < β + 3 * ε := by
  constructor
  · intro h
    have hbound := beta_lower_of_all_sides hc hik h
    rw [treeMargin_eq_six hc hik] at hbound
    linarith
  · intro hg _ hP _ _ _ _ hu hx hv hy hux hvy
    exact PrismExchange.sides_exchange ht hc hP hε hβ hg hu hx hv hy hux hvy

#print axioms all_sides_iff

/-- The tree margin of the witness is positive for a valid binary tree. -/
theorem treeMargin_pos {t : BinTree I} (hc : t.leaves = univ)
    {i k : I} (hik : i ≠ k) :
    0 < treeMargin t i k := by
  rw [treeMargin_eq_six hc hik]
  norm_num

private theorem abColumns_injective : Function.Injective (abColumns : I → Finset (V I)) := by
  intro i k heq
  have hmem : (i,0,false) ∈ abColumns k := by
    rw [← heq]
    simp
  exact (mem_abColumns.mp hmem).1

/-- The tree baseline contributes six units or more for each prism block. -/
theorem six_card_le_baseline {t : BinTree I} (hc : t.leaves = univ) :
    6 * (Fintype.card I : ℝ) ≤ baseline t := by
  have hs : univ.image (abColumns : I → Finset (V I)) ⊆ family t := by
    intro P hP
    obtain ⟨i,_,rfl⟩ := mem_image.mp hP
    exact ab_mem_family hc i
  have hcard : Fintype.card I ≤ (family t).card := by
    calc
      _ = (univ.image (abColumns : I → Finset (V I))).card := by
        rw [card_image_of_injOn abColumns_injective.injOn,card_univ]
      _ ≤ _ := card_le_card hs
  have hcardreal : (Fintype.card I : ℝ) ≤ (family t).card := by
    exact_mod_cast hcard
  have hpadding : 0 ≤ ∑ v : V I, (padding (family t) v : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold baseline
  nlinarith

/-- No fixed coefficient below one gives all strict exchanges near zero. -/
theorem one_is_asymptotically_sharp {t : BinTree I}
    (hc : t.leaves = univ) {i k : I} (hik : i ≠ k) {β : ℝ}
    (hexchange : ∀ ε : ℝ, 0 < ε →
      ∀ {P : Finset (V I)}, P ∈ t.prismExpand.sides →
      ∀ {u x v y : V I}, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ≠ x → v ≠ y →
        PrismScale.cost t ε β u x + PrismScale.cost t ε β v y <
          PrismScale.cost t ε β u v + PrismScale.cost t ε β x y) :
    1 ≤ β := by
  have hm := treeMargin_pos hc hik
  by_contra hn
  have hb : β < 1 := lt_of_not_ge hn
  let ε := (1 - β) / treeMargin t i k
  have hε : 0 < ε := div_pos (sub_pos.mpr hb) hm
  have hlower := beta_lower_of_all_sides hc hik (hexchange ε hε)
  have heq : ε * treeMargin t i k = 1 - β := by
    dsimp only [ε]
    field_simp
  rw [heq] at hlower
  linarith

/-- The exact values satisfy the limiting `12/11` bound for a fixed coefficient. -/
theorem uniform_ratio_bound {t : BinTree I}
    (hc : t.leaves = univ) {i k : I} (hik : i ≠ k) {ε β : ℝ} (hε : 0 ≤ ε)
    (hexchange : ∀ δ : ℝ, 0 < δ →
      ∀ {P : Finset (V I)}, P ∈ t.prismExpand.sides →
      ∀ {u x v y : V I}, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ≠ x → v ≠ y →
        PrismScale.cost t δ β u x + PrismScale.cost t δ β v y <
          PrismScale.cost t δ β u v + PrismScale.cost t δ β x y) :
    11 * (ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ)) ≤
      12 * (ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ)) := by
  have hb := one_is_asymptotically_sharp hc hik hexchange
  have hn : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
  have hbase : 0 ≤ baseline t := by
    unfold baseline
    exact mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => Nat.cast_nonneg _))
  nlinarith

/-- At each positive scale, strict exchanges give a ratio less than `12/11`. -/
theorem strict_ratio_bound {t : BinTree I} (hc : t.leaves = univ)
    {i k : I} (hik : i ≠ k) {ε β : ℝ} (hε : 0 < ε)
    (hexchange : ∀ {P : Finset (V I)}, P ∈ t.prismExpand.sides →
      ∀ {u x v y : V I}, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ≠ x → v ≠ y →
        PrismScale.cost t ε β u x + PrismScale.cost t ε β v y <
          PrismScale.cost t ε β u v + PrismScale.cost t ε β x y) :
    11 * (ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ)) <
      12 * (ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ)) := by
  have hb := beta_lower_of_all_sides hc hik hexchange
  rw [treeMargin_eq_six hc hik] at hb
  have hn : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hbase := six_card_le_baseline hc
  nlinarith

/-- The attained optima obey the strict `12/11` bound. -/
theorem strict_optimum_ratio {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {i k : I} (hik : i ≠ k)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    (hexchange : ∀ {P : Finset (V I)}, P ∈ t.prismExpand.sides →
      ∀ {u x v y : V I}, u ∉ P → x ∉ P → v ∈ P → y ∈ P →
        u ≠ x → v ≠ y →
        PrismScale.cost t ε β u x + PrismScale.cost t ε β v y <
          PrismScale.cost t ε β u v + PrismScale.cost t ε β x y) :
    ∃ (z : V I → V I → ℝ) (r : V I) (l : List (V I)),
      FractionalCuts.IsLPOptimum (PrismScale.cost t ε β) z ∧
      TSPRealTours.IsTour r l ∧
      (∀ a m, TSPRealTours.IsTour a m →
        TSPRealTours.pathCost (PrismScale.cost t ε β) r l r ≤
          TSPRealTours.pathCost (PrismScale.cost t ε β) a m a) ∧
      11 * TSPRealTours.pathCost (PrismScale.cost t ε β) r l r <
        12 * FractionalCuts.objective (PrismScale.cost t ε β) z := by
  obtain ⟨⟨z,hz,hzvalue⟩,⟨r,l,htour,htourvalue,hopt⟩⟩ :=
    PrismScale.exact_optima ht hc hε hβ
  refine ⟨z,r,l,hz,htour,hopt,?_⟩
  rw [htourvalue,hzvalue]
  exact strict_ratio_bound hc hik hε hexchange

#print axioms witness_gap
#print axioms beta_lower_of_witness
#print axioms beta_lower_of_all_sides
#print axioms treeMargin_pos
#print axioms treeMargin_eq_six
#print axioms six_card_le_baseline
#print axioms one_is_asymptotically_sharp
#print axioms uniform_ratio_bound
#print axioms strict_ratio_bound
#print axioms strict_optimum_ratio

end
end PrismMarginLimit
