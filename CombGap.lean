import FractionalCuts
import SelectedCutTours
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

namespace CombGap
open TSPRealTours SelectedCutTours FractionalCuts Finset

variable {I : Type*} [DecidableEq I]

/-- Each column contains one city in each of two rows. -/
def sameColumn (i : I) (v : I × Bool) : Bool := decide (v.1 = i)

def column [Fintype I] (i : I) : Finset (I × Bool) := univ.filter fun v => v.1 = i

@[simp] theorem in_column [Fintype I] {i : I} {v : I × Bool} :
    v ∈ column i ↔ v.1 = i := by simp [column]

/-- Each row change costs one. Each column change costs three. -/
def cost (u v : I × Bool) : ℝ :=
  (if u.2 = v.2 then 0 else 1) + 3 * (if u.1 = v.1 then 0 else 1)

theorem symm (u v : I × Bool) : cost u v = cost v u := by
  simp only [cost,eq_comm (a := u.1),eq_comm (a := u.2)]

private theorem discrete {A : Type*} [DecidableEq A] (i j k : A) :
      (if i = k then (0:ℝ) else 1) ≤ (if i = j then 0 else 1) + (if j = k then 0 else 1) := by
    by_cases hij : i = j
    · simp [hij]
    by_cases hjk : j = k
    · simp [hjk]
    split <;> norm_num [hij,hjk]

theorem triangle (u v w : I × Bool) : cost u w ≤ cost u v + cost v w := by
  unfold cost
  linarith only [discrete u.1 v.1 w.1,discrete u.2 v.2 w.2]

theorem strict [Fintype I] (i : I) :
    ∀ a ∈ column i, ∀ b ∈ column i, ∀ u ∈ (column i)ᶜ, ∀ v ∈ (column i)ᶜ,
      a ≠ b → u ≠ v → cost a b + cost u v < cost a u + cost b v := by
  intro a ha b hb u hu v hv _ _
  simp only [mem_compl,in_column] at ha hb hu hv
  unfold cost
  rw [ha,hb,if_pos rfl,if_neg (Ne.symm hu),if_neg (Ne.symm hv)]
  split_ifs <;> norm_num

variable [Fintype I]

private theorem row_sum {x : I × Bool → I × Bool → ℝ} (hx : SubtourFeasible x)
    (v : I × Bool) : ∑ w, x v w = 2 := by
  rw [← hx.degree_two v]
  simp only [degree,cutWeight,crossWeight,sum_singleton]
  rw [← add_sum_erase univ (fun w => x v w) (mem_univ v),hx.diag_zero,zero_add]
  congr 1
  ext w
  simp [eq_comm]

theorem column_proper [Nontrivial I] (i : I) :
    (column i).Nonempty ∧ column i ≠ univ := by
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨⟨(i,true),by simp⟩,fun h => ?_⟩
  exact hj (in_column.mp (show (j,true) ∈ column i by rw [h]; exact mem_univ _))

theorem lp_columns [Nontrivial I] {x : I × Bool → I × Bool → ℝ}
    (ho : IsLPOptimum cost x) (i : I) : cutWeight x (column i) = 2 :=
  strict_twoOpt_cut_eq_two symm ho _ (column_proper i).1 (column_proper i).2 (strict i)

/-- The degree equations and column cuts give a dual lower bound. -/
theorem lp_lower [Nontrivial I] {x : I × Bool → I × Bool → ℝ} (hx : SubtourFeasible x) :
    4 * (Fintype.card I : ℝ) ≤ objective cost x := by
  have hrow : ∑ u, ∑ v, x u v = 4 * (Fintype.card I : ℝ) := by
    simp [row_sum hx,Fintype.card_prod]
    ring
  have hcut : 2 * (Fintype.card I : ℝ) ≤
      ∑ u, ∑ v, if u.1 ≠ v.1 then x u v else 0 := by
    calc
      _ = ∑ _ : I, (2:ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : I, cutWeight x (column i) :=
        sum_le_sum fun i _ => hx.subtour _ (column_proper i).1 (column_proper i).2
      _ = _ := by
        rw [← sum_fiberwise univ (fun u : I × Bool => u.1)
          (fun u => ∑ v, if u.1 ≠ v.1 then x u v else 0)]
        apply sum_congr rfl
        intro i _
        unfold cutWeight crossWeight
        refine sum_congr rfl (fun u hu => ?_)
        rw [← sum_filter]
        congr 1
        ext v
        simp [(in_column.mp hu),ne_comm]
  have hl : (∑ u, ∑ v, (x u v + 2 * (if u.1 ≠ v.1 then x u v else 0))) ≤
      ∑ u, ∑ v, cost u v * x u v := by
    refine sum_le_sum (fun u _ => sum_le_sum (fun v _ => ?_))
    by_cases h : u = v
    · simp [h,hx.diag_zero]
    unfold cost
    have hne := hx.nonneg u v
    by_cases hcol : u.1 = v.1
    · have hr : u.2 ≠ v.2 := fun hrow' => h (Prod.ext hcol hrow')
      simp [hcol,hr]
    · by_cases hr : u.2 = v.2 <;> simp [hcol,hr] <;> linarith
  simp only [sum_add_distrib, ← mul_sum, hrow] at hl
  unfold objective
  linarith only [hl,hcut]

omit [Fintype I] in
private theorem row_or_column {u v : I × Bool} (h : u ≠ v) :
    1 ≤ (if u.2 != v.2 then 1 else 0) + (if u.1 = v.1 then 0 else 1 : ℕ) := by
  by_cases e : u.1 = v.1
  · have b : u.2 ≠ v.2 := fun b => h (Prod.ext e b)
    simp [b,e]
  · simp [e]

/-- Sum the entries into each column. Each change adds one. -/
def shifts (r : I × Bool) (l : List (I × Bool)) (z : I × Bool) :=
  ∑ i : I, up (sameColumn i) r l z

private theorem step (u v : I × Bool) :
    (∑ i, if (!sameColumn i u && sameColumn i v) then (1 : ℕ) else 0) =
      if u.1 = v.1 then 0 else 1 := by
  by_cases h : u.1 = v.1
  · simp [sameColumn,h]
  rw [sum_eq_single v.1]
  · simp [sameColumn,h]
  · intro i _ hi
    simp [sameColumn,Ne.symm hi]
  · simp

private theorem shifts_cons (u v : I × Bool) (l : List (I × Bool)) (z : I × Bool) :
    shifts u (v :: l) z = (if u.1 = v.1 then 0 else 1) + shifts v l z := by
  simp only [shifts,up,sum_add_distrib,step]

private theorem shifts_nil (u v : I × Bool) :
    shifts u [] v = if u.1 = v.1 then 0 else 1 := by
  simp only [shifts,up,step]

theorem path_identity (r : I × Bool) (l : List (I × Bool)) (z : I × Bool) :
    pathCost cost r l z =
      ((crossing Prod.snd r l z + 3 * shifts r l z : ℕ) : ℝ) := by
  induction l generalizing r with
  | nil => simp [pathCost,cost,shifts_nil,crossing]
  | cons u l ih =>
    rw [pathCost,ih,shifts_cons,crossing]
    simp only [cost,bne_iff_ne,ite_not,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,
      Nat.cast_zero,Nat.cast_one]
    ring

private theorem path_length (r : I × Bool) (l : List (I × Bool)) (z : I × Bool)
    (hn : (r :: l).Nodup) (hz : z ∉ l) (hne : l = [] → r ≠ z) :
    l.length + 1 ≤ crossing Prod.snd r l z + shifts r l z := by
  induction l generalizing r with
  | nil =>
    rw [crossing,shifts_nil]
    exact row_or_column (hne rfl)
  | cons u l ih =>
    have hru := ((List.nodup_cons.mp hn).1)
    have hstep := row_or_column (show r ≠ u from fun he => hru (by simp [he]))
    have ht := ih u (List.nodup_cons.mp hn).2 (fun h => hz (by simp [h]))
      (fun _ eq => hz (by simp [eq]))
    rw [List.length_cons,crossing,shifts_cons]
    omega

private theorem no_change {V : Type*} (s : V → Bool) (r : V) (l : List V) (z : V)
    (h : crossing s r l z = 0) (v : V) (hv : v ∈ l) : s v = s r := by
  induction l generalizing r with
  | nil => simp at hv
  | cons u l ih =>
    rw [crossing] at h
    have he : s u = s r := by
      by_contra h'
      simp [Ne.symm h'] at h
    rcases List.mem_cons.mp hv with rfl|h'
    · exact he
    · exact (ih u (by omega) h').trans he

theorem all_columns [Nontrivial I] {r : I × Bool} {l : List (I × Bool)}
    (ht : IsTour r l) : Fintype.card I ≤ shifts r l r := by
  have hu (i : I) : 1 ≤ up (sameColumn i) r l r := by
    by_contra! h
    have hzero : crossing (sameColumn i) r l r = 0 := by
      rw [closed_crossing]
      omega
    have he (v) : sameColumn i v = sameColumn i r := by
      rcases ht.2.2 v with rfl|hv
      · rfl
      · exact no_change _ _ _ _ hzero v hv
    obtain ⟨j,hj⟩ := exists_ne i
    have h' := (he (i,true)).trans (he (j,true)).symm
    simp [sameColumn,hj] at h'
  simpa [shifts] using (sum_le_sum (s := univ) (fun i _ => hu i))

/-- The comb inequality for an odd number of two-city teeth.
The handle is one full row. -/
theorem comb [Nontrivial I] (hodd : Odd (Fintype.card I))
    {r : I × Bool} {l : List (I × Bool)} (ht : IsTour r l) :
    3 * Fintype.card I + 1 ≤ crossing Prod.snd r l r + 2 * shifts r l r := by
  have hn : (r :: l).Nodup := List.nodup_cons.mpr ⟨ht.2.1,ht.1⟩
  have hu : (r :: l).toFinset = univ := by
    ext x
    simp only [List.mem_toFinset,List.mem_cons,mem_univ,iff_true]
    exact ht.2.2 x
  have hlen := List.toFinset_card_of_nodup hn
  rw [hu,card_univ,Fintype.card_prod,Fintype.card_bool,List.length_cons] at hlen
  have h := path_length r l r hn ht.2.1 (by
    intro h
    simp [h] at hlen)
  have hc := all_columns ht
  have he := closed_crossing Prod.snd r l
  obtain ⟨m,hm⟩ := hodd.exists_bit1
  omega

theorem tour_lower [Nontrivial I] (hodd : Odd (Fintype.card I))
    {r : I × Bool} {l : List (I × Bool)} (ht : IsTour r l) :
    4 * (Fintype.card I : ℝ) + 1 ≤ pathCost cost r l r := by
  have hc := comb hodd ht
  have hu := all_columns ht
  rw [path_identity]
  exact_mod_cast (show 4 * Fintype.card I + 1 ≤
    crossing Prod.snd r l r + 3 * shifts r l r by omega)

#print axioms comb
#print axioms tour_lower
section FractionalPoint

/-- Each vertical edge has weight one. All horizontal edges have equal weight.
Their total weight at each city is one. -/
noncomputable def point (u v : I × Bool) : ℝ :=
  if u.2 = v.2 then (if u.1 = v.1 then 0 else 1 / (Fintype.card I - 1 : ℝ))
  else if u.1 = v.1 then 1 else 0

private def row (S : Finset (I × Bool)) (b : Bool) : Finset I :=
  univ.filter fun i => (i,b) ∈ S

@[simp] private theorem mem_row {S : Finset (I × Bool)} {b : Bool} {i : I} :
    i ∈ row S b ↔ (i,b) ∈ S := by simp [row]

private theorem row_compl (S : Finset (I × Bool)) (b : Bool) :
    row Sᶜ b = (row S b)ᶜ := by ext; simp

private theorem by_rows (S : Finset (I × Bool)) (f : I × Bool → ℝ) :
    ∑ v ∈ S, f v =
      (∑ i ∈ row S true, f (i,true)) + ∑ i ∈ row S false, f (i,false) := by
  have hs : S = univ.filter (fun v => v ∈ S) := by ext; simp
  conv_lhs => rw [hs]
  simp only [row,sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]

private theorem horizontal (A : Finset I) (b : Bool) :
    ∑ i ∈ A, ∑ j ∈ Aᶜ, point (i,b) (j,b) =
      A.card * (Aᶜ.card : ℝ) / (Fintype.card I - 1 : ℝ) := by
  calc
    _ = ∑ _i ∈ A, ∑ _j ∈ Aᶜ, 1 / (Fintype.card I - 1 : ℝ) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      have h : i ≠ j := fun he => (mem_compl.mp hj) (he ▸ hi)
      simp [point,h]
    _ = _ := by simp [div_eq_mul_inv,mul_assoc]

private theorem vertical (A B : Finset I) (b : Bool) :
    ∑ i ∈ A, ∑ j ∈ Bᶜ, point (i,b) (j,!b) = ((A \ B).card : ℝ) := by
  have h : A.filter (fun i => i ∉ B) = A \ B := by ext; simp
  have hb : b ≠ !b := by cases b <;> decide
  simp [point,hb]
  simpa only [ite_not,h] using (sum_boole (α := ℝ) (fun i => i ∉ B) A)

private theorem point_cut (S : Finset (I × Bool)) :
    let A := row S true
    let B := row S false
    cutWeight point S = A.card * (Aᶜ.card : ℝ) / (Fintype.card I - 1 : ℝ) +
      B.card * (Bᶜ.card : ℝ) / (Fintype.card I - 1 : ℝ) +
      ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
  dsimp only
  unfold cutWeight crossWeight
  simp only [by_rows,row_compl,sum_add_distrib]
  rw [horizontal,horizontal,show (∑ i ∈ row S true, ∑ j ∈ (row S false)ᶜ,
    point (i,true) (j,false)) = _ from vertical (row S true) (row S false) true,
    show (∑ i ∈ row S false, ∑ j ∈ (row S true)ᶜ,
    point (i,false) (j,true)) = _ from vertical (row S false) (row S true) false]
  ring

variable [Nontrivial I]

omit [DecidableEq I] in
private theorem denom : 0 < (Fintype.card I - 1 : ℝ) :=
  sub_pos.mpr (by exact_mod_cast (Fintype.one_lt_card (α := I)))

private theorem split_row (A : Finset I) :
    ((if 0 < A.card ∧ A.card < Fintype.card I then 1 else 0 : ℕ) : ℝ) ≤
      A.card * (Aᶜ.card : ℝ) / (Fintype.card I - 1 : ℝ) := by
  apply (le_div_iff₀ denom).mpr
  split
  · rename_i h
    have hA : (1 : ℝ) ≤ A.card := by exact_mod_cast h.1
    have hB : (1 : ℝ) ≤ Aᶜ.card := by
      have hb : 1 ≤ Aᶜ.card := by rw [card_compl]; omega
      exact_mod_cast hb
    have hn : (A.card : ℝ) + Aᶜ.card = (Fintype.card I : ℝ) := by
      exact_mod_cast card_add_card_compl A
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Fintype I] [Nontrivial I] in
private theorem part_diff (A B : Finset I) : A.card ≤ (A \ B).card + B.card := by
  have hs : A ⊆ (A \ B) ∪ B := by
    intro v hv
    simp only [mem_union,mem_sdiff]
    tauto
  exact (card_le_card hs).trans (card_union_le _ _)

theorem subtour (S : Finset (I × Bool)) (hS : S.Nonempty) (hne : S ≠ univ) :
    2 ≤ cutWeight point S := by
  let A := row S true
  let B := row S false
  have hpos : 0 < A.card ∨ 0 < B.card := by
    obtain ⟨⟨i,b⟩,hi⟩ := hS
    cases b
    · exact .inr (card_pos.mpr ⟨i,mem_row.mpr hi⟩)
    · exact .inl (card_pos.mpr ⟨i,mem_row.mpr hi⟩)
  have hproper : A.card < Fintype.card I ∨ B.card < Fintype.card I := by
    by_contra! h
    have ha : A = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using h.1)
    have hb : B = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using h.2)
    apply hne
    ext ⟨i,b⟩
    cases b <;> simp only [mem_univ,iff_true]
    · exact mem_row.mp (show i ∈ B by rw [hb]; simp)
    · exact mem_row.mp (show i ∈ A by rw [ha]; simp)
  have hab := part_diff A B
  have hba := part_diff B A
  have ha := card_le_univ A
  have hb := card_le_univ B
  have hn : 1 < Fintype.card I := Fintype.one_lt_card
  have hnat : 2 ≤ (if 0 < A.card ∧ A.card < Fintype.card I then 1 else 0) +
      (if 0 < B.card ∧ B.card < Fintype.card I then 1 else 0) +
      (A \ B).card + (B \ A).card := by
    split_ifs <;> omega
  rw [point_cut]
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (split_row A)
    (split_row B)) le_rfl) le_rfl)
  exact_mod_cast hnat

private theorem weighted_row (u : I × Bool) (k : ℝ) :
    (∑ v, (if u.1 = v.1 then 1 else k) * point u v) = 1 + k := by
  rw [Fintype.sum_prod_type]
  let f := fun j : I => ∑ b : Bool, (if u.1 = j then 1 else k) * point u (j,b)
  change ∑ j, f j = _
  rw [← add_sum_erase univ f (mem_univ u.1)]
  have hfirst : f u.1 = 1 := by
    rcases u with ⟨i,b⟩
    cases b <;> simp [f,Fintype.sum_bool,point]
  have hrest : ∑ j ∈ univ.erase u.1, f j =
      ∑ _j ∈ univ.erase u.1, k * (1 / (Fintype.card I - 1 : ℝ)) := by
    apply sum_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1.symm
    rcases u with ⟨i,b⟩
    cases b <;> simp_all only [f,point,Fintype.sum_bool] <;> simp [hji]
  rw [hfirst,hrest,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Nat.cast_pred Fintype.card_pos]
  have hne : (Fintype.card I - 1 : ℝ) ≠ 0 := denom.ne'
  field_simp

theorem feasible : SubtourFeasible (point (I := I)) := by
  refine ⟨?_,?_,?_,?_,subtour⟩
  · intro u v
    simp only [point,eq_comm (a := u.1),eq_comm (a := u.2)]
  · intro v
    simp [point]
  · intro u v
    have h : 0 < (Fintype.card I - 1 : ℝ) := denom
    unfold point
    split_ifs <;> positivity
  · intro v
    have h : (∑ w, point v w) = 2 := by
      have hh := weighted_row v 1
      norm_num at hh
      exact hh
    unfold degree cutWeight crossWeight
    rw [sum_singleton,← h,← add_sum_erase univ (fun w => point v w) (mem_univ v),
      show point v v = 0 by simp [point],zero_add]
    congr 1
    ext w
    simp [eq_comm]

theorem point_value :
    objective (cost (I := I)) point = 4 * (Fintype.card I : ℝ) := by
  have h (u : I × Bool) : ∑ v, cost u v * point u v = 4 := by
    calc
      _ = ∑ v, (if u.1 = v.1 then 1 else 3) * point u v := by
        refine sum_congr rfl (fun v _ => ?_)
        unfold cost point
        split_ifs <;> ring
      _ = 4 := by rw [weighted_row]; norm_num
  simp [objective,h,Fintype.card_prod]
  ring

theorem point_optimal : IsLPOptimum (cost (I := I)) point :=
  ⟨feasible,fun _ hx => point_value.trans_le (lp_lower hx)⟩

/-- Each tour costs the fractional optimum plus one or more.
The costs satisfy the triangle inequality and strict column inequalities. -/
theorem odd_gap (hodd : Odd (Fintype.card I)) {r : I × Bool} {l : List (I × Bool)}
    (ht : IsTour r l) :
    IsLPOptimum (cost (I := I)) point ∧
    (∀ i : I, cutWeight point (column i) = 2) ∧
    objective (cost (I := I)) point + 1 ≤ pathCost cost r l r := by
  exact ⟨point_optimal,lp_columns point_optimal,by rw [point_value]; exact tour_lower hodd ht⟩

#print axioms feasible
#print axioms point_optimal
#print axioms odd_gap

end FractionalPoint

/-- The three disjoint two-city cuts are all the nontrivial splits
of a binary tree on six cities. -/
theorem six_city_gap :
    let r : Fin 3 × Bool := (0,false)
    let l : List (Fin 3 × Bool) := [(0,true),(1,true),(1,false),(2,false),(2,true)]
    IsLPOptimum (cost (I := Fin 3)) point ∧
    (∀ i : Fin 3, cutWeight point (column i) = 2) ∧
    objective (cost (I := Fin 3)) point = 12 ∧
    IsTour r l ∧ pathCost cost r l r = 13 ∧
    ∀ x : Fin 3 × Bool, ∀ t, IsTour x t → 13 ≤ pathCost cost x t x := by
  refine ⟨point_optimal,lp_columns point_optimal,?_,?_,?_,?_⟩
  · rw [point_value]
    norm_num
  · unfold IsTour
    decide +kernel
  · norm_num [pathCost,cost,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide]
  · intro x t ht
    have ho : Odd (Fintype.card (Fin 3)) := ⟨1,rfl⟩
    have h := tour_lower ho ht
    norm_num at h
    exact h

#print axioms six_city_gap

#print axioms strict
#print axioms lp_lower
#print axioms lp_columns

end CombGap
