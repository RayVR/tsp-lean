import PairFace
import PairTight
import PrismPoint
import SquareProjection

namespace PairLower

open Finset FractionalCuts LiftedSubtour PairCycle PairMarginals
open SelectedCutTours TSPRealTours TourHull

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The edge-indicator sum for one row cycle. -/
def rowCycle (r : I) (l : List I) (b : Bool) (u v : I × Bool) : ℝ :=
  ((arcs r l r).map fun e => edgeInd (e.1,b) (e.2,b) u v).sum

/-- The odd pair-cycle fractional point. -/
def point (r : I) (l : List I) (u v : I × Bool) : ℝ :=
  (∑ i : I, edgeInd (i,false) (i,true) u v) +
    (1 / 2 : ℝ) * (rowCycle r l false u v + rowCycle r l true u v)

private theorem cutWeight_add {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V → V → ℝ) (S : Finset V) :
    cutWeight (fun u v => x u v + y u v) S = cutWeight x S + cutWeight y S := by
  unfold cutWeight crossWeight
  simp_rw [Finset.sum_add_distrib]

private theorem cutWeight_mul {V : Type*} [Fintype V] [DecidableEq V]
    (a : ℝ) (x : V → V → ℝ) (S : Finset V) :
    cutWeight (fun u v => a * x u v) S = a * cutWeight x S := by
  unfold cutWeight crossWeight
  simp_rw [Finset.mul_sum]

private theorem cutWeight_finset_sum {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] (x : A → V → V → ℝ) (S : Finset V) :
    cutWeight (fun u v => ∑ a : A, x a u v) S = ∑ a : A, cutWeight (x a) S := by
  unfold cutWeight crossWeight
  calc
    ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ a, x a u v =
        ∑ u ∈ S, ∑ a, ∑ v ∈ Sᶜ, x a u v := by
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_comm
    _ = ∑ a, ∑ u ∈ S, ∑ v ∈ Sᶜ, x a u v := Finset.sum_comm

private theorem cutWeight_list_sum {V A : Type*} [Fintype V] [DecidableEq V]
    (xs : List A) (x : A → V → V → ℝ) (S : Finset V) :
    cutWeight (fun u v => (xs.map fun a => x a u v).sum) S =
      (xs.map fun a => cutWeight (x a) S).sum := by
  induction xs with
  | nil => simp [cutWeight,crossWeight]
  | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [cutWeight_add,ih]

private theorem edgeInd_symm {V : Type*} [DecidableEq V] (p q u v : V) :
    edgeInd p q u v = edgeInd p q v u := by
  unfold edgeInd
  rw [add_comm]
  congr 1 <;> simp [and_comm]

private theorem edgeInd_diag {V : Type*} [DecidableEq V] {p q : V} (hpq : p ≠ q) (u : V) :
    edgeInd p q u u = 0 := by
  unfold edgeInd
  have h₁ : ¬ (u = p ∧ u = q) := fun h => hpq (h.1.symm.trans h.2)
  have h₂ : ¬ (u = q ∧ u = p) := fun h => hpq (h.2.symm.trans h.1)
  simp [h₁,h₂]

private theorem edgeInd_nonneg {V : Type*} [DecidableEq V] (p q u v : V) :
    0 ≤ edgeInd p q u v := by
  unfold edgeInd
  split_ifs <;> norm_num

private theorem crossing_eq_sum_arcs {V : Type*} (s : V → Bool)
    (a z : V) (l : List V) :
    crossing s a l z =
      ((arcs a l z).map fun e => if s e.1 != s e.2 then 1 else 0).sum := by
  induction l generalizing a with
  | nil => simp [crossing]
  | cons b l ih => simp [crossing,ih]

private theorem edgeCut_membership {V : Type*} [DecidableEq V]
    (S : Finset V) (u v : V) :
    PrismPoint.edgeCut (decide (u ∈ S)) (decide (v ∈ S)) =
      ((if decide (u ∈ S) != decide (v ∈ S) then 1 else 0 : ℕ) : ℝ) := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [PrismPoint.edgeCut,hu,hv]

theorem cutWeight_rowCycle (r : I) (l : List I) (b : Bool)
    (S : Finset (I × Bool)) :
    cutWeight (rowCycle r l b) S =
      (crossing (fun i => decide ((i,b) ∈ S)) r l r : ℝ) := by
  change cutWeight (fun u v =>
    ((arcs r l r).map fun e => edgeInd (e.1,b) (e.2,b) u v).sum) S = _
  rw [cutWeight_list_sum,crossing_eq_sum_arcs]
  simp_rw [PrismPoint.cutWeight_edgeInd,edgeCut_membership]
  norm_cast
  simp [List.map_map,Function.comp_def]

/-- The columns with two row vertices on different sides. -/
def splitColumns (S : Finset (I × Bool)) : Finset I :=
  univ.filter fun i => decide ((i,false) ∈ S) != decide ((i,true) ∈ S)

private theorem vertical_cut (S : Finset (I × Bool)) :
    cutWeight (fun u v => ∑ i : I, edgeInd (i,false) (i,true) u v) S =
      (splitColumns S).card := by
  rw [cutWeight_finset_sum]
  simp_rw [PrismPoint.cutWeight_edgeInd,edgeCut_membership]
  rw [splitColumns,card_filter]
  norm_cast

theorem cutWeight_point (r : I) (l : List I) (S : Finset (I × Bool)) :
    cutWeight (point r l) S =
      (splitColumns S).card + (1 / 2 : ℝ) *
        ((crossing (fun i => decide ((i,false) ∈ S)) r l r : ℝ) +
          crossing (fun i => decide ((i,true) ∈ S)) r l r) := by
  unfold point
  rw [cutWeight_add,cutWeight_mul,cutWeight_add,vertical_cut,
    cutWeight_rowCycle,cutWeight_rowCycle]

omit [Fintype I] [DecidableEq I] in
private theorem isTour_columns {r : I} {l : List I} (h : IsColumnOrder (r :: l)) :
    IsTour r l := by
  rcases h with ⟨_,hnd,hall⟩
  rcases List.nodup_cons.mp hnd with ⟨hr,hl⟩
  exact ⟨hl,hr,fun i => List.mem_cons.mp (hall i)⟩

private theorem up_ge_one {V : Type*} (s : V → Bool) (a z : V) (l : List V)
    (ha : s a = false) (h : ∃ b ∈ l, s b = true) : 1 ≤ up s a l z := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
      cases hb : s b
      · obtain ⟨v,hv,hvt⟩ := h
        rcases List.mem_cons.mp hv with rfl | hv
        · simp [hb] at hvt
        · simpa [up,ha,hb] using ih b hb ⟨v,hv,hvt⟩
      · simp [up,ha,hb]

private theorem crossing_ge_two {V : Type*} (s : V → Bool)
    {r : V} {l : List V} (ht : IsTour r l) (hn : ∃ u v, s u ≠ s v) :
    2 ≤ crossing s r l r := by
  obtain ⟨u,v,huv⟩ := hn
  have hf : ∃ w, s w = false := by
    by_cases hu : s u = false
    · exact ⟨u,hu⟩
    · have hv : s v = false := by cases hs : s u <;> cases ht : s v <;> simp_all
      exact ⟨v,hv⟩
  have ht' : ∃ w, s w = true := by
    by_cases hu : s u = true
    · exact ⟨u,hu⟩
    · have hv : s v = true := by cases hs : s u <;> cases ht : s v <;> simp_all
      exact ⟨v,hv⟩
  cases hr : s r
  · obtain ⟨v,hv⟩ := ht'
    have hvr : v ≠ r := by intro h; subst v; simp [hr] at hv
    have hu := up_ge_one s r r l hr ⟨v,(ht.2.2 v).resolve_left hvr,hv⟩
    have hc := closed_crossing s r l
    omega
  · rw [← crossing_compl s r r l]
    obtain ⟨u,hu⟩ := hf
    have hur : u ≠ r := by intro h; subst u; simp [hr] at hu
    have hrc : sᶜ r = false := by simp [Bool.compl_eq_bnot,hr]
    have huc : sᶜ u = true := by simp [Bool.compl_eq_bnot,hu]
    have hu1 := up_ge_one sᶜ r r l hrc ⟨u,(ht.2.2 u).resolve_left hur,huc⟩
    have hc := closed_crossing sᶜ r l
    omega

private theorem point_subtour {r : I} {l : List I}
    (hord : IsColumnOrder (r :: l)) (hcard : 3 ≤ Fintype.card I)
    (S : Finset (I × Bool))
    (hS : S.Nonempty) (hproper : S ≠ univ) :
    2 ≤ cutWeight (point r l) S := by
  let sf := fun i : I => decide ((i,false) ∈ S)
  let st := fun i : I => decide ((i,true) ∈ S)
  let k := (splitColumns S).card
  have htour := isTour_columns hord
  have hcrossF : 0 ≤ (crossing sf r l r : ℝ) := Nat.cast_nonneg _
  have hcrossT : 0 ≤ (crossing st r l r : ℝ) := Nat.cast_nonneg _
  rw [cutWeight_point]
  change 2 ≤ (k : ℝ) + (1 / 2 : ℝ) *
    ((crossing sf r l r : ℝ) + crossing st r l r)
  by_cases hk2 : 2 ≤ k
  · exact le_add_of_le_of_nonneg (by exact_mod_cast hk2)
      (mul_nonneg (by norm_num) (add_nonneg hcrossF hcrossT))
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with hk | hk
  · have heq (i : I) : sf i = st i := by
      by_cases hf : (i,false) ∈ S <;> by_cases ht : (i,true) ∈ S
      · simp [sf,st,hf,ht]
      · have hi : i ∈ splitColumns S := by simp [splitColumns,hf,ht]
        have : 0 < k := card_pos.mpr ⟨i,hi⟩
        omega
      · have hi : i ∈ splitColumns S := by simp [splitColumns,hf,ht]
        have : 0 < k := card_pos.mpr ⟨i,hi⟩
        omega
      · simp [sf,st,hf,ht]
    obtain ⟨u,huS⟩ := hS
    have hnotall : ¬ ∀ v : I × Bool, v ∈ S := fun hall => hproper (eq_univ_of_forall hall)
    obtain ⟨v,hvS⟩ := not_forall.mp hnotall
    have huF : sf u.1 = true := by
      rcases u with ⟨i,b⟩
      cases b
      · simpa [sf] using huS
      · have hut : st i = true := by simpa [st] using huS
        rw [heq i]
        exact hut
    have huT : st u.1 = true := by rw [← heq]; exact huF
    have hvF : sf v.1 = false := by
      rcases v with ⟨i,b⟩
      cases b
      · simpa [sf] using hvS
      · have hvt : st i = false := by simpa [st] using hvS
        rw [heq i]
        exact hvt
    have hvT : st v.1 = false := by rw [← heq]; exact hvF
    have hcF := crossing_ge_two sf htour ⟨u.1,v.1,by simp [huF,hvF]⟩
    have hcT := crossing_ge_two st htour ⟨u.1,v.1,by simp [huT,hvT]⟩
    rw [hk]
    norm_num
    have hsum : (4 : ℝ) ≤
        (crossing sf r l r : ℝ) + crossing st r l r := by exact_mod_cast Nat.add_le_add hcF hcT
    linarith
  · have hnon : (∃ u v, sf u ≠ sf v) ∨ (∃ u v, st u ≠ st v) := by
      by_cases hf : ∃ u v, sf u ≠ sf v
      · exact Or.inl hf
      by_cases ht : ∃ u v, st u ≠ st v
      · exact Or.inr ht
      push_neg at hf ht
      have hkpos : 0 < (splitColumns S).card := by change 0 < k; omega
      obtain ⟨i,hi⟩ : (splitColumns S).Nonempty := card_pos.mp hkpos
      have hall : splitColumns S = univ := by
        apply eq_univ_of_forall
        intro z
        have hfi := hf z i
        have hti := ht z i
        have hisplit : sf i ≠ st i := by simpa [splitColumns,sf,st] using hi
        have hzsplit : sf z ≠ st z := fun he => hisplit (hfi.symm.trans (he.trans hti))
        by_cases hzf : (z,false) ∈ S <;> by_cases hzt : (z,true) ∈ S
        · simp [sf,st,hzf,hzt] at hzsplit
        · simp [splitColumns,hzf,hzt]
        · simp [splitColumns,hzf,hzt]
        · simp [sf,st,hzf,hzt] at hzsplit
      have hcard : k = Fintype.card I := by rw [show k = (splitColumns S).card from rfl,
        hall,card_univ]
      omega
    rcases hnon with hnon | hnon
    · have hc := crossing_ge_two sf htour hnon
      rw [hk]
      norm_num
      have hc' : (2 : ℝ) ≤ crossing sf r l r := by exact_mod_cast hc
      linarith
    · have hc := crossing_ge_two st htour hnon
      rw [hk]
      norm_num
      have hc' : (2 : ℝ) ≤ crossing st r l r := by exact_mod_cast hc
      linarith

omit [Fintype I] [DecidableEq I] in
private theorem crossing_oriented (s : I → Bool) (a z : I) (l : List I)
    (σ : I → Bool) :
    crossing (fun v : I × Bool => s v.1) (a,σ a)
      ((a,!(σ a)) :: orientedVertices l σ) (z,σ z) = crossing s a l z := by
  induction l generalizing a with
  | nil => simp [crossing]
  | cons b l ih =>
      have h := ih b
      have h' : crossing (fun v : I × Bool => s v.1) (b,!σ b)
          (orientedVertices l σ) (z,σ z) = crossing s b l z := by
        simpa [crossing] using h
      simp [orientedVertices_cons,crossing,h']

private theorem column_crossing {r : I} {l : List I}
    (hcycle : IsSeparatedCycle r l) (hcard : 3 ≤ Fintype.card I) (i : I) :
    crossing (fun z => decide (z = i)) r l r = 2 := by
  have h := PairTight.oriented_column_crossing hcycle.columnOrder hcard
    (fun _ => false) i
  have h' : crossing (fun v : I × Bool => decide (v.1 = i)) (r,false)
      ((r,true) :: orientedVertices l (fun _ => false)) (r,false) = 2 := by
    simpa [pairCut,orientedAnchor,orientedTail] using h
  have he := crossing_oriented (fun z => decide (z = i)) r r l (fun _ => false)
  have he' : crossing (fun v : I × Bool => decide (v.1 = i)) (r,false)
      ((r,true) :: orientedVertices l (fun _ => false)) (r,false) =
        crossing (fun z => decide (z = i)) r l r := by simpa using he
  rw [he'] at h'
  exact h'

omit [Fintype I] [DecidableEq I] in
private theorem crossing_const_aux (b : Bool) (a z : I) (l : List I) :
    crossing (fun _ : I => b) a l z = 0 := by
  induction l generalizing a with
  | nil => simp [crossing]
  | cons i l ih => simp [crossing,ih]

private theorem singleton_row_crossing {r : I} {l : List I}
    (hcycle : IsSeparatedCycle r l) (hcard : 3 ≤ Fintype.card I)
    (u : I × Bool) (b : Bool) :
    crossing (fun i => decide ((i,b) ∈ ({u} : Finset (I × Bool)))) r l r =
      if b = u.2 then 2 else 0 := by
  by_cases hb : b = u.2
  · rw [if_pos hb]
    have hc := column_crossing hcycle hcard u.1
    have heq : (fun i => decide ((i,b) ∈ ({u} : Finset (I × Bool)))) =
        fun i => decide (i = u.1) := by
      funext i
      rcases u with ⟨j,c⟩
      change b = c at hb
      subst c
      simp
    rw [heq]
    exact hc
  · rw [if_neg hb]
    have heq : (fun i => decide ((i,b) ∈ ({u} : Finset (I × Bool)))) = fun _ => false := by
      funext i
      rcases u with ⟨j,c⟩
      simp only [mem_singleton,Prod.mk.injEq,decide_eq_false_iff_not]
      exact fun h => hb h.2
    rw [heq,crossing_const_aux]

private theorem singleton_cut {r : I} {l : List I}
    (hcycle : IsSeparatedCycle r l) (hcard : 3 ≤ Fintype.card I)
    (u : I × Bool) : cutWeight (point r l) {u} = 2 := by
  have hsplit : splitColumns ({u} : Finset (I × Bool)) = {u.1} := by
    ext i
    rcases u with ⟨j,b⟩
    cases b <;> simp [splitColumns]
  rw [cutWeight_point,hsplit,card_singleton,
    singleton_row_crossing hcycle hcard u false,
    singleton_row_crossing hcycle hcard u true]
  cases u.2 <;> norm_num

theorem feasible {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) :
    SubtourFeasible (point r l) := by
  refine ⟨?_,?_,?_,?_,point_subtour hcycle.columnOrder hcard⟩
  · intro u v
    unfold point rowCycle
    simp_rw [edgeInd_symm]
  · intro u
    have hv : (∑ i : I, edgeInd (i,false) (i,true) u u) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact edgeInd_diag (by simp) u
    have hz (b : Bool) : rowCycle r l b u u = 0 := by
      unfold rowCycle
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact edgeInd_diag (fun h => hcycle.link_ne e.1 e.2 he (Prod.mk.inj h).1) u
    unfold point
    rw [hv,hz,hz]
    norm_num
  · intro u v
    have hv : 0 ≤ ∑ i : I, edgeInd (i,false) (i,true) u v :=
      Finset.sum_nonneg fun i _ => edgeInd_nonneg _ _ _ _
    have hr (b : Bool) : 0 ≤ rowCycle r l b u v := by
      unfold rowCycle
      apply List.sum_nonneg
      intro x hx
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
      exact edgeInd_nonneg _ _ _ _
    unfold point
    exact add_nonneg hv (mul_nonneg (by norm_num) (add_nonneg (hr false) (hr true)))
  · intro u
    exact singleton_cut hcycle hcard u

private theorem adjacent_crossing {r i j : I} {l : List I}
    (hcycle : IsSeparatedCycle r l) (hcard : 3 ≤ Fintype.card I)
    (hij : (i,j) ∈ arcs r l r) :
    crossing (fun z => decide (z = i ∨ z = j)) r l r = 2 := by
  have h := PairTight.oriented_adjacent_crossing hcycle hcard hij (fun _ => false)
  have hu : unionCut i j = fun v : I × Bool => decide (v.1 = i ∨ v.1 = j) := by
    funext v
    rfl
  rw [hu] at h
  have h' : crossing (fun v : I × Bool => decide (v.1 = i ∨ v.1 = j)) (r,false)
      ((r,true) :: orientedVertices l (fun _ => false)) (r,false) = 2 := by
    simpa [orientedAnchor,orientedTail] using h
  have he := crossing_oriented (fun z => decide (z = i ∨ z = j))
    r r l (fun _ => false)
  have he' : crossing (fun v : I × Bool => decide (v.1 = i ∨ v.1 = j)) (r,false)
      ((r,true) :: orientedVertices l (fun _ => false)) (r,false) =
        crossing (fun z => decide (z = i ∨ z = j)) r l r := by simpa using he
  rw [he'] at h'
  exact h'

theorem column_tight {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) (i : I) :
    cutWeight (point r l) (CombGap.column i) = 2 := by
  have hs : splitColumns (CombGap.column i) = ∅ := by
    ext z
    simp [splitColumns,CombGap.column]
  rw [cutWeight_point,hs,card_empty]
  have hc := column_crossing hcycle hcard i
  have hf : (fun z => decide ((z,false) ∈ CombGap.column i)) =
      fun z => decide (z = i) := by funext z; simp [CombGap.column]
  have ht : (fun z => decide ((z,true) ∈ CombGap.column i)) =
      fun z => decide (z = i) := by funext z; simp [CombGap.column]
  rw [hf,ht,hc]
  norm_num

theorem adjacent_tight {r i j : I} {l : List I}
    (hcycle : IsSeparatedCycle r l) (hcard : 3 ≤ Fintype.card I)
    (hij : (i,j) ∈ arcs r l r) :
    cutWeight (point r l) (CombGap.column i ∪ CombGap.column j) = 2 := by
  have hs : splitColumns (CombGap.column i ∪ CombGap.column j) = ∅ := by
    ext z
    simp [splitColumns,CombGap.column]
  rw [cutWeight_point,hs,card_empty]
  have hc := adjacent_crossing hcycle hcard hij
  have hf : (fun z => decide ((z,false) ∈ CombGap.column i ∪ CombGap.column j)) =
      fun z => decide (z = i ∨ z = j) := by
    funext z
    simp [CombGap.column]
  have ht : (fun z => decide ((z,true) ∈ CombGap.column i ∪ CombGap.column j)) =
      fun z => decide (z = i ∨ z = j) := by
    funext z
    simp [CombGap.column]
  rw [hf,ht,hc]
  norm_num

theorem all_cuts_tight {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) :
    Tight (PairFace.cuts r l) (point r l) := by
  intro A hA _ _
  rw [PairFace.cuts,mem_union] at hA
  rcases hA with hA | hA
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact column_tight hcycle hcard i
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hA
    exact adjacent_tight hcycle hcard (by simpa using he)

private theorem objective_add {V : Type*} [Fintype V]
    (c x y : V → V → ℝ) :
    objective c (fun u v => x u v + y u v) = objective c x + objective c y := by
  unfold objective
  simp_rw [mul_add,Finset.sum_add_distrib]
  ring

private theorem objective_mul {V : Type*} [Fintype V]
    (a : ℝ) (c x : V → V → ℝ) :
    objective c (fun u v => a * x u v) = a * objective c x := by
  unfold objective
  have hterm : ∀ u v : V, c u v * (a * x u v) = a * (c u v * x u v) := by
    intros
    ring
  simp_rw [hterm,← Finset.mul_sum]
  ring

private theorem objective_finset_sum {V A : Type*} [Fintype V] [Fintype A]
    (c : V → V → ℝ) (x : A → V → V → ℝ) :
    objective c (fun u v => ∑ a : A, x a u v) = ∑ a : A, objective c (x a) := by
  unfold objective
  have heq : (∑ u : V, ∑ v : V, c u v * ∑ a : A, x a u v) =
      ∑ a : A, ∑ u : V, ∑ v : V, c u v * x a u v := by
    simp_rw [Finset.mul_sum]
    calc
      ∑ u : V, ∑ v : V, ∑ a : A, c u v * x a u v =
          ∑ u : V, ∑ a : A, ∑ v : V, c u v * x a u v := by
            apply Finset.sum_congr rfl
            intro u _
            exact Finset.sum_comm
      _ = ∑ a : A, ∑ u : V, ∑ v : V, c u v * x a u v := Finset.sum_comm
  rw [heq,Finset.mul_sum]

private theorem objective_list_sum {V A : Type*} [Fintype V]
    (c : V → V → ℝ) (xs : List A) (x : A → V → V → ℝ) :
    objective c (fun u v => (xs.map fun a => x a u v).sum) =
      (xs.map fun a => objective c (x a)).sum := by
  induction xs with
  | nil => simp [objective]
  | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [objective_add,ih]

private theorem objective_edgeInd {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u) (p q : V) :
    objective c (edgeInd p q) = c p q := by
  unfold objective edgeInd
  have hpair (a b : V) :
      (∑ u : V, ∑ v : V, c u v * (if u = a ∧ v = b then (1 : ℝ) else 0)) = c a b := by
    have hinner (u : V) :
        (∑ v : V, c u v * (if u = a ∧ v = b then (1 : ℝ) else 0)) =
          if u = a then c u b else 0 := by
      by_cases hua : u = a
      · subst u
        simp
      · simp [hua]
    simp_rw [hinner]
    simp
  simp_rw [mul_add,Finset.sum_add_distrib,hpair]
  rw [hc q p]
  ring

private theorem order_length {r : I} {l : List I} (hord : IsColumnOrder (r :: l)) :
    (arcs r l r).length = Fintype.card I := by
  have hfin : (r :: l).toFinset = univ := by
    ext i
    simp only [List.mem_toFinset,mem_univ,iff_true]
    exact hord.2.2 i
  have hcols : (r :: l).length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup hord.2.1,hfin,card_univ]
  simpa [arcs] using hcols

private theorem objective_rowCycle {r : I} {l : List I}
    (hcycle : IsSeparatedCycle r l) (b : Bool) :
    objective CombGap.cost (rowCycle r l b) = 3 * (Fintype.card I : ℝ) := by
  change objective CombGap.cost (fun u v =>
    ((arcs r l r).map fun e => edgeInd (e.1,b) (e.2,b) u v).sum) = _
  rw [objective_list_sum]
  simp_rw [objective_edgeInd CombGap.symm]
  have heq : ((arcs r l r).map fun e => CombGap.cost (e.1,b) (e.2,b)).sum =
      ((arcs r l r).map fun _ => (3 : ℝ)).sum := by
    congr 1
    apply List.map_congr_left
    intro e he
    simp [CombGap.cost,hcycle.link_ne e.1 e.2 he]
  rw [heq]
  simp [order_length hcycle.columnOrder]
  ring

theorem point_value {r : I} {l : List I} (hcycle : IsSeparatedCycle r l) :
    objective CombGap.cost (point r l) = 4 * (Fintype.card I : ℝ) := by
  unfold point
  rw [objective_add,objective_mul,objective_add,objective_finset_sum,
    objective_rowCycle hcycle false,objective_rowCycle hcycle true]
  have hv : (∑ i : I, objective CombGap.cost (edgeInd (i,false) (i,true))) =
      Fintype.card I := by
    simp_rw [objective_edgeInd CombGap.symm]
    simp [CombGap.cost]
  rw [hv]
  ring

theorem point_optimal {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) : IsLPOptimum CombGap.cost (point r l) := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨feasible hcycle hcard,
    fun _ hx => (point_value hcycle).trans_le (CombGap.lp_lower hx)⟩

theorem point_le_one {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) (u v : I × Bool) : point r l u v ≤ 1 := by
  by_cases huv : u = v
  · subst v
    rw [(feasible hcycle hcard).diag_zero]
    norm_num
  have hproper : ({u,v} : Finset (I × Bool)) ≠ univ := by
    intro he
    have hc := congrArg Finset.card he
    simp [huv,Fintype.card_prod,Fintype.card_bool] at hc
    omega
  have hsub := (feasible hcycle hcard).subtour {u,v} (insert_nonempty _ _) hproper
  rw [TourMoments.cut_pair (feasible hcycle hcard) huv] at hsub
  linarith

theorem every_tour_cost (hodd : Odd (Fintype.card I))
    (hcard : 3 ≤ Fintype.card I) {a : I × Bool} {xs : List (I × Bool)}
    (ht : IsTour a xs) :
    4 * (Fintype.card I : ℝ) + 1 ≤ pathCost CombGap.cost a xs a := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact CombGap.tour_lower hodd ht

theorem lifted_feasible {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) : LiftedSubtour.feasible 1 (point r l) :=
  TourMoments.feasible_of_box (feasible hcycle hcard) (point_le_one hcycle hcard)

theorem signed_zero_member {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) :
    point r l ∈ BinaryFace.projection 0 (PairFace.cuts r l) := by
  let m := SubtourSquares.pointMoments (point r l)
  have hm := SquareProjection.pointMoments_subtourSOS_zero (point r l)
    (lifted_feasible hcycle hcard)
  refine ⟨all_cuts_tight hcycle hcard,m,hm.signed,?_⟩
  funext u v
  simp [m,SubtourSquares.pointMoments]

/-- `SubtourSOS 0` is the order-one SOS relaxation. -/
theorem sos_order_one_member {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) :
    point r l ∈ SubtourSquares.projection 0 (PairFace.cuts r l) := by
  let m := SubtourSquares.pointMoments (point r l)
  refine ⟨all_cuts_tight hcycle hcard,m,
    SquareProjection.pointMoments_subtourSOS_zero (point r l) (lifted_feasible hcycle hcard),?_⟩
  funext u v
  simp [m,SubtourSquares.pointMoments]

theorem point_not_tour_hull
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I)
    (a : I × Bool) (r j : I) (tail : List I)
    (hcycle : IsSeparatedCycle r (j :: tail)) :
    point r (j :: tail) ∉
      convexHull ℝ {x ∈ points a | Tight (PairFace.cuts r (j :: tail)) x} := by
  intro hhull
  have hp := BinaryFace.hull_subset a 1 (PairFace.cuts r (j :: tail)) hhull
  rcases hp with ⟨_,m,hm,heq⟩
  have hcolumn : ∀ i,
      cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2 := by
    intro i
    rw [← heq]
    exact column_tight hcycle hcard i
  have hpair : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight (fun u v => m {(u,v)})
        (CombGap.column i ∪ CombGap.column k) = 2 := by
    intro i k hik
    rw [← heq]
    exact adjacent_tight hcycle hcard hik
  have hdp := PairLifting.signed_one_cycle_bound hm hcard CombGap.cost CombGap.symm
    r j tail hcycle hcolumn hpair
  let result := dpSolve CombGap.cost r (j :: tail)
  have htour : IsTour (result.anchor r) (result.tail r (j :: tail)) :=
    dpSolve_witness_isTour CombGap.cost r (j :: tail) hcycle.columnOrder
  have hcost : pathCost CombGap.cost (result.anchor r) (result.tail r (j :: tail))
      (result.anchor r) = dpMinCost CombGap.cost r (j :: tail) :=
    dpSolve_witness_pathCost CombGap.cost r (j :: tail)
  have hlower := every_tour_cost hodd hcard htour
  rw [hcost] at hlower
  have hvalue : objective CombGap.cost (fun u v => m {(u,v)}) =
      4 * (Fintype.card I : ℝ) := by
    rw [← heq]
    exact point_value hcycle
  linarith

theorem signed_zero_separation
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I)
    (a : I × Bool) (r j : I) (tail : List I)
    (hcycle : IsSeparatedCycle r (j :: tail)) :
    point r (j :: tail) ∈ BinaryFace.projection 0 (PairFace.cuts r (j :: tail)) ∧
      point r (j :: tail) ∉
        convexHull ℝ {x ∈ points a | Tight (PairFace.cuts r (j :: tail)) x} :=
  ⟨signed_zero_member hcycle hcard,point_not_tour_hull hodd hcard a r j tail hcycle⟩

theorem sos_order_one_separation
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I)
    (a : I × Bool) (r j : I) (tail : List I)
    (hcycle : IsSeparatedCycle r (j :: tail)) :
    point r (j :: tail) ∈ SubtourSquares.projection 0 (PairFace.cuts r (j :: tail)) ∧
      point r (j :: tail) ∉
        convexHull ℝ {x ∈ points a | Tight (PairFace.cuts r (j :: tail)) x} :=
  ⟨sos_order_one_member hcycle hcard,point_not_tour_hull hodd hcard a r j tail hcycle⟩

#print axioms feasible
#print axioms all_cuts_tight
#print axioms point_value
#print axioms point_optimal
#print axioms every_tour_cost
#print axioms signed_zero_separation
#print axioms sos_order_one_separation

end

end PairLower
