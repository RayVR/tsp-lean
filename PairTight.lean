import PairLifting

namespace PairTight
open Finset FractionalCuts LiftedSubtour PairCycle SelectedCutTours TSPRealTours

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [DecidableEq I] [Fintype I]

private theorem pathCost_cut_eq_crossing {V : Type*} (s : V → Bool)
    (a : V) (l : List V) (z : V) :
    pathCost (fun u v => if s u != s v then (1 : ℝ) else 0) a l z =
      (crossing s a l z : ℝ) := by
  induction l generalizing a with
  | nil =>
      cases hs : s a != s z <;> simp [pathCost,crossing,hs]
  | cons b l ih =>
      rw [pathCost,crossing,ih b]
      split <;> norm_num

private theorem crossing_false_to_true {V : Type*} {s : V → Bool}
    {a z : V} (ha : s a = false) (hz : s z = true)
    (l : List V) (hl : ∀ v ∈ l, s v = false) :
    crossing s a l z = 1 := by
  induction l generalizing a with
  | nil => simp [crossing,ha,hz]
  | cons b l ih =>
      have hb := hl b (by simp)
      rw [crossing,ha,hb,if_neg (by decide),zero_add]
      exact ih hb (fun v hv => hl v (by simp [hv]))

private theorem crossing_true_false {V : Type*} {s : V → Bool}
    {a b z : V} (ha : s a = true) (hz : s z = true) (hb : s b = false)
    (p q : List V) (hp : ∀ v ∈ p, s v = true)
    (hq : ∀ v ∈ q, s v = false) :
    crossing s a (p ++ b :: q) z = 2 := by
  induction p generalizing a with
  | nil =>
      change (if s a != s b then 1 else 0) + crossing s b q z = 2
      rw [crossing_false_to_true hb hz q hq,ha,hb]
      norm_num
  | cons v p ih =>
      have hv := hp v (by simp)
      change (if s a != s v then 1 else 0) + crossing s v (p ++ b :: q) z = 2
      rw [ha,hv]
      norm_num
      exact ih hv (fun w hw => hp w (by simp [hw]))

omit [DecidableEq I] [Fintype I] in
private theorem mem_oriented_fst {cols : List I} {σ : I → Bool} {v : I × Bool}
    (hv : v ∈ orientedVertices cols σ) : v.1 ∈ cols := by
  have h := (mem_orientedVerticesOfPairs (cols.map fun i => (i,σ i)) v.1 v.2).mp hv
  simpa [orientedVertices,Function.comp_def] using h

private theorem rotation_perm {V : Type*} {a b : List V}
    (h : IsCyclicRotation a b) : a.Perm b := by
  rcases h with ⟨p,q,rfl,rfl⟩
  exact List.perm_append_comm

omit [DecidableEq I] [Fintype I] in
private theorem isTour_columns {r : I} {l : List I} (h : IsColumnOrder (r :: l)) :
    IsTour r l := by
  rcases h with ⟨_,hnd,hall⟩
  rcases List.nodup_cons.mp hnd with ⟨hr,hl⟩
  exact ⟨hl,hr,fun i => List.mem_cons.mp (hall i)⟩

omit [DecidableEq I] [Fintype I] in
private theorem exists_rotation_of_arc {r i j : I} {l : List I}
    (hord : IsColumnOrder (r :: l))
    (hij : (i,j) ∈ arcs r l r) (hijne : i ≠ j) :
    ∃ rest : List I, IsCyclicRotation (r :: l) (i :: j :: rest) := by
  have hi : i ∈ r :: l := List.mem_cons.mpr ((isTour_columns hord).2.2 i)
  obtain ⟨p,q,hcols⟩ := List.append_of_mem hi
  have hrot : IsCyclicRotation (r :: l) (i :: (q ++ p)) :=
    ⟨p,i :: q,hcols,rfl⟩
  cases hrest : q ++ p with
  | nil =>
      have hj : j ∈ r :: l := List.mem_cons.mpr ((isTour_columns hord).2.2 j)
      have hj' : j ∈ [i] := by
        have := (rotation_perm hrot).mem_iff.mp hj
        simpa [hrest] using this
      have hji : j = i := by simpa using hj'
      exact (hijne hji.symm).elim
  | cons k rest =>
      have hik : (i,k) ∈ arcs r l r := by
        cases p with
        | nil =>
            simp only [List.nil_append,List.append_nil] at hcols hrest
            rw [hrest] at hcols
            cases hcols
            simp
        | cons a p =>
            simp only [List.cons_append,List.cons.injEq] at hcols
            rcases hcols with ⟨rfl,hl⟩
            cases q with
            | nil =>
                simp only [List.nil_append] at hrest hl
                have hkr : k = r := by
                  have hh := congrArg List.head? hrest
                  simpa using hh.symm
                subst k
                subst l
                rw [arcs_split]
                simp
            | cons z q =>
                simp only [List.cons_append,List.cons.injEq] at hrest
                have hkz : k = z := hrest.1.symm
                subst k
                subst l
                rw [arcs_split]
                simp
      have ht := isTour_columns hord
      have heq : (i,j) = (i,k) :=
        List.inj_on_of_nodup_map (arcs_nodup ht).1 hij hik rfl
      have hjk : j = k := (Prod.mk.inj heq).2
      subst k
      exact ⟨rest,by simpa [hrest] using hrot⟩

private theorem crossing_of_rotation {V : Type*} {s : V → Bool}
    {a b : V} {xs ys : List V} (hrot : IsCyclicRotation (a :: xs) (b :: ys)) :
    crossing s a xs a = crossing s b ys b := by
  let c := fun u v : V => if s u != s v then (1 : ℝ) else 0
  have hp := pathCost_of_cyclicRotation c hrot
  have ha := pathCost_cut_eq_crossing s a xs a
  have hb := pathCost_cut_eq_crossing s b ys b
  dsimp only [c] at hp
  rw [ha,hb] at hp
  exact_mod_cast hp

omit [DecidableEq I] [Fintype I] in
private theorem exists_rotation_start {r i : I} {l : List I}
    (hord : IsColumnOrder (r :: l)) :
    ∃ rest : List I, IsCyclicRotation (r :: l) (i :: rest) := by
  have hi : i ∈ r :: l := hord.2.2 i
  obtain ⟨p,q,hcols⟩ := List.append_of_mem hi
  exact ⟨q ++ p,⟨p,i :: q,hcols,rfl⟩⟩

omit [DecidableEq I] in
private theorem columnOrder_length {cols : List I} (hord : IsColumnOrder cols) :
    cols.length = Fintype.card I := by
  classical
  have hfin : cols.toFinset = univ := by
    ext i
    simp [hord.2.2 i]
  rw [← List.toFinset_card_of_nodup hord.2.1,hfin,card_univ]

/-- A canonical pair-cycle tour crosses each column two times. -/
theorem oriented_column_crossing {r : I} {l : List I}
    (hord : IsColumnOrder (r :: l)) (hcard : 3 ≤ Fintype.card I)
    (σ : I → Bool) (i : I) :
    crossing (pairCut i) (orientedAnchor r σ) (orientedTail r l σ)
      (orientedAnchor r σ) = 2 := by
  obtain ⟨rest,hrot⟩ := exists_rotation_start (i := i) hord
  have hlen : 3 ≤ (i :: rest).length := by
    have h₁ := columnOrder_length hord
    have h₂ := (rotation_perm hrot).length_eq
    omega
  cases rest with
  | nil => simp at hlen
  | cons j tail =>
      have hnd : (i :: j :: tail).Nodup :=
        (rotation_perm hrot).nodup_iff.mp hord.2.1
      have hij : j ≠ i := by
        have hij' : i ≠ j := by simp_all
        exact Ne.symm hij'
      have hiTail : i ∉ tail := by simp_all
      have hout : ∀ v ∈ orientedVertices (j :: tail) σ, pairCut i v = false := by
        intro v hv
        have hvcol := mem_oriented_fst hv
        simp only [List.mem_cons] at hvcol
        rcases hvcol with rfl | hvcol
        · simp [pairCut,hij]
        · have hvi : v.1 ≠ i := fun he => hiTail (he ▸ hvcol)
          simp [pairCut,hvi]
      have hcalc : crossing (pairCut i) (orientedAnchor i σ)
          (orientedTail i (j :: tail) σ) (orientedAnchor i σ) = 2 := by
        unfold orientedAnchor orientedTail
        rw [orientedVertices_cons]
        apply crossing_true_false (p := [(i,!(σ i))]) (q := (j,!(σ j)) :: orientedVertices tail σ)
        · simp [pairCut]
        · simp [pairCut]
        · exact hout (j,σ j) (by simp)
        · intro v hv
          simp only [List.mem_singleton] at hv
          subst v
          simp [pairCut]
        · intro v hv
          apply hout v
          exact List.mem_cons_of_mem (j,σ j) hv
      have hvrot := isCyclicRotation_orientedVertices hrot σ
      have heq := crossing_of_rotation (s := pairCut i) hvrot
      exact heq.trans hcalc

/-- A canonical pair-cycle tour crosses each adjacent column union two times. -/
theorem oriented_adjacent_crossing {r i j : I} {l : List I}
    (hcycle : PairMarginals.IsSeparatedCycle r l) (hcard : 3 ≤ Fintype.card I)
    (hij : (i,j) ∈ arcs r l r) (σ : I → Bool) :
    crossing (unionCut i j) (orientedAnchor r σ) (orientedTail r l σ)
      (orientedAnchor r σ) = 2 := by
  obtain ⟨rest,hrot⟩ := exists_rotation_of_arc hcycle.columnOrder hij
    (hcycle.link_ne i j hij)
  have hlen : 3 ≤ (i :: j :: rest).length := by
    have h₁ := columnOrder_length hcycle.columnOrder
    have h₂ := (rotation_perm hrot).length_eq
    omega
  cases rest with
  | nil => simp at hlen
  | cons k tail =>
      have hnd : (i :: j :: k :: tail).Nodup :=
        (rotation_perm hrot).nodup_iff.mp hcycle.columnOrder.2.1
      have hik : k ≠ i := by
        have : i ≠ k := by simp_all
        exact Ne.symm this
      have hjk : k ≠ j := by
        have : j ≠ k := by simp_all
        exact Ne.symm this
      have hiTail : i ∉ tail := by simp_all
      have hjTail : j ∉ tail := by simp_all
      have hout : ∀ v ∈ orientedVertices (k :: tail) σ, unionCut i j v = false := by
        intro v hv
        have hvcol := mem_oriented_fst hv
        simp only [List.mem_cons] at hvcol
        rcases hvcol with rfl | hvcol
        · simp [unionCut,hik,hjk]
        · have hvi : v.1 ≠ i := fun he => hiTail (he ▸ hvcol)
          have hvj : v.1 ≠ j := fun he => hjTail (he ▸ hvcol)
          simp [unionCut,hvi,hvj]
      have hcalc : crossing (unionCut i j) (orientedAnchor i σ)
          (orientedTail i (j :: k :: tail) σ) (orientedAnchor i σ) = 2 := by
        unfold orientedAnchor orientedTail
        rw [orientedVertices_cons,orientedVertices_cons]
        apply crossing_true_false
          (p := [(i,!(σ i)),(j,σ j),(j,!(σ j))])
          (q := (k,!(σ k)) :: orientedVertices tail σ)
        · simp [unionCut]
        · simp [unionCut]
        · exact hout (k,σ k) (by simp)
        · intro v hv
          simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
          rcases hv with rfl | rfl | rfl <;> simp [unionCut]
        · intro v hv
          apply hout v
          exact List.mem_cons_of_mem (k,σ k) hv
      have hvrot := isCyclicRotation_orientedVertices hrot σ
      have heq := crossing_of_rotation (s := unionCut i j) hvrot
      exact heq.trans hcalc

/-- A level-one signed witness attains the bound and has the same tight cycle cuts. -/
theorem signed_one_tight_attainment
    (hcard : 3 ≤ Fintype.card I)
    (c : I × Bool → I × Bool → ℝ) (hc : ∀ u v, c u v = c v u)
    (r j : I) (tail : List I)
    (hcycle : PairMarginals.IsSeparatedCycle r (j :: tail)) :
    ∃ m : Finset ((I × Bool) × (I × Bool)) → ℝ,
      Signed 1 m ∧
      objective c (fun u v => m {(u,v)}) = dpMinCost c r (j :: tail) ∧
      (∀ i, cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2) ∧
      ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
        cutWeight (fun u v => m {(u,v)})
          (CombGap.column i ∪ CombGap.column k) = 2 := by
  obtain ⟨σ,hvalue⟩ := exists_orient_eq_dpMinCost c r (j :: tail)
    hcycle.columnOrder.2.1
  have htour := isTour_oriented r (j :: tail) σ hcycle.columnOrder
  have hvertices : 3 ≤ Fintype.card (I × Bool) := by
    simp only [Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨x,h01,hsigned,hcut,hobjective⟩ :=
    TourMoments.exists_signed_tour_point hvertices htour
  have hsingle (u v : I × Bool) : TourMoments.moment x {(u,v)} = x u v := by
    simpa using TourMoments.moment_insert_one h01
      (∅ : Finset ((I × Bool) × (I × Bool))) u v
  have hproj : (fun u v => TourMoments.moment x {(u,v)}) = x := by
    funext u v
    exact hsingle u v
  refine ⟨TourMoments.moment x,hsigned 1,?_,?_,?_⟩
  · rw [hproj,hobjective c hc]
    exact hvalue
  · intro i
    rw [hproj,hcut]
    have heq : (fun v : I × Bool => decide (v ∈ CombGap.column i)) = pairCut i := by
      funext v
      simp [pairCut,CombGap.column]
    rw [heq,oriented_column_crossing hcycle.columnOrder hcard σ i]
    norm_num
  · intro i k hik
    rw [hproj,hcut]
    have heq : (fun v : I × Bool =>
        decide (v ∈ CombGap.column i ∪ CombGap.column k)) = unionCut i k := by
      funext v
      simp [unionCut,CombGap.column]
    rw [heq,oriented_adjacent_crossing hcycle hcard hik σ]
    norm_num

/-- Level one gives the exact fixed-cycle dynamic-program value. -/
theorem signed_one_cycle_exact
    (hcard : 3 ≤ Fintype.card I)
    (c : I × Bool → I × Bool → ℝ) (hc : ∀ u v, c u v = c v u)
    (r j : I) (tail : List I)
    (hcycle : PairMarginals.IsSeparatedCycle r (j :: tail)) :
    (∀ m : Finset ((I × Bool) × (I × Bool)) → ℝ, Signed 1 m →
      (∀ i, cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2) →
      (∀ i k, (i,k) ∈ arcs r (j :: tail) r →
        cutWeight (fun u v => m {(u,v)})
          (CombGap.column i ∪ CombGap.column k) = 2) →
      dpMinCost c r (j :: tail) ≤ objective c (fun u v => m {(u,v)})) ∧
    ∃ m : Finset ((I × Bool) × (I × Bool)) → ℝ,
      Signed 1 m ∧
      objective c (fun u v => m {(u,v)}) = dpMinCost c r (j :: tail) ∧
      (∀ i, cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2) ∧
      ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
        cutWeight (fun u v => m {(u,v)})
          (CombGap.column i ∪ CombGap.column k) = 2 := by
  constructor
  · intro m hm hcolumn hpair
    exact PairLifting.signed_one_cycle_bound hm hcard c hc r j tail hcycle hcolumn hpair
  · exact signed_one_tight_attainment hcard c hc r j tail hcycle

#print axioms oriented_column_crossing
#print axioms oriented_adjacent_crossing
#print axioms signed_one_tight_attainment
#print axioms signed_one_cycle_exact

end
end PairTight
