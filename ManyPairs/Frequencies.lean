import ManyPairs.Split

/-!
# Simultaneous frequencies for marked pairs

Split each marked pair before the common parity selection.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

private def physicalCount (g : E → V × V) (v : J → V) (M : J → Finset E)
    (f : V ⊕ J → Bool) : ℕ :=
  ∑ e, jump (f (manySplit g v M (.inl e)).1) (f (manySplit g v M (.inl e)).2)

private def connectorCount (v : J → V) (f : V ⊕ J → Bool) : ℕ :=
  ∑ j, jump (f (.inl (v j))) (f (.inr j))

omit [Fintype V] [Fintype E] [DecidableEq J] in
private theorem split_change (v : J → V) (M : J → Finset E)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (f : V ⊕ J → Bool) (e : E) (u : V) :
    jump (f (manySplitVertex v M e u)) (f (.inl u)) =
      ∑ j, if v j = u ∧ e ∈ M j then jump (f (.inr j)) (f (.inl (v j))) else 0 := by
  unfold manySplitVertex
  split
  · next h =>
    have hk := (mem_filter.mp h.choose_spec).2
    rw [sum_eq_single h.choose]
    · simp [hk]
    · intro j _ hj
      have hn : ¬(v j = u ∧ e ∈ M j) := by
        intro hmem
        exact hj (marksAt_unique v M hd (i := h.choose) (j := j) (e := e) (u := u)
          h.choose_spec (mem_filter.mpr ⟨mem_univ _, hmem⟩)).symm
      simp [hn]
    · simp
  · next h =>
    have hz : jump (f (.inl u)) (f (.inl u)) = 0 := by simp [jump]
    rw [hz]
    symm
    apply sum_eq_zero
    intro j _
    have hn : ¬(v j = u ∧ e ∈ M j) := by
      intro hmem
      exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
    simp [hn]

omit [Fintype V] [Fintype J] [DecidableEq J] in
private theorem marked_incidence (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E) (hm : ∀ j, M j ⊆ star g (v j))
    (c : J → ℕ) (j : J) :
    (∑ e, ((if v j = (g e).1 ∧ e ∈ M j then c j else 0) +
      (if v j = (g e).2 ∧ e ∈ M j then c j else 0))) = (M j).card * c j := by
  calc
    _ = ∑ e, if e ∈ M j then c j else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ M j
      · have hs := (hm j) he
        rw [CycleMidpoint.star_iff hl] at hs
        rcases hs with hs | hs
        · have hn : v j ≠ (g e).2 := fun h => hl e (hs.trans h)
          simp [he, hs, hn]
        · have hn : v j ≠ (g e).1 := fun h => hl e (h.symm.trans hs.symm)
          simp [he, hs, hn]
      · simp [he]
    _ = _ := by simp [← sum_filter]

omit [Fintype V] [DecidableEq J] in
private theorem change_tally (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (f : V ⊕ J → Bool) :
    (∑ e, (jump (f (manySplitVertex v M e (g e).1)) (f (.inl (g e).1)) +
      jump (f (manySplitVertex v M e (g e).2)) (f (.inl (g e).2)))) =
      2 * connectorCount v f := by
  simp_rw [split_change v M hd]
  rw [sum_add_distrib, sum_comm, sum_comm (f := fun e j =>
    if v j = (g e).2 ∧ e ∈ M j then jump (f (.inr j)) (f (.inl (v j))) else 0),
    ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [sum_congr rfl fun j _ => marked_incidence hl v M (fun j => (hm j).1)
    (fun j => jump (f (.inr j)) (f (.inl (v j)))) j]
  simp_rw [(hm _).2]
  have hjump : ∀ a b : Bool, jump a b = jump b a := by decide
  rw [← mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  exact hjump _ _

omit [Fintype V] [DecidableEq J] in
private theorem split_boundary (g : E → V × V) (v : J → V) (M : J → Finset E)
    (f : V ⊕ J → Bool) :
    boundary (manySplit g v M) f = physicalCount g v M f + connectorCount v f := by
  rw [boundary, Fintype.sum_sum_type]
  rfl

omit [Fintype V] [DecidableEq J] in
private theorem physical_compare (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (f : V ⊕ J → Bool) :
    physicalCount g v M f ≤ boundary g (fun u => f (.inl u)) + 2 * connectorCount v f ∧
      boundary g (fun u => f (.inl u)) ≤ physicalCount g v M f + 2 * connectorCount v f := by
  have hp : ∀ a b c d : Bool, jump a b ≤ jump c d + jump a c + jump b d := by decide
  have h₁ := sum_le_sum (s := (univ : Finset E)) fun e _ =>
    hp (f (manySplitVertex v M e (g e).1)) (f (manySplitVertex v M e (g e).2))
      (f (.inl (g e).1)) (f (.inl (g e).2))
  have h₂ := sum_le_sum (s := (univ : Finset E)) fun e _ =>
    hp (f (.inl (g e).1)) (f (.inl (g e).2))
      (f (manySplitVertex v M e (g e).1)) (f (manySplitVertex v M e (g e).2))
  have ht := change_tally hl v M hm hd f
  rw [sum_add_distrib] at ht
  rw [sum_add_distrib, sum_add_distrib] at h₁ h₂
  have h₁' : physicalCount g v M f ≤ boundary g (fun u => f (.inl u)) +
      (∑ e, jump (f (manySplitVertex v M e (g e).1)) (f (.inl (g e).1))) +
      ∑ e, jump (f (manySplitVertex v M e (g e).2)) (f (.inl (g e).2)) := by
    simpa only [physicalCount, boundary, manySplit] using h₁
  have hjump : ∀ a b : Bool, jump a b = jump b a := by decide
  have ht₂ :
      (∑ e, jump (f (.inl (g e).1)) (f (manySplitVertex v M e (g e).1))) +
        ∑ e, jump (f (.inl (g e).2)) (f (manySplitVertex v M e (g e).2)) =
        2 * connectorCount v f := by
    calc
      _ = (∑ e, jump (f (manySplitVertex v M e (g e).1)) (f (.inl (g e).1))) +
          ∑ e, jump (f (manySplitVertex v M e (g e).2)) (f (.inl (g e).2)) := by
        apply congrArg₂ (· + ·)
        · apply sum_congr rfl
          intro e _
          exact hjump _ _
        · apply sum_congr rfl
          intro e _
          exact hjump _ _
      _ = _ := ht
  have h₂' : boundary g (fun u => f (.inl u)) ≤ physicalCount g v M f +
      (∑ e, jump (f (.inl (g e).1)) (f (manySplitVertex v M e (g e).1))) +
      ∑ e, jump (f (.inl (g e).2)) (f (manySplitVertex v M e (g e).2)) := by
    simpa only [physicalCount, boundary, manySplit] using h₂
  omega

omit [Fintype V] in
private theorem physical_two_of_one_connector (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (f : V ⊕ J → Bool) (hbase : ∀ x y, f (.inl x) = f (.inl y))
    (hone : connectorCount v f = 1) : 2 ≤ physicalCount g v M f := by
  change (∑ k, jump (f (.inl (v k))) (f (.inr k))) = 1 at hone
  have hpos : 0 < ∑ j, jump (f (.inl (v j))) (f (.inr j)) := by
    omega
  obtain ⟨j, _, hjnz⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hjone : jump (f (.inl (v j))) (f (.inr j)) = 1 := by
    cases h₁ : f (.inl (v j)) <;> cases h₂ : f (.inr j) <;> simp_all [jump]
  have hjcross : f (.inl (v j)) ≠ f (.inr j) := by
    intro heq
    simp [jump, heq] at hjone
  have hrest : ∑ k ∈ univ.erase j, jump (f (.inl (v k))) (f (.inr k)) = 0 := by
    rw [← sum_erase_add _ _ (mem_univ j), hjone] at hone
    omega
  have other (e : E) (u : V) (hu : u ≠ v j) :
      f (manySplitVertex v M e u) = f (.inl (v j)) := by
    cases hs : manySplitVertex v M e u with
    | inl w =>
        have hw : w = u := by
          have hcollapse := manyCollapse_splitVertex v M e u
          simpa [hs, manyCollapse] using hcollapse
        rw [hw]
        exact hbase _ _
    | inr k =>
        have hk := (manySplitVertex_eq_inr_iff v M hd e u k).mp hs
        have hkj : k ≠ j := by
          intro heq
          subst k
          exact hu hk.1.symm
        have hkzero : jump (f (.inl (v k))) (f (.inr k)) = 0 := by
          apply Nat.eq_zero_of_le_zero
          exact (single_le_sum (fun _ _ => Nat.zero_le _)
            (mem_erase.mpr ⟨hkj, mem_univ k⟩)).trans_eq hrest
        have hkeq : f (.inr k) = f (.inl (v k)) := by
          by_cases heq : f (.inl (v k)) = f (.inr k)
          · exact heq.symm
          · have hone' : jump (f (.inl (v k))) (f (.inr k)) = 1 := by simp [jump, heq]
            omega
        rw [hkeq, hk.1]
        exact hbase _ _
  have hedge (e : E) (he : e ∈ M j) :
      jump (f (manySplit g v M (.inl e)).1) (f (manySplit g v M (.inl e)).2) = 1 := by
    have hs := (hm j).1 he
    rw [CycleMidpoint.star_iff hl] at hs
    rcases hs with hs | hs
    · have hn : (g e).2 ≠ v j := fun h => hl e (hs.trans h.symm)
      have hmark : manySplitVertex v M e (g e).1 = .inr j :=
        (manySplitVertex_eq_inr_iff v M hd e _ j).mpr ⟨hs.symm, he⟩
      rw [manySplit, hmark, other e _ hn]
      simp [jump, Ne.symm hjcross]
    · have hn : (g e).1 ≠ v j := fun h => hl e (h.trans hs.symm)
      have hmark : manySplitVertex v M e (g e).2 = .inr j :=
        (manySplitVertex_eq_inr_iff v M hd e _ j).mpr ⟨hs.symm, he⟩
      rw [manySplit, hmark, other e _ hn]
      simp [jump, hjcross]
  have hsum : (∑ e ∈ M j,
      jump (f (manySplit g v M (.inl e)).1) (f (manySplit g v M (.inl e)).2)) = 2 := by
    rw [sum_congr rfl fun e he => hedge e he, sum_const, nsmul_eq_mul, mul_one, (hm j).2]
    norm_num
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ (M j))
    (fun e _ _ => Nat.zero_le
      (jump (f (manySplit g v M (.inl e)).1) (f (manySplit g v M (.inl e)).2)))
  change 2 ≤ physicalCount g v M f
  rw [← hsum]
  exact hle

omit [Fintype V] in
private theorem one_connector_edge (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (b : E → ℕ) (htwo : ∀ f, boundary g f = 2 → ∀ e, f (g e).1 ≠ f (g e).2 → b e = 2)
    (havoid : ∀ (j : J) (f : V → Bool),
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ M j)
    (hthree : ∀ (j : J) (f : V → Bool) (e : E), e ∉ M j →
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e (M j) → b e = 2)
    (f : V ⊕ J → Bool) (h1 : connectorCount v f = 1)
    (hp : physicalCount g v M f ≤ 1) :
    physicalCount g v M f = 1 ∧
    ∀ e, f (manySplit g v M (.inl e)).1 ≠ f (manySplit g v M (.inl e)).2 → b e = 2 := by
  let a : V → Bool := fun u => f (.inl u)
  have hn : PathSubtour.Nonconstant a := by
    by_contra hf
    have hconstant : ∀ u w, a u = a w := fun u w => by
      by_contra hw
      exact hf ⟨u,w,hw⟩
    have := physical_two_of_one_connector hl v M hm hd f hconstant h1
    omega
  have h2 := hc a hn
  let U := univ.filter fun j => f (.inl (v j)) ≠ f (.inr j)
  let P := univ.filter fun e : E =>
    f (manySplit g v M (.inl e)).1 ≠ f (manySplit g v M (.inl e)).2
  have hu : U.card = 1 := by simpa only [U,card_filter,ne_eq,ite_not,connectorCount,jump] using h1
  obtain ⟨j,hj⟩ := card_eq_one.mp hu
  have hsame (t : E) (hnm : t ∉ M j) (u : V) :
      f (manySplitVertex v M t u) = a u := by
    cases h : manySplitVertex v M t u with
    | inl w =>
      have he := manyCollapse_splitVertex v M t u
      have hw : w = u := by simpa [h,manyCollapse] using he
      rw [hw]
    | inr k =>
      have hk := (manySplitVertex_eq_inr_iff v M hd t u k).mp h
      have he : f (.inl (v k)) = f (.inr k) := by
        apply Classical.byContradiction
        intro hne
        have hkj : k ∈ U := mem_filter.mpr ⟨mem_univ _,hne⟩
        rw [hj,mem_singleton] at hkj
        exact hnm (hkj ▸ hk.2)
      rw [← he,hk.1]
  let C := univ.filter fun t => a (g t).1 ≠ a (g t).2
  have ho : C.card = boundary g a := by simp only [C,boundary,card_filter,jump,ne_eq,ite_not]
  have hout (t : E) (htc : t ∈ C) (htm : t ∉ M j) : t ∈ P := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [manySplit,hsame t htm,hsame t htm]
    exact (mem_filter.mp htc).2
  have hdiff : ¬ C ⊆ M j := fun h => havoid j a
    (eq_of_subset_of_card_le h (by rw [(hm j).2,ho]; exact h2))
  obtain ⟨t,htc,htm⟩ := not_subset.mp hdiff
  have hpc : P.card ≤ 1 := by
    simpa only [P,card_filter,ne_eq,ite_not,physicalCount,jump] using hp
  have hp1 := card_pos.mpr (show P.Nonempty from ⟨_,hout t htc htm⟩)
  have heq : P.card = 1 := by omega
  refine ⟨by simpa only [P,card_filter,ne_eq,ite_not,physicalCount,jump] using heq,?_⟩
  intro e he
  have hep : e ∈ P := mem_filter.mpr ⟨mem_univ _,he⟩
  have het : e = t := card_le_one.mp hpc e hep t (hout t htc htm)
  have hsub : C ⊆ insert e (M j) := by
    intro d hd'
    by_cases he' : d ∈ M j
    · exact mem_insert_of_mem he'
    exact mem_insert.mpr (Or.inl (card_le_one.mp hpc d (hout d hd' he') e hep))
  by_cases h₂ : boundary g a = 2
  · exact htwo a h₂ e ((mem_filter.mp (het.symm ▸ htc : e ∈ C)).2)
  have hem : e ∉ M j := het.symm ▸ htm
  exact hthree j a e hem (eq_of_subset_of_card_le hsub
    (by rw [card_insert_of_not_mem hem,(hm j).2,ho]; omega))

omit [Fintype V] in
private theorem small_split_cut (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (b : E → ℕ) (htwo : ∀ f, boundary g f = 2 → ∀ e, f (g e).1 ≠ f (g e).2 → b e = 2)
    (havoid : ∀ (j : J) (f : V → Bool),
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ M j)
    (hthree : ∀ (j : J) (f : V → Bool) (e : E), e ∉ M j →
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e (M j) → b e = 2)
    (f : V ⊕ J → Bool) (hs : boundary (manySplit g v M) f ≤ 2) :
    Even (boundary (manySplit g v M) f) ∧
    ∀ e, f (manySplit g v M (.inl e)).1 ≠ f (manySplit g v M (.inl e)).2 → b e = 2 := by
  have hsplit := split_boundary g v M f
  have hcmp := physical_compare hl v M hm hd f
  by_cases hone : connectorCount v f = 1
  · obtain ⟨he,hb⟩ := one_connector_edge hl hc v M hm hd b htwo havoid hthree f hone (by omega)
    exact ⟨by rw [hsplit,he,hone]; decide,hb⟩
  by_cases hz : connectorCount v f = 0
  · let a (u : V) := f (.inl u)
    have hd' : boundary (manySplit g v M) f = boundary g a := by
      unfold a
      omega
    rw [hd'] at hs ⊢
    by_cases hn : PathSubtour.Nonconstant a
    · have hi : boundary g a = 2 := le_antisymm hs (hc a hn)
      refine ⟨by rw [hi]; decide,fun e he => htwo a hi e ?_⟩
      have hf (u : V) : f (manySplitVertex v M e u) = a u := by
        unfold manySplitVertex a
        split
        · next h =>
          let j := h.choose
          have hw : v j = u := (mem_filter.mp h.choose_spec).2.1
          have ht := single_le_sum (f := fun i => jump (f (.inl (v i))) (f (.inr i)))
            (fun _ _ => Nat.zero_le _) (mem_univ j)
          change jump (f (.inl (v j))) (f (.inr j)) ≤ connectorCount v f at ht
          rw [hz,hw,jump] at ht
          change f (.inr j) = f (.inl u)
          exact Eq.symm (Classical.byContradiction fun he => by rw [if_neg he] at ht; omega)
        rfl
      rw [manySplit,hf,hf] at he
      exact he
    have hzero : boundary g a = 0 := sum_eq_zero fun e _ =>
      if_pos (show a (g e).1 = a (g e).2 from Classical.byContradiction fun he => hn ⟨_,_,he⟩)
    refine ⟨by rw [hzero]; decide,fun e he => ?_⟩
    have ht := single_le_sum
      (f := fun i : E => jump (f (manySplit g v M (.inl i)).1) (f (manySplit g v M (.inl i)).2))
      (fun _ _ => Nat.zero_le _) (mem_univ e)
    change jump _ _ ≤ physicalCount g v M f at ht
    rw [jump,if_neg he] at ht
    omega
  have hzero : physicalCount g v M f = 0 := by omega
  constructor
  · have h : boundary (manySplit g v M) f = 0 ∨ boundary (manySplit g v M) f = 2 := by omega
    rcases h with h|h <;> rw [h] <;> decide
  · intro e he
    have hle := single_le_sum
      (f := fun i : E => jump (f (manySplit g v M (.inl i)).1) (f (manySplit g v M (.inl i)).2))
      (fun _ _ => Nat.zero_le _) (mem_univ e)
    change jump _ _ ≤ physicalCount g v M f at hle
    rw [hzero, jump,if_neg he] at hle
    omega

/-- Protect the two edges of each two-edge cut. No such cut can be a marked pair.
On a three-edge cut that contains a marked pair, protect its third edge. -/
theorem many_pairs_small (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (b : E → ℕ) (hb : ∀ e, b e = 1 ∨ b e = 2)
    (htwo : ∀ f, boundary g f = 2 → ∀ e, f (g e).1 ≠ f (g e).2 → b e = 2)
    (havoid : ∀ (j : J) (f : V → Bool),
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) ≠ M j)
    (hthree : ∀ (j : J) (f : V → Bool) (e : E), e ∉ M j →
      (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e (M j) → b e = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * b e) ∧
      ∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * 2 := by
  let H := manySplit g v M
  let B : E ⊕ J → ℕ := Sum.elim b fun _ => 2
  have hloop : ∀ e, (H e).1 ≠ (H e).2 := manySplit_loopless hl v M
  have hB : ∀ e, B e = 1 ∨ B e = 2 := by
    rintro (e | j)
    · exact hb e
    · exact Or.inr rfl
  have hne (f : V ⊕ J → Bool) : boundary H f ≠ 1 := by
    intro he
    have hp := (small_split_cut hl hc v M hm hd b htwo havoid hthree f (he.le.trans (by decide))).1
    change Even (boundary H f) at hp
    rw [he] at hp
    contradiction
  have hsmall (f : V ⊕ J → Bool) (hs : boundary H f ≤ 2) :
      (∑ e ∈ univ.filter (fun e => B e = 2),
        ((f (H e).1).toNat + (f (H e).2).toNat : ZMod 2)) = 0 := by
    obtain ⟨heven,hh⟩ := small_split_cut hl hc v M hm hd b htwo havoid hthree f hs
    change Even (boundary H f) at heven
    have hall := boundary_cast_two (g := H) univ f
    rw [show boundary (fun e : ↥(univ : Finset (E ⊕ J)) => H e.val) f = boundary H f from
      sum_coe_sort _ (fun e => jump (f (H e).1) (f (H e).2)),
      ZMod.eq_zero_iff_even.mpr heven] at hall
    refine (sum_subset (filter_subset _ _) ?_).trans hall.symm
    rintro (e | j) he hnot
    · have heq : f (H (.inl e)).1 = f (H (.inl e)).2 := by
        by_contra hne'
        exact hnot (mem_filter.mpr ⟨he,hh e hne'⟩)
      rw [heq, show ∀ x : ZMod 2, x + x = 0 by decide]
    · exact (hnot (mem_filter.mpr ⟨he, rfl⟩)).elim
  obtain ⟨q, hq, D, hD, hfreq⟩ := parity_counts_small hloop ∅ (by simp) B hB hne hsmall
  let X i := univ.filter fun e => Sum.inl e ∈ D i
  refine ⟨q, hq, X, fun i => manySplit_project_edges (D i) v M (hD i), ?_, ?_⟩
  · intro e
    simpa only [X, mem_filter, mem_univ, true_and, Sum.elim_inl] using hfreq (.inl e)
  · intro j
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hfreq (.inr j))
    exact if_congr (manySplit_project_pair (D i) hl v M (fun j => (hm j).1) hd (hD i) j).symm
      rfl rfl

#print axioms many_pairs_small

/-- Prescribe all edge loads and all marked-pair separation loads. -/
theorem many_pairs (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (b : E → ℕ) (hb : ∀ e, b e = 1 ∨ b e = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * b e) ∧
      ∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * 2 := by
  apply many_pairs_small hl (fun f h => le_trans (by decide) (hc f h)) v M hm hd b hb
  · intro f hf e he
    have := hc f ⟨_,_,he⟩
    omega
  · intro j f hf
    have ht : boundary g f = 2 := by
      have hu := (hm j).2
      rw [← hf,card_filter] at hu
      simpa only [boundary,jump,ne_eq,ite_not] using hu
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (M j).card by rw [(hm j).2]; decide)
    rw [← hf] at he
    have := hc f ⟨_,_,(mem_filter.mp he).2⟩
    omega
  intro j f e he hf
  have h3 : boundary g f = 3 := by
    have heq : boundary g f = (univ.filter fun a => f (g a).1 ≠ f (g a).2).card := by
      simp only [boundary,card_filter,ne_eq,jump,ite_not]
    rw [heq,hf,card_insert_of_not_mem he,(hm j).2]
  have hn : PathSubtour.Nonconstant f := by
    have hec : e ∈ univ.filter fun a => f (g a).1 ≠ f (g a).2 := hf.symm ▸ mem_insert_self _ _
    exact ⟨_,_,(mem_filter.mp hec).2⟩
  have := hc f hn
  omega

#print axioms many_pairs

omit [Fintype J] [DecidableEq J] in
/-- On a three-edge cut, the frequency of the third edge equals the
separation frequency of the other two. -/
theorem third_frequency (M : Finset E) (f : V → Bool) (e : E)
    (he : e ∉ M) (hC : (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e M)
    {q : ℕ} (X : Fin (3*q) → Finset E) (hx : ∀ i, EvenState g (X i)) :
    (∑ i, if e ∈ X i then 1 else 0) =
      ∑ i, if Odd (X i ∩ M).card then 1 else 0 := by
  have hf : border g (univ.filter fun u => f u = true) = insert e M := by
    rw [← hC]
    ext t
    cases h₁ : f (g t).1 <;> cases h₂ : f (g t).2 <;> simp [border,h₁,h₂]
  apply sum_congr rfl
  intro i _
  have h := even_inter_border (hx i) (univ.filter fun u => f u = true)
  rw [hf] at h
  by_cases hi : e ∈ X i
  · have hs : X i ∩ insert e M = insert e (X i ∩ M) := by
      ext a
      by_cases ha : a = e <;> simp [ha,hi]
    rw [hs,card_insert_of_not_mem (by simp [he]),Nat.even_add_one] at h
    rw [if_pos hi,if_pos (Nat.not_even_iff_odd.mp h)]
  · have hs : X i ∩ insert e M = X i ∩ M := by
      ext a
      by_cases ha : a = e <;> simp [ha,hi]
    rw [hs] at h
    rw [if_neg hi,if_neg (Nat.not_odd_iff_even.mpr h)]

#print axioms third_frequency

end
end RailBridge.Paired
