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
private theorem small_split_cut (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (f : V ⊕ J → Bool) (hs : boundary (manySplit g v M) f ≤ 2) :
    physicalCount g v M f = 0 ∧
      (connectorCount v f = 0 ∨ connectorCount v f = 2) := by
  have hsplit := split_boundary g v M f
  have hcmp := physical_compare hl v M hm hd f
  have hc_le : connectorCount v f ≤ boundary (manySplit g v M) f := by omega
  have base_zero (hle : boundary g (fun u => f (.inl u)) ≤ 3) :
      boundary g (fun u => f (.inl u)) = 0 := by
    by_cases hn : PathSubtour.Nonconstant (fun u => f (.inl u))
    · have hfour := hc (fun u => f (.inl u)) hn
      omega
    · have hz : ∀ x y, f (.inl x) = f (.inl y) := by
        intro x y
        by_contra hxy
        exact hn ⟨x, y, hxy⟩
      rw [boundary]
      apply sum_eq_zero
      intro e _
      rw [jump, if_pos (hz _ _)]
  by_cases hzero : connectorCount v f = 0
  · have hb : boundary g (fun u => f (.inl u)) = 0 := base_zero (by omega)
    have hp : physicalCount g v M f = 0 := by omega
    exact ⟨hp, Or.inl hzero⟩
  have hone : connectorCount v f ≠ 1 := by
    intro heq
    have hb : boundary g (fun u => f (.inl u)) = 0 := base_zero (by omega)
    have hconst : ∀ x y, f (.inl x) = f (.inl y) := by
      by_contra hn
      push_neg at hn
      obtain ⟨x, y, hxy⟩ := hn
      have hnon : PathSubtour.Nonconstant (fun u => f (.inl u)) := ⟨x, y, hxy⟩
      have := hc _ hnon
      omega
    have := physical_two_of_one_connector hl v M hm hd f hconst heq
    omega
  have htwo : connectorCount v f = 2 := by omega
  have hp : physicalCount g v M f = 0 := by omega
  exact ⟨hp, Or.inr htwo⟩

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
  let H := manySplit g v M
  let B : E ⊕ J → ℕ := Sum.elim b fun _ => 2
  have hloop : ∀ e, (H e).1 ≠ (H e).2 := manySplit_loopless hl v M
  have hB : ∀ e, B e = 1 ∨ B e = 2 := by
    rintro (e | j)
    · exact hb e
    · exact Or.inr rfl
  have hne (f : V ⊕ J → Bool) : boundary H f ≠ 1 := by
    intro he
    obtain ⟨hp, hk⟩ := small_split_cut hl hc v M hm hd f (he.le.trans (by decide))
    rw [show H = manySplit g v M by rfl, split_boundary, hp] at he
    omega
  have hsmall (f : V ⊕ J → Bool) (hs : boundary H f ≤ 2) :
      (∑ e ∈ univ.filter (fun e => B e = 2),
        ((f (H e).1).toNat + (f (H e).2).toNat : ZMod 2)) = 0 := by
    obtain ⟨hp, hk⟩ := small_split_cut hl hc v M hm hd f hs
    have heven : Even (boundary H f) := by
      rw [show H = manySplit g v M by rfl, split_boundary, hp]
      rcases hk with hk | hk <;> rw [hk] <;> decide
    have hall := boundary_cast_two (g := H) univ f
    rw [show boundary (fun e : ↥(univ : Finset (E ⊕ J)) => H e.val) f = boundary H f from
      sum_coe_sort _ (fun e => jump (f (H e).1) (f (H e).2)),
      ZMod.eq_zero_iff_even.mpr heven] at hall
    refine (sum_subset (filter_subset _ _) ?_).trans hall.symm
    rintro (e | j) he hnot
    · have heq : f (H (.inl e)).1 = f (H (.inl e)).2 := by
        have hle := single_le_sum
          (f := fun i => jump (f (H (.inl i)).1) (f (H (.inl i)).2))
          (fun _ _ => Nat.zero_le _) (mem_univ e)
        change jump (f (H (.inl e)).1) (f (H (.inl e)).2) ≤ physicalCount g v M f at hle
        rw [hp] at hle
        simpa [jump] using Nat.eq_zero_of_le_zero hle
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

#print axioms many_pairs

end
end RailBridge.Paired
