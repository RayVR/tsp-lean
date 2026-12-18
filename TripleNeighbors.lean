import TriangleMeasure

/-!
# Neighbor obstruction for triple weights

A small separator limits the number of vertices with small external neighborhoods.
-/

namespace FractionalCuts.TripleWeights

open Finset HalfCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

private def vertexCount (a i j l : V) : ℝ :=
  (if i = a then 1 else 0) + (if j = a then 1 else 0) +
    (if l = a then 1 else 0)

private def avoids (B : Finset V) (a i j l : V) : ℝ :=
  if HalfCuts.hits B i j l = 0 then vertexCount a i j l else 0

private def meets (B : Finset V) (a i j l : V) : ℝ :=
  if 0 < HalfCuts.hits B i j l then vertexCount a i j l else 0

omit [DecidableEq V] in
private theorem positive_distinct (hu : TripleWeights U) {i j l : V}
    (hU : 0 < U i j l) : i ≠ j ∧ i ≠ l ∧ j ≠ l := by
  constructor
  · intro h
    subst j
    rw [hu.arms i i l, hu.centers i l i, hu.diag] at hU
    exact lt_irrefl 0 hU
  constructor
  · intro h
    subst l
    rw [hu.centers i j i, hu.diag] at hU
    exact lt_irrefl 0 hU
  · intro h
    subst l
    rw [hu.diag] at hU
    exact lt_irrefl 0 hU

omit [DecidableEq V] in
private theorem entry_le_used (hu : TripleWeights U) (i j l a b : V)
    (ha : a = i ∨ a = j ∨ a = l) (hb : b = i ∨ b = j ∨ b = l)
    (hab : a ≠ b) : U i j l ≤ used U a b := by
  have hij : U i j l ≤ used U i j := by
    unfold used
    exact single_le_sum (fun z _ => hu.nonneg i j z) (mem_univ l)
  have hil : U i j l ≤ used U i l := by
    rw [hu.arms i j l]
    unfold used
    exact single_le_sum (fun z _ => hu.nonneg i l z) (mem_univ j)
  have hjl : U i j l ≤ used U j l := by
    rw [hu.centers i j l, hu.arms j i l]
    unfold used
    exact single_le_sum (fun z _ => hu.nonneg j l z) (mem_univ i)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals try { exact (hab rfl).elim }
  · exact hij
  · exact hil
  · simpa only [hu.symmetric] using hij
  · exact hjl
  · simpa only [hu.symmetric] using hil
  · simpa only [hu.symmetric] using hjl

omit [DecidableEq V] in
private theorem weigh_le_of_positive (hu : TripleWeights U)
    {f g : V → V → V → ℝ}
    (h : ∀ i j l, 0 < U i j l → f i j l ≤ g i j l) :
    weigh U f ≤ weigh U g := by
  change payment U f / 2 ≤ payment U g / 2
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  unfold payment
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  by_cases h0 : U i j l = 0
  · simp [h0]
  have hp : 0 < U i j l := lt_of_le_of_ne (hu.nonneg i j l) (fun hz => h0 hz.symm)
  exact mul_le_mul_of_nonneg_right (h i j l hp)
    (hu.nonneg i j l)

omit [Fintype V] in
private theorem vertexCount_eq_hits (a i j l : V) :
    vertexCount a i j l = (HalfCuts.hits {a} i j l : ℝ) := by
  simp [vertexCount, HalfCuts.hits, eq_comm]

private theorem weigh_vertexCount (hu : TripleWeights U) (a : V) :
    weigh U (vertexCount a) = 3 := by
  rw [show vertexCount a = fun i j l => (HalfCuts.hits {a} i j l : ℝ) by
    funext i j l
    exact vertexCount_eq_hits a i j l]
  simpa using weigh_hits hu ({a} : Finset V)

omit [Fintype V] in
private theorem avoids_add_meets (B : Finset V) (a i j l : V) :
    avoids B a i j l + meets B a i j l = vertexCount a i j l := by
  by_cases h : HalfCuts.hits B i j l = 0
  · simp [avoids, meets, h]
  · have hp : 0 < HalfCuts.hits B i j l := Nat.pos_of_ne_zero h
    simp [avoids, meets, h, hp]

omit [Fintype V] in
private theorem sum_vertexCount (A : Finset V) (i j l : V) :
    ∑ a ∈ A, vertexCount a i j l = (HalfCuts.hits A i j l : ℝ) := by
  simp [vertexCount, HalfCuts.hits, sum_add_distrib]

private theorem independent_hits_le_one (hu : TripleWeights U)
    {A : Finset V} (hA : ∀ a ∈ A, ∀ b ∈ A, used U a b = 0)
    {i j l : V} (hU : 0 < U i j l) : HalfCuts.hits A i j l ≤ 1 := by
  obtain ⟨hij, hil, hjl⟩ := positive_distinct hu hU
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hl : l ∈ A
  · exfalso
    have hp := lt_of_lt_of_le hU
      (entry_le_used hu i j l i j (Or.inl rfl) (Or.inr (Or.inl rfl)) hij)
    rw [hA i hi j hj] at hp
    exact (lt_irrefl 0 hp).elim
  · exfalso
    have hp := lt_of_lt_of_le hU
      (entry_le_used hu i j l i j (Or.inl rfl) (Or.inr (Or.inl rfl)) hij)
    rw [hA i hi j hj] at hp
    exact (lt_irrefl 0 hp).elim
  · exfalso
    have hp := lt_of_lt_of_le hU
      (entry_le_used hu i j l i l (Or.inl rfl) (Or.inr (Or.inr rfl)) hil)
    rw [hA i hi l hl] at hp
    exact (lt_irrefl 0 hp).elim
  · simp [HalfCuts.hits, hi, hj, hl]
  · exfalso
    have hp := lt_of_lt_of_le hU
      (entry_le_used hu i j l j l (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr rfl)) hjl)
    rw [hA j hj l hl] at hp
    exact (lt_irrefl 0 hp).elim
  · simp [HalfCuts.hits, hi, hj, hl]
  · simp [HalfCuts.hits, hi, hj, hl]
  · simp [HalfCuts.hits, hi, hj, hl]

private theorem meets_sum_bound (hu : TripleWeights U)
    {A B : Finset V} (hA : ∀ a ∈ A, ∀ b ∈ A, used U a b = 0) :
    ∑ a ∈ A, weigh U (meets B a) ≤ 3 * (B.card : ℝ) := by
  rw [← weigh_hits hu B]
  rw [← map_sum]
  apply weigh_le_of_positive hu
  intro i j l hU
  simp only [Finset.sum_apply]
  by_cases hB : 0 < HalfCuts.hits B i j l
  · simp only [meets, hB, if_true]
    rw [sum_vertexCount]
    have hleft : (HalfCuts.hits A i j l : ℝ) ≤ 1 := by
      exact_mod_cast independent_hits_le_one hu hA hU
    have hright : (1 : ℝ) ≤ HalfCuts.hits B i j l := by exact_mod_cast hB
    linarith
  · have hz : HalfCuts.hits B i j l = 0 := Nat.eq_zero_of_not_pos hB
    simp [meets, hB, hz]

private theorem avoids_bound (hu : TripleWeights U) {B : Finset V} (a : V)
    (N : Finset V) (haN : a ∉ N) (hNB : Disjoint N B)
    (hproper : insert a N ≠ univ)
    (hsupport : ∀ v, v ∉ B → 0 < used U a v → v ∈ N) :
    weigh U (avoids B a) ≤ max 0 ((N.card : ℝ) - 1) := by
  let S := insert a N
  have hNB' := Finset.disjoint_left.mp hNB
  have hle : weigh U (avoids B a) ≤ weigh U (contained S) := by
    apply weigh_le_of_positive hu
    intro i j l hU
    obtain ⟨hij, hil, hjl⟩ := positive_distinct hu hU
    by_cases hB : HalfCuts.hits B i j l = 0
    · have hiB : i ∉ B := by
        intro hi
        simp [HalfCuts.hits, hi] at hB
      have hjB : j ∉ B := by
        intro hj
        simp [HalfCuts.hits, hj] at hB
      have hlB : l ∉ B := by
        intro hl
        simp [HalfCuts.hits, hl] at hB
      by_cases haeq : a = i ∨ a = j ∨ a = l
      · have memS (v : V) (hv : v = i ∨ v = j ∨ v = l) (hvB : v ∉ B) : v ∈ S := by
          by_cases hva : v = a
          · simp [S, hva]
          apply mem_insert_of_mem
          apply hsupport v hvB
          exact lt_of_lt_of_le hU (entry_le_used hu i j l a v haeq hv (Ne.symm hva))
        have hiS := memS i (Or.inl rfl) hiB
        have hjS := memS j (Or.inr (Or.inl rfl)) hjB
        have hlS := memS l (Or.inr (Or.inr rfl)) hlB
        have hvcount : vertexCount a i j l = 1 := by
          rcases haeq with rfl | rfl | rfl
          · simp [vertexCount, hij, hil, Ne.symm hij, Ne.symm hil]
          · simp [vertexCount, hij, hjl, Ne.symm hij, Ne.symm hjl]
          · simp [vertexCount, hil, hjl, Ne.symm hil, Ne.symm hjl]
        have hav : avoids B a i j l = 1 := by simp [avoids, hB, hvcount]
        have hcon : contained S i j l = 1 := by
          simp [contained, HalfCuts.hits, hiS, hjS, hlS]
        rw [hav, hcon]
      · push_neg at haeq
        have hav : avoids B a i j l = 0 := by
          simp [avoids, hB, vertexCount, haeq.1, haeq.2.1, haeq.2.2,
            Ne.symm haeq.1, Ne.symm haeq.2.1, Ne.symm haeq.2.2]
        rw [hav]
        by_cases hc : HalfCuts.hits S i j l = 3 <;>
          simp [HalfCuts.contained, hc]
    · simp only [avoids, hB, if_false]
      by_cases hc : HalfCuts.hits S i j l = 3 <;>
        simp [HalfCuts.contained, hc]
  by_cases hN : N.Nonempty
  · have hcard : S.card = N.card + 1 := by simp [S, haN]
    have hNpos : 0 < N.card := hN.card_pos
    have htwo : 2 ≤ S.card := by omega
    have he : contained S = fun i j l =>
        if i ∈ S ∧ j ∈ S ∧ l ∈ S then (1 : ℝ) else 0 := by
      funext i j l
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hl : l ∈ S <;>
        simp [contained, HalfCuts.hits, hi, hj, hl]
    have hp : payment U (contained S) = tripleMass U S := by
      rw [he]
      simp only [tripleMass, payment, ite_mul, one_mul, zero_mul, ite_and,
        sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    have hsparse := hu.sparse S htwo hproper
    have hcontained : weigh U (contained S) ≤ (N.card : ℝ) - 1 := by
      change payment U (contained S) / 2 ≤ _
      rw [hp]
      rw [hcard] at hsparse
      push_cast at hsparse
      linarith
    have hnonneg : 0 ≤ (N.card : ℝ) - 1 := by
      have hc : (1 : ℝ) ≤ N.card := by exact_mod_cast hNpos
      linarith
    rw [max_eq_right hnonneg]
    exact hle.trans hcontained
  · have hN0 : N = ∅ := not_nonempty_iff_eq_empty.mp hN
    have hzero : weigh U (contained S) = 0 := by
      apply le_antisymm
      · have hz : weigh U (contained S) ≤ weigh U (fun _ _ _ => (0 : ℝ)) := by
          apply weigh_le_distinct hu
          intro i j l hij hil hjl
          by_cases hi : i = a <;> by_cases hj : j = a <;> by_cases hl : l = a <;>
            simp [S, hN0, contained, HalfCuts.hits, hi, hj, hl] at *
        have hzero : weigh U (fun _ _ _ => (0 : ℝ)) = 0 := by
          change payment U (fun _ _ _ => (0 : ℝ)) / 2 = 0
          simp [payment]
        rw [hzero] at hz
        exact hz
      · have hz : weigh U (fun _ _ _ => (0 : ℝ)) ≤ weigh U (contained S) := by
          apply weigh_le hu
          intro i j l
          by_cases hc : HalfCuts.hits S i j l = 3 <;>
            simp [HalfCuts.contained, hc]
        have hzero : weigh U (fun _ _ _ => (0 : ℝ)) = 0 := by
          change payment U (fun _ _ _ => (0 : ℝ)) / 2 = 0
          simp [payment]
        rw [hzero] at hz
        exact hz
    simpa [hN0] using hle.trans_eq hzero

/-- Small external neighborhoods give a lower bound on the size of `B`. -/
theorem neighbor_obstruction (hu : TripleWeights U) {A B : Finset V}
    (hAB : Disjoint A B)
    (hA : ∀ a ∈ A, ∀ b ∈ A, used U a b = 0)
    (N : V → Finset V)
    (haN : ∀ a ∈ A, a ∉ N a)
    (hNB : ∀ a ∈ A, Disjoint (N a) B)
    (hproper : ∀ a ∈ A, insert a (N a) ≠ univ)
    (hsupport : ∀ a ∈ A, ∀ v, v ∉ B → 0 < used U a v → v ∈ N a) :
    ∑ a ∈ A, (max 0 (3 - max (0 : ℝ) ((N a).card - 1))) ≤ 3 * (B.card : ℝ) := by
  have hAB' := Finset.disjoint_left.mp hAB
  have ha (a : V) (ha : a ∈ A) :
      max 0 (3 - max (0 : ℝ) ((N a).card - 1)) ≤ weigh U (meets B a) := by
    refine max_le ?_ ?_
    · change 0 ≤ payment U (meets B a) / 2
      refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => ?_) (by norm_num)
      apply mul_nonneg _ (hu.nonneg i j k)
      unfold meets vertexCount
      split_ifs <;> norm_num
    have haB := hAB' ha
    have hav := avoids_bound hu a (N a) (haN a ha) (hNB a ha) (hproper a ha)
      (hsupport a ha)
    have hsplit : weigh U (avoids B a) + weigh U (meets B a) = 3 := by
      rw [← map_add, show avoids B a + meets B a = vertexCount a by
        funext i j l
        exact avoids_add_meets B a i j l, weigh_vertexCount hu a]
    linarith
  calc
    ∑ a ∈ A, (max 0 (3 - max (0 : ℝ) ((N a).card - 1))) ≤
        ∑ a ∈ A, weigh U (meets B a) := sum_le_sum ha
    _ ≤ 3 * (B.card : ℝ) := meets_sum_bound hu hA

/-- Two external neighbors for each vertex of `A` give the ratio `2 : 3`. -/
theorem neighbor_obstruction_two (hu : TripleWeights U) {A B : Finset V}
    (hAB : Disjoint A B)
    (hA : ∀ a ∈ A, ∀ b ∈ A, used U a b = 0)
    (N : V → Finset V)
    (haN : ∀ a ∈ A, a ∉ N a)
    (hNB : ∀ a ∈ A, Disjoint (N a) B)
    (hproper : ∀ a ∈ A, insert a (N a) ≠ univ)
    (hsupport : ∀ a ∈ A, ∀ v, v ∉ B → 0 < used U a v → v ∈ N a)
    (hcard : ∀ a ∈ A, (N a).card ≤ 2) :
    2 * (A.card : ℝ) ≤ 3 * (B.card : ℝ) := by
  have h := neighbor_obstruction hu hAB hA N haN hNB hproper hsupport
  have hterm (a : V) (ha : a ∈ A) :
      (2 : ℝ) ≤ max 0 (3 - max (0 : ℝ) ((N a).card - 1)) := by
    apply le_max_of_le_right
    have hc : ((N a).card : ℝ) ≤ 2 := by exact_mod_cast hcard a ha
    have hm : max (0 : ℝ) ((N a).card - 1) ≤ 1 := max_le (by norm_num) (by linarith)
    linarith
  have hs := sum_le_sum hterm
  simpa [mul_comm] using hs.trans h

#print axioms neighbor_obstruction
#print axioms neighbor_obstruction_two

end

end FractionalCuts.TripleWeights
