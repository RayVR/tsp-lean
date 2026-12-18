import HeavyStar

/-!
# Contraction at two heavy neighbors

The contraction removes a city with two heavy neighbors.
Its remaining incident triples move to triples through the two neighbors.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertex type after one vertex is removed. -/
abbrev Without (v : V) := {i : V // i ≠ v}

private def pairAB [DecidableEq V] (a b i j : V) : Prop :=
  (i = a ∧ j = b) ∨ (i = b ∧ j = a)

private noncomputable instance pairABDecidable [DecidableEq V] (a b i j : V) :
    Decidable (pairAB a b i j) := Classical.propDecidable _

omit [Fintype V] in
private theorem pairAB_swap (a b i j : V) : pairAB a b i j ↔ pairAB a b j i := by
  simp [pairAB, and_comm, or_comm]

private noncomputable def heavyTerm {R : Type} [Zero R] [Add R] (U : V → V → V → R) (v a b i j k : V) : R := by
  classical
  exact if pairAB a b i j ∧ k ≠ a ∧ k ≠ b then U v a k + U v b k else 0

/-- The mass increment on triples through the two heavy neighbors. -/
def heavyIncrement {R : Type} [Zero R] [Add R] (U : V → V → V → R) (v a b i j k : V) : R :=
  heavyTerm U v a b i j k + heavyTerm U v a b i k j + heavyTerm U v a b j k i

/-- Delete `v` and move its remaining mass through `a` and `b`. -/
def heavyReduced {R : Type} [Zero R] [Add R] (U : V → V → V → R) (v a b : V) :
    Without v → Without v → Without v → R :=
  fun i j k => U i j k + heavyIncrement U v a b i j k

omit [Fintype V] in
/-- The same formula contracts real weights and integer counts. -/
theorem heavyReduced_scale {U : V → V → V → ℝ} {q : ℕ}
    {m : V → V → V → ℕ} (hm : ∀ i j k, 3 * (q : ℝ) * U i j k = m i j k)
    (v a b : V) (i j k : Without v) :
    3 * (q : ℝ) * heavyReduced U v a b i j k = heavyReduced m v a b i j k := by
  classical
  unfold heavyReduced heavyIncrement heavyTerm
  simp only [Nat.cast_add,mul_add,apply_ite (fun x : ℕ => (x : ℝ)),mul_ite,mul_zero,
    Nat.cast_zero,hm]

omit [Fintype V] in
private theorem heavyTerm_swap (U : V → V → V → ℝ) (v a b i j k : V) :
    heavyTerm U v a b i j k = heavyTerm U v a b j i k := by
  classical
  unfold heavyTerm
  rw [if_congr (and_congr (pairAB_swap a b i j) Iff.rfl) rfl]
  rfl

omit [Fintype V] in
private theorem heavyIncrement_arms (U : V → V → V → ℝ) (v a b i j k : V) :
    heavyIncrement U v a b i j k = heavyIncrement U v a b i k j := by
  unfold heavyIncrement
  rw [heavyTerm_swap U v a b k j i]
  ring

omit [Fintype V] in
private theorem heavyIncrement_centers (U : V → V → V → ℝ) (v a b i j k : V) :
    heavyIncrement U v a b i j k = heavyIncrement U v a b j i k := by
  unfold heavyIncrement
  rw [heavyTerm_swap U v a b i j k]
  ring

omit [Fintype V] in
private theorem heavyIncrement_swap_ab (U : V → V → V → ℝ) (v a b i j k : V) :
    heavyIncrement U v a b i j k = heavyIncrement U v b a i j k := by
  classical
  unfold heavyIncrement heavyTerm pairAB
  simp only [and_comm, and_left_comm, or_comm, or_left_comm]
  ring

omit [Fintype V] in
private theorem heavyIncrement_diag (U : V → V → V → ℝ) (v a b i j : V)
    (hab : a ≠ b) :
    heavyIncrement U v a b i j j = 0 := by
  classical
  unfold heavyIncrement heavyTerm pairAB
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all

private theorem heavyReduced_nonneg {U : V → V → V → ℝ} (hu : TripleWeights U)
    (v a b : V) (i j k : Without v) : 0 ≤ heavyReduced U v a b i j k := by
  unfold heavyReduced heavyIncrement heavyTerm
  repeat' first | split | apply add_nonneg
  all_goals first | exact hu.nonneg _ _ _ | exact le_rfl

private theorem heavyReduced_arms {U : V → V → V → ℝ} (hu : TripleWeights U)
    (v a b : V) (i j k : Without v) :
    heavyReduced U v a b i j k = heavyReduced U v a b i k j := by
  unfold heavyReduced
  rw [hu.arms, heavyIncrement_arms]

private theorem heavyReduced_centers {U : V → V → V → ℝ} (hu : TripleWeights U)
    (v a b : V) (i j k : Without v) :
    heavyReduced U v a b i j k = heavyReduced U v a b j i k := by
  unfold heavyReduced
  rw [hu.centers, heavyIncrement_centers]

private theorem heavyReduced_diag {U : V → V → V → ℝ} (hu : TripleWeights U)
    (v a b : V) (hab : a ≠ b) (i j : Without v) :
    heavyReduced U v a b i j j = 0 := by
  unfold heavyReduced
  rw [hu.diag, heavyIncrement_diag U v a b i j hab]
  norm_num

omit [Fintype V] in
private theorem heavyIncrement_eq_zero_of_no_pair
    (U : V → V → V → ℝ) (v a b i j k : V)
    (h : ¬ ({a, b} : Finset V) ⊆ {i, j, k}) :
    heavyIncrement U v a b i j k = 0 := by
  classical
  unfold heavyIncrement heavyTerm pairAB
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_insert, Finset.mem_singleton] at h
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
      by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all

theorem sum_without_add {R : Type} [AddCommMonoid R] (v : V) (f : V → R) :
    (∑ i : Without v, f i) + f v = ∑ i, f i := by
  have hsub := Finset.sum_subtype (p := fun i : V => i ≠ v)
    (F := inferInstance) (Finset.univ.erase v) (by simp) f
  have herase := Finset.sum_erase_add (Finset.univ : Finset V) f (Finset.mem_univ v)
  rwa [hsub] at herase

private theorem sum_without (v : V) (f : V → ℝ) :
    (∑ i : Without v, f i) = ∑ i, f i - f v :=
  eq_sub_of_add_eq (sum_without_add v f)

private theorem sum_except_heavy_pair {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b)
    (f : Without v → ℝ) :
    (∑ i : Without v,
      if i ≠ (⟨a, ha⟩ : Without v) ∧ i ≠ (⟨b, hb⟩ : Without v) then f i else 0) =
      (∑ i, f i) - f ⟨a, ha⟩ - f ⟨b, hb⟩ := by
  let a' : Without v := ⟨a, ha⟩
  let b' : Without v := ⟨b, hb⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hset : (Finset.univ.filter fun i : Without v => i ≠ a' ∧ i ≠ b') =
      (Finset.univ.erase a').erase b' := by
    ext i
    simp [and_comm]
  rw [← Finset.sum_filter, hset]
  have hbmem : b' ∈ (Finset.univ.erase a') := by simp [hab'.symm]
  rw [sum_erase_eq_sub hbmem,sum_erase_eq_sub (mem_univ a')]

private theorem increment_ab {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3)
    (hm : U v a b = 1 / 3) :
    (∑ k : Without v, heavyIncrement U v a b
      (⟨a, hva.symm⟩ : Without v) (⟨b, hvb.symm⟩ : Without v) k) =
      2 / 3 := by
  have hterm (k : Without v) :
      heavyIncrement U v a b (⟨a, hva.symm⟩ : Without v)
          (⟨b, hvb.symm⟩ : Without v) k =
        if k ≠ (⟨a, hva.symm⟩ : Without v) ∧
            k ≠ (⟨b, hvb.symm⟩ : Without v)
        then U v a k + U v b k else 0 := by
    have haeq : k = (⟨a, hva.symm⟩ : Without v) ↔ k.1 = a := by
      constructor
      · exact fun h => congrArg Subtype.val h
      · exact fun h => Subtype.ext h
    have hbeq : k = (⟨b, hvb.symm⟩ : Without v) ↔ k.1 = b := by
      constructor
      · exact fun h => congrArg Subtype.val h
      · exact fun h => Subtype.ext h
    unfold heavyIncrement heavyTerm pairAB
    by_cases hka : k.1 = a <;> by_cases hkb : k.1 = b <;> simp_all [haeq, hbeq]
  simp_rw [hterm]
  rw [sum_except_heavy_pair hva.symm hvb.symm hab (fun k => U v a k + U v b k)]
  simp only [Finset.sum_add_distrib]
  rw [sum_without, sum_without]
  have hva0 : U v a v = 0 := by rw [hu.centers, hu.diag]
  have hvb0 : U v b v = 0 := by rw [hu.centers, hu.diag]
  have hba : U v b a = 1 / 3 := by rw [hu.arms, hm]
  rw [show (∑ i, U v a i) = used U v a by rfl,
    show (∑ i, U v b i) = used U v b by rfl,
    ha, hb, hva0, hvb0, hu.diag, hu.diag, hm, hba]
  norm_num

private theorem used_at_outside {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b i : V} (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b)
    (hz : ∀ x, x ≠ a → x ≠ b → ∀ y, y ≠ a → y ≠ b → U v x y = 0) :
    used U i v = U v a i + U v b i := by
  have hsum : (∑ j, U v i j) = U v i a + U v i b := by
    have hzero : (∑ j ∈ (Finset.univ.erase a).erase b, U v i j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hja : j ≠ a := by
        exact fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 h
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      exact hz i hia hib j hja hjb
    have hbmem : b ∈ Finset.univ.erase a := by simp [hab.symm]
    have h₁ := Finset.sum_erase_add (Finset.univ.erase a) (U v i) hbmem
    have h₂ := Finset.sum_erase_add (Finset.univ : Finset V) (U v i)
      (Finset.mem_univ a)
    rw [hzero] at h₁
    linarith
  calc
    used U i v = ∑ j, U i v j := rfl
    _ = ∑ j, U v i j := by
      apply Finset.sum_congr rfl
      intro j _
      exact hu.centers i v j
    _ = U v i a + U v i b := hsum
    _ = U v a i + U v b i := by rw [hu.arms v i a, hu.arms v i b]

private theorem pair_sum {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b)
    (z : ℝ) :
    (∑ i : Without v, ∑ j : Without v, if pairAB a b i j then z else 0) = 2 * z := by
  classical
  let a' : Without v := ⟨a, ha⟩
  let b' : Without v := ⟨b, hb⟩
  have haeq (x : Without v) : x.1 = a ↔ x = a' := by
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  have hbeq (x : Without v) : x.1 = b ↔ x = b' := by
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hp (i j : Without v) :
      pairAB a b i j ↔ (i = a' ∧ j = b') ∨ (i = b' ∧ j = a') := by
    unfold pairAB
    rw [haeq i, hbeq j, hbeq i, haeq j]
  have hpoint (i j : Without v) :
      (if pairAB a b i j then z else 0) =
        (if i = a' then if j = b' then z else 0 else 0) +
          (if i = b' then if j = a' then z else 0 else 0) := by
    by_cases h₁ : i = a' ∧ j = b'
    · rcases h₁ with ⟨rfl, rfl⟩
      simp [hp, hab']
    · by_cases h₂ : i = b' ∧ j = a'
      · rcases h₂ with ⟨rfl, rfl⟩
        simp [hp, hab']
      · have hz₁ : (if i = a' then if j = b' then z else 0 else 0) = 0 := by
          by_cases hi : i = a' <;> by_cases hj : j = b' <;> simp_all
        have hz₂ : (if i = b' then if j = a' then z else 0 else 0) = 0 := by
          by_cases hi : i = b' <;> by_cases hj : j = a' <;> simp_all
        simp [hp i j, h₁, h₂, hz₁, hz₂]
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp [a', b', hab, hab.symm, Finset.sum_ite_irrel]
  ring

private theorem increment_degree {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3)
    (hm : U v a b = 1 / 3)
    (hz : ∀ i, i ≠ a → i ≠ b → ∀ j, j ≠ a → j ≠ b → U v i j = 0)
    (i : Without v) :
    (∑ j : Without v, ∑ k : Without v, heavyIncrement U v a b i j k) =
      2 * used U i v := by
  classical
  let a' : Without v := ⟨a, hva.symm⟩
  let b' : Without v := ⟨b, hvb.symm⟩
  have haeq (x : Without v) : x.1 = a ↔ x = a' := by
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  have hbeq (x : Without v) : x.1 = b ↔ x = b' := by
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  by_cases hia : i.1 = a
  · have hi : i = a' := Subtype.ext hia
    subst i
    have hs := increment_ab hu hva hvb hab ha hb hm
    unfold heavyIncrement heavyTerm pairAB at hs ⊢
    simp only [Finset.sum_add_distrib, ite_and, ite_or]
    simp_rw [haeq, hbeq] at hs ⊢
    simp [a', b', hab, hab.symm, hva, hvb, haeq, hbeq,
      Finset.sum_ite_irrel] at hs ⊢
    have hsame :
        (∑ x : Without v, if x = a' then 0 else if x = b' then 0
          else U v a x + U v b x) = 2 / 3 := by
      calc
        _ = ∑ x, if x ≠ a' ∧ x ≠ b' then U v a x + U v b x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hxa : x = a' <;> by_cases hxb : x = b' <;> simp [hxa, hxb]
        _ = 2 / 3 := hs
    rw [← hu.symmetric v a, ha]
    change
      (∑ x : Without v, if x = a' then 0 else if x = b' then 0
        else U v a x + U v b x) +
      (∑ x : Without v, if x = a' then 0 else if x = b' then 0
        else U v a x + U v b x) = 2 * (2 / 3)
    rw [hsame]
    norm_num
  by_cases hib : i.1 = b
  · have hi : i = b' := Subtype.ext hib
    subst i
    have hs := increment_ab hu hva hvb hab ha hb hm
    unfold heavyIncrement heavyTerm pairAB at hs ⊢
    simp only [Finset.sum_add_distrib, ite_and, ite_or]
    simp_rw [haeq, hbeq] at hs ⊢
    simp [a', b', hab, hab.symm, hva, hvb, haeq, hbeq,
      hu.arms v a, hu.arms v b, Finset.sum_ite_irrel] at hs ⊢
    have hsame :
        (∑ x : Without v, if x = a' then 0 else if x = b' then 0
          else U v x a + U v x b) = 2 / 3 := by
      calc
        _ = ∑ x, if x ≠ a' ∧ x ≠ b' then U v x a + U v x b else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hxa : x = a' <;> by_cases hxb : x = b' <;> simp [hxa, hxb]
        _ = 2 / 3 := hs
    rw [← hu.symmetric v b, hb]
    change
      (∑ x : Without v, if x = a' then 0 else if x = b' then 0
        else U v x a + U v x b) +
      (∑ x : Without v, if x = a' then 0 else if x = b' then 0
        else U v x a + U v x b) = 2 * (2 / 3)
    rw [hsame]
    norm_num
  · have hout := used_at_outside hu hab hia hib hz
    have hinc (j k : Without v) :
        heavyIncrement U v a b i j k =
          if pairAB a b j k then U v a i + U v b i else 0 := by
      unfold heavyIncrement heavyTerm
      simp [pairAB, hia, hib]
    simp_rw [hinc]
    rw [pair_sum hva.symm hvb.symm hab]
    linarith

private theorem restricted_degree {U : V → V → V → ℝ} (hu : TripleWeights U)
    (v : V) (i : Without v) :
    (∑ j : Without v, ∑ k : Without v, U i j k) =
      2 - 2 * used U i v := by
  have hinner (j : Without v) :
      (∑ k : Without v, U i j k) = used U i j - U i j v := by
    rw [sum_without]
    rfl
  simp_rw [hinner, Finset.sum_sub_distrib]
  rw [sum_without]
  have hsum : (∑ j, U i j v) = used U i v := by
    unfold used
    apply Finset.sum_congr rfl
    intro j _
    exact hu.arms i j v
  have hsub : (∑ j : Without v, U i j v) = (∑ j, U i j v) - U i v v :=
    sum_without v (fun j => U i j v)
  rw [hsub, hu.degree, hsum, hu.diag]
  ring

private theorem heavyReduced_degree {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3)
    (hm : U v a b = 1 / 3)
    (hz : ∀ i, i ≠ a → i ≠ b → ∀ j, j ≠ a → j ≠ b → U v i j = 0)
    (i : Without v) : ∑ j, used (heavyReduced U v a b) i j = 2 := by
  unfold used heavyReduced
  simp_rw [Finset.sum_add_distrib]
  have hbase := restricted_degree hu v i
  have hadd := increment_degree hu hva hvb hab ha hb hm hz i
  linarith

/-- The heavy edge gains one third after the contraction. -/
theorem heavyReduced_ab {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3)
    (hm : U v a b = 1 / 3) :
    used (heavyReduced U v a b) (⟨a, hva.symm⟩ : Without v)
        (⟨b, hvb.symm⟩ : Without v) = used U a b + 1 / 3 := by
  unfold used heavyReduced
  simp_rw [Finset.sum_add_distrib]
  rw [sum_without, increment_ab hu hva hvb hab ha hb hm]
  have habv : U a b v = U v a b := (hu.arms a b v).trans (hu.centers a v b)
  rw [habv, hm]
  ring

private def liftSet {v : V} (S : Finset (Without v)) : Finset V :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype V] [DecidableEq V] in
private theorem liftSet_card {v : V} (S : Finset (Without v)) :
    (liftSet S).card = S.card := by
  simp [liftSet]

omit [Fintype V] [DecidableEq V] in
private theorem liftSet_mem {v : V} (S : Finset (Without v)) (i : Without v) :
    i.1 ∈ liftSet S ↔ i ∈ S := by
  simp only [liftSet, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, he⟩
    exact Subtype.ext he ▸ hj
  · intro hi
    exact ⟨i, hi, rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem vertex_not_mem_liftSet {v : V} (S : Finset (Without v)) :
    v ∉ liftSet S := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact i.property hi

omit [Fintype V] [DecidableEq V] in
private theorem tripleMass_lift {U : V → V → V → ℝ} {v : V}
    (S : Finset (Without v)) :
    tripleMass (fun i j k : Without v => U i j k) S = tripleMass U (liftSet S) := by
  simp [tripleMass, liftSet]

omit [Fintype V] in
private theorem tripleMass_reduced_split {U : V → V → V → ℝ} {v a b : V}
    (S : Finset (Without v)) :
    tripleMass (heavyReduced U v a b) S =
      tripleMass U (liftSet S) +
        tripleMass (fun i j k : Without v => heavyIncrement U v a b i j k) S := by
  unfold tripleMass heavyReduced
  simp only [Finset.sum_add_distrib]
  have h := tripleMass_lift (U := U) S
  unfold tripleMass at h
  rw [h]

omit [Fintype V] in
private theorem increment_mass_without_a {U : V → V → V → ℝ}
    {v a b : V} (ha : a ≠ v) (S : Finset (Without v))
    (hA : (⟨a, ha⟩ : Without v) ∉ S) :
    tripleMass (fun i j k : Without v => heavyIncrement U v a b i j k) S = 0 := by
  unfold tripleMass
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro k hk
  apply heavyIncrement_eq_zero_of_no_pair
  intro hsub
  have haMem : a ∈ ({i.1, j.1, k.1} : Finset V) := hsub (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at haMem
  rcases haMem with hai | haj | hak
  · have he : i = ⟨a, ha⟩ := Subtype.ext hai.symm
    exact hA (he ▸ hi)
  · have he : j = ⟨a, ha⟩ := Subtype.ext haj.symm
    exact hA (he ▸ hj)
  · have he : k = ⟨a, ha⟩ := Subtype.ext hak.symm
    exact hA (he ▸ hk)

omit [Fintype V] in
private theorem increment_row_a {U : V → V → V → ℝ}
    {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b)
    (S : Finset (Without v)) (hB : (⟨b, hb⟩ : Without v) ∈ S) :
    (∑ i ∈ S, ∑ j ∈ S,
      heavyIncrement U v a b (⟨a, ha⟩ : Without v) i j) =
      2 * ∑ k ∈ S,
        heavyIncrement U v a b (⟨a, ha⟩ : Without v)
          (⟨b, hb⟩ : Without v) k := by
  let a' : Without v := ⟨a, ha⟩
  let b' : Without v := ⟨b, hb⟩
  have haeq (x : Without v) : x.1 = a ↔ x = a' := by
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  have hbeq (x : Without v) : x.1 = b ↔ x = b' := by
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  have hane (x : Without v) : x ≠ a' ↔ x.1 ≠ a := (not_congr (haeq x)).symm
  have hbne (x : Without v) : x ≠ b' ↔ x.1 ≠ b := (not_congr (hbeq x)).symm
  have hrow (i j : Without v) :
      heavyIncrement U v a b a' i j =
        (if i = b' ∧ j ≠ a' ∧ j ≠ b' then U v a j + U v b j else 0) +
        (if j = b' ∧ i ≠ a' ∧ i ≠ b' then U v a i + U v b i else 0) := by
    unfold heavyIncrement heavyTerm pairAB
    simp_rw [haeq, hbeq, ← hane, ← hbne]
    by_cases hia : i = a' <;> by_cases hib : i = b' <;>
      by_cases hja : j = a' <;> by_cases hjb : j = b' <;>
        simp_all [a', b', haeq, hbeq, hab, hab.symm]
  have habrow (k : Without v) :
      heavyIncrement U v a b a' b' k =
        if k ≠ a' ∧ k ≠ b' then U v a k + U v b k else 0 := by
    unfold heavyIncrement heavyTerm pairAB
    simp_rw [haeq, hbeq, ← hane, ← hbne]
    by_cases hka : k = a' <;> by_cases hkb : k = b' <;>
      simp_all [a', b', haeq, hbeq, hab, hab.symm]
  change (∑ i ∈ S, ∑ j ∈ S, heavyIncrement U v a b a' i j) =
    2 * ∑ k ∈ S, heavyIncrement U v a b a' b' k
  have hB' : b' ∈ S := hB
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib, ite_and]
  simp [hB', Finset.sum_ite_irrel]
  ring

omit [Fintype V] in
private theorem increment_mass {U : V → V → V → ℝ}
    {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b)
    (S : Finset (Without v)) (hA : (⟨a, ha⟩ : Without v) ∈ S)
    (hB : (⟨b, hb⟩ : Without v) ∈ S) :
    tripleMass (fun i j k : Without v => heavyIncrement U v a b i j k) S =
      6 * ∑ k ∈ S,
        heavyIncrement U v a b (⟨a, ha⟩ : Without v)
          (⟨b, hb⟩ : Without v) k := by
  let T := fun i j k : Without v => heavyIncrement U v a b i j k
  have hzero : tripleMass T (S.erase ⟨a, ha⟩) = 0 :=
    increment_mass_without_a ha (S.erase ⟨a, ha⟩) (by simp)
  have herase := tripleMass_erase (V := Without v)
    (fun i j k => heavyIncrement_arms U v a b i j k)
    (fun i j k => heavyIncrement_centers U v a b i j k)
    (fun i j => heavyIncrement_diag U v a b i j hab) S hA
  change tripleMass T S = tripleMass T (S.erase ⟨a, ha⟩) +
    3 * ∑ i ∈ S, ∑ j ∈ S, T ⟨a, ha⟩ i j at herase
  rw [hzero, zero_add, increment_row_a ha hb hab S hB] at herase
  change _ = 6 * _
  linarith

omit [Fintype V] in
private theorem increment_ab_point {U : V → V → V → ℝ}
    {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b)
    (k : Without v) :
    heavyIncrement U v a b (⟨a, ha⟩ : Without v) (⟨b, hb⟩ : Without v) k =
      if k ≠ ⟨a, ha⟩ ∧ k ≠ ⟨b, hb⟩ then U v a k + U v b k else 0 := by
  let a' : Without v := ⟨a, ha⟩
  let b' : Without v := ⟨b, hb⟩
  have haeq : k.1 = a ↔ k = a' := by
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  have hbeq : k.1 = b ↔ k = b' := by
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  have hane : k ≠ a' ↔ k.1 ≠ a := (not_congr haeq).symm
  have hbne : k ≠ b' ↔ k.1 ≠ b := (not_congr hbeq).symm
  unfold heavyIncrement heavyTerm pairAB
  simp_rw [haeq, hbeq, ← hane, ← hbne]
  by_cases hka : k = a' <;> by_cases hkb : k = b' <;>
    simp_all [a', b', hab, hab.symm]

private theorem heavy_row_mass {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b)
    (hm : U v a b = 1 / 3)
    (hz : ∀ i, i ≠ a → i ≠ b → ∀ j, j ≠ a → j ≠ b → U v i j = 0)
    (S : Finset (Without v)) (hA : (⟨a, ha⟩ : Without v) ∈ S)
    (hB : (⟨b, hb⟩ : Without v) ∈ S) :
    (∑ i ∈ S, ∑ j ∈ S, U v i j) =
      2 / 3 + 2 * ∑ k ∈ S,
        heavyIncrement U v a b (⟨a, ha⟩ : Without v)
          (⟨b, hb⟩ : Without v) k := by
  let a' : Without v := ⟨a, ha⟩
  let b' : Without v := ⟨b, hb⟩
  let R := (S.erase a').erase b'
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hAR : a' ∉ R := by simp [R]
  have hBR : b' ∉ R := by simp [R]
  have hAout : a' ∉ insert b' R := by simp [hab', hAR]
  have hA' : a' ∈ S := hA
  have hB' : b' ∈ S := hB
  have hS : S = insert a' (insert b' R) := by
    ext i
    simp only [R, Finset.mem_insert, Finset.mem_erase]
    by_cases hiA : i = a'
    · simp [hiA, hA']
    by_cases hiB : i = b'
    · simp [hiB, hB']
    · simp [hiA, hiB]
  have hzero : (∑ i ∈ R, ∑ j ∈ R, U v i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hia : i.1 ≠ a := fun h => hAR ((show i = a' from Subtype.ext h) ▸ hi)
    have hib : i.1 ≠ b := fun h => hBR ((show i = b' from Subtype.ext h) ▸ hi)
    have hja : j.1 ≠ a := fun h => hAR ((show j = a' from Subtype.ext h) ▸ hj)
    have hjb : j.1 ≠ b := fun h => hBR ((show j = b' from Subtype.ext h) ▸ hj)
    exact hz i hia hib j hja hjb
  have hba : U v b a = 1 / 3 := by rw [hu.arms, hm]
  have hsum :
      (∑ x ∈ R, if x ≠ a' ∧ x ≠ b' then U v x a + U v x b else 0) =
        (∑ x ∈ R, U v x a) + (∑ x ∈ R, U v x b) := by
    calc
      _ = ∑ x ∈ R, (U v x a + U v x b) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [if_pos ⟨fun h => hAR (h ▸ hx), fun h => hBR (h ▸ hx)⟩]
      _ = _ := by rw [Finset.sum_add_distrib]
  rw [hS]
  simp only [Finset.sum_insert hAout, Finset.sum_insert hBR]
  simp only [Finset.sum_add_distrib]
  rw [hzero]
  simp_rw [increment_ab_point ha hb hab]
  simp [a', b', R, hab', hab'.symm, hAR, hBR, hu.diag, hm, hba,
    hu.arms v a, hu.arms v b]
  rw [hsum]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem row_lift {U : V → V → V → ℝ} {v : V}
    (S : Finset (Without v)) :
    (∑ i ∈ liftSet S, ∑ j ∈ liftSet S, U v i j) =
      ∑ i ∈ S, ∑ j ∈ S, U v i j := by
  simp [liftSet]

private theorem heavyReduced_sparse {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hm : U v a b = 1 / 3)
    (hz : ∀ i, i ≠ a → i ≠ b → ∀ j, j ≠ a → j ≠ b → U v i j = 0)
    (S : Finset (Without v)) (hcard : 2 ≤ S.card) (hproper : S ≠ Finset.univ) :
    tripleMass (heavyReduced U v a b) S ≤ 2 * ((S.card : ℝ) - 2) := by
  let a' : Without v := ⟨a, hva.symm⟩
  let b' : Without v := ⟨b, hvb.symm⟩
  have hLiftCard : (liftSet S).card = S.card := liftSet_card S
  have hLiftProper : liftSet S ≠ (Finset.univ : Finset V) := by
    intro he
    exact vertex_not_mem_liftSet S (he.symm ▸ Finset.mem_univ v)
  by_cases hA : a' ∈ S
  · by_cases hB : b' ∈ S
    · have hvLift : v ∉ liftSet S := vertex_not_mem_liftSet S
      have hAugProper : insert v (liftSet S) ≠ (Finset.univ : Finset V) := by
        intro he
        apply hproper
        ext i
        simp only [Finset.mem_univ, iff_true]
        have hi : i.1 ∈ insert v (liftSet S) := he.symm ▸ Finset.mem_univ i.1
        rcases Finset.mem_insert.mp hi with hi | hi
        · exact (i.property hi).elim
        · exact (liftSet_mem S i).mp hi
      have hAugCard : (insert v (liftSet S)).card = S.card + 1 := by
        rw [Finset.card_insert_of_not_mem hvLift, hLiftCard]
      have hs := hu.sparse (insert v (liftSet S)) (by omega) hAugProper
      have hsplit := tripleMass_insert hu.arms hu.centers hu.diag
        (liftSet S) hvLift
      have hrow := heavy_row_mass hu hva.symm hvb.symm hab hm hz S hA hB
      have hrowLift := row_lift (U := U) S
      have hadd := increment_mass (U := U) hva.symm hvb.symm hab S hA hB
      have hreduced := tripleMass_reduced_split (U := U) (v := v) (a := a) (b := b) S
      rw [hAugCard] at hs
      norm_num [Nat.cast_add] at hs
      rw [hrowLift, hrow] at hsplit
      linarith
    · have hzero :
          tripleMass (fun i j k : Without v => heavyIncrement U v a b i j k) S = 0 := by
        have hz' := increment_mass_without_a (U := U) (a := b) (b := a)
          hvb.symm S hB
        simpa only [heavyIncrement_swap_ab U v a b] using hz'
      rw [tripleMass_reduced_split, hzero, add_zero]
      have hs := hu.sparse (liftSet S) (by omega) hLiftProper
      rwa [hLiftCard] at hs
  · have hzero := increment_mass_without_a (U := U) (a := a) (b := b)
      hva.symm S hA
    rw [tripleMass_reduced_split, hzero, add_zero]
    have hs := hu.sparse (liftSet S) (by omega) hLiftProper
    rwa [hLiftCard] at hs

private theorem increment_left_outside {U : V → V → V → ℝ}
    {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b)
    (i : Without v) (hia : i.1 ≠ a) (hib : i.1 ≠ b) :
    (∑ k : Without v,
      heavyIncrement U v a b (⟨a, ha⟩ : Without v) i k) =
      U v a i + U v b i := by
  let b' : Without v := ⟨b, hb⟩
  have hia' : i ≠ (⟨a, ha⟩ : Without v) :=
    fun h => hia (congrArg Subtype.val h)
  have hib' : i ≠ b' := fun h => hib (congrArg Subtype.val h)
  rw [Finset.sum_eq_single b']
  · rw [heavyIncrement_arms]
    rw [increment_ab_point ha hb hab]
    rw [if_pos ⟨hia', hib'⟩]
  · intro k _ hk
    have hkb : k.1 ≠ b := fun h => hk (Subtype.ext h)
    unfold heavyIncrement heavyTerm pairAB
    simp [hia, hib, hkb, hab]
  · simp

/-- Edges disjoint from the heavy pair keep their weights. -/
theorem heavyReduced_outside {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V}
    (i j : Without v) (hia : i.1 ≠ a) (hib : i.1 ≠ b)
    (hja : j.1 ≠ a) (hjb : j.1 ≠ b)
    (hz : ∀ x, x ≠ a → x ≠ b → ∀ y, y ≠ a → y ≠ b → U v x y = 0) :
    used (heavyReduced U v a b) i j = used U i j := by
  have hinc (k : Without v) : heavyIncrement U v a b i j k = 0 := by
    unfold heavyIncrement heavyTerm pairAB
    simp [hia, hib, hja, hjb]
  unfold used heavyReduced
  simp_rw [Finset.sum_add_distrib, hinc]
  rw [sum_without]
  have hzero : U i j v = 0 := by
    rw [hu.arms i j v, hu.centers i v j]
    exact hz i hia hib j hja hjb
  rw [hzero]
  simp

/-- An edge from `a` receives the mass formerly carried through `v` and `b`. -/
theorem heavyReduced_from_a {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (i : Without v) (hia : i.1 ≠ a) (hib : i.1 ≠ b) :
    used (heavyReduced U v a b) (⟨a, hva.symm⟩ : Without v) i =
      used U a i + U v b i := by
  unfold used heavyReduced
  simp_rw [Finset.sum_add_distrib]
  rw [sum_without, increment_left_outside hva.symm hvb.symm hab i hia hib]
  have hremove : U a i v = U v a i := by
    rw [hu.arms a i v, hu.centers a v i]
  rw [hremove]
  ring

/-- An edge from `b` receives the mass formerly carried through `v` and `a`. -/
theorem heavyReduced_from_b {U : V → V → V → ℝ} (hu : TripleWeights U)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (i : Without v) (hia : i.1 ≠ a) (hib : i.1 ≠ b) :
    used (heavyReduced U v a b) (⟨b, hvb.symm⟩ : Without v) i =
      used U b i + U v a i := by
  have hswap :
      used (heavyReduced U v a b) (⟨b, hvb.symm⟩ : Without v) i =
        used (heavyReduced U v b a) (⟨b, hvb.symm⟩ : Without v) i := by
    unfold used heavyReduced
    apply Finset.sum_congr rfl
    intro k _
    rw [heavyIncrement_swap_ab]
  rw [hswap, heavyReduced_from_a hu hvb hva hab.symm i hib hia]

/-- Contract a vertex that has two distinct edges of weight two thirds. -/
theorem TripleWeights.heavy_contraction {U : V → V → V → ℝ}
    (hu : TripleWeights U) (hn : 5 ≤ Fintype.card V)
    {v a b : V} (ha : used U v a = 2 / 3) (hb : used U v b = 2 / 3)
    (hab : a ≠ b) :
    TripleWeights (heavyReduced U v a b) ∧
      used U a b = 1 / 3 ∧
      used (heavyReduced U v a b)
        (⟨a, (hu.ne_of_heavy ha).symm⟩ : Without v)
        (⟨b, (hu.ne_of_heavy hb).symm⟩ : Without v) = 2 / 3 := by
  have hva := hu.ne_of_heavy ha
  have hvb := hu.ne_of_heavy hb
  obtain ⟨hm, hz⟩ := hu.heavy_pair (by omega) ha hb hab
  have hr : TripleWeights (heavyReduced U v a b) := {
    nonneg := heavyReduced_nonneg hu v a b
    arms := heavyReduced_arms hu v a b
    centers := heavyReduced_centers hu v a b
    diag := heavyReduced_diag hu v a b hab
    degree := heavyReduced_degree hu hva hvb hab ha hb hm hz
    sparse := heavyReduced_sparse hu hva hvb hab hm hz
  }
  have hskip := hu.heavy_skip hn ha hb hab
  refine ⟨hr, hskip, ?_⟩
  rw [heavyReduced_ab hu hva hvb hab ha hb hm, hskip]
  norm_num

#print axioms TripleWeights.heavy_contraction

end
end FractionalCuts
