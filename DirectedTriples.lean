import TripleAverage

/-!
# Directed construction of symmetric triple weights

Two outgoing labels at each vertex define one unordered triple. A deleted-vertex
expansion condition gives the required sparsity bound.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two orders of the outgoing pair at one vertex. -/
def directedTurns (f g : V → V) (i a b : V) : ℝ :=
  if (a = f i ∧ b = g i) ∨ (a = g i ∧ b = f i) then 1 else 0

/-- The cyclic average assigns weight one to each unordered triple. -/
def directedTriples (f g : V → V) : V → V → V → ℝ :=
  symmetrizeTurns (directedTurns f g)

omit [Fintype V] in
private theorem turns_nonneg (f g : V → V) (i a b : V) :
    0 ≤ directedTurns f g i a b := by
  unfold directedTurns
  split <;> norm_num

omit [Fintype V] in
private theorem turns_symm (f g : V → V) (i a b : V) :
    directedTurns f g i a b = directedTurns f g i b a := by
  unfold directedTurns
  aesop

omit [Fintype V] in
private theorem turns_zero (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (i a b : V) (h : a = b ∨ a = i ∨ b = i) : directedTurns f g i a b = 0 := by
  unfold directedTurns
  split_ifs with hp
  · rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst a
      subst b
      rcases h with h | h | h
      · exact ((hd i).2.2 h).elim
      · exact ((hd i).1 h.symm).elim
      · exact ((hd i).2.1 h.symm).elim
    · subst a
      subst b
      rcases h with h | h | h
      · exact ((hd i).2.2 h.symm).elim
      · exact ((hd i).2.1 h.symm).elim
      · exact ((hd i).1 h.symm).elim
  · rfl

private theorem turns_row (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i) (i : V) :
    ∑ a, ∑ b, directedTurns f g i a b = 2 := by
  have hterm (a : V) : ∑ b, directedTurns f g i a b =
      (if f i = a then (1 : ℝ) else 0) + if g i = a then 1 else 0 := by
    have hfg := (hd i).2.2
    by_cases hf : f i = a <;> by_cases hg : g i = a
    · exact (hfg (hf.trans hg.symm)).elim
    · subst a
      simp [directedTurns, hfg, Ne.symm hfg, hg]
    · subst a
      simp [directedTurns, hfg, Ne.symm hfg, hf]
    · simp [directedTurns, hf, hg, Ne.symm hf, Ne.symm hg]
  simp_rw [hterm]
  rw [sum_add_distrib]
  norm_num

private theorem turns_endpoint (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i) (i v : V) :
    ∑ b, directedTurns f g i v b =
      (if f i = v then 1 else 0) + if g i = v then 1 else 0 := by
  have hfg := (hd i).2.2
  by_cases hf : f i = v <;> by_cases hg : g i = v
  · exact (hfg (hf.trans hg.symm)).elim
  · subst v
    simp [directedTurns, hfg, Ne.symm hfg, hg]
  · subst v
    simp [directedTurns, hfg, Ne.symm hfg, hf]
  · simp [directedTurns, hf, hg, Ne.symm hf, Ne.symm hg]

private theorem endpoint_total (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (hdegree : ∀ v,
      (univ.filter fun i => f i = v).card +
        (univ.filter fun i => g i = v).card = 2) (v : V) :
    ∑ i, ∑ b, directedTurns f g i v b = 2 := by
  simp_rw [turns_endpoint f g hd]
  rw [sum_add_distrib]
  have hf : (∑ i, if f i = v then (1 : ℝ) else 0) =
      ((univ.filter fun i => f i = v).card : ℝ) := by simp
  have hg : (∑ i, if g i = v then (1 : ℝ) else 0) =
      ((univ.filter fun i => g i = v).card : ℝ) := by simp
  rw [hf, hg, ← Nat.cast_add, hdegree v]
  norm_num

omit [Fintype V] in
private theorem triples_nonneg (f g : V → V) (i a b : V) :
    0 ≤ directedTriples f g i a b := by
  unfold directedTriples symmetrizeTurns
  exact div_nonneg (add_nonneg (add_nonneg (turns_nonneg f g i a b)
    (turns_nonneg f g a i b)) (turns_nonneg f g b a i)) (by norm_num)

omit [Fintype V] in
private theorem triples_arms (f g : V → V) (i a b : V) :
    directedTriples f g i a b = directedTriples f g i b a := by
  unfold directedTriples symmetrizeTurns
  rw [turns_symm f g i, turns_symm f g a, turns_symm f g b]
  ring

omit [Fintype V] in
private theorem triples_centers (f g : V → V) (i a b : V) :
    directedTriples f g i a b = directedTriples f g a i b := by
  unfold directedTriples symmetrizeTurns
  rw [turns_symm f g b a i]
  ring

omit [Fintype V] in
private theorem triples_diag (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i) (i a : V) :
    directedTriples f g i a a = 0 := by
  unfold directedTriples symmetrizeTurns
  rw [turns_zero f g hd i a a (Or.inl rfl),
    turns_zero f g hd a i a (Or.inr (Or.inr rfl)),
    turns_zero f g hd a a i (Or.inr (Or.inl rfl))]
  norm_num

private theorem triples_degree (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (hdegree : ∀ v,
      (univ.filter fun i => f i = v).card +
        (univ.filter fun i => g i = v).card = 2) (v : V) :
    ∑ a, used (directedTriples f g) v a = 2 := by
  unfold used directedTriples symmetrizeTurns
  simp only [sum_add_distrib, ← sum_div]
  have hrow := turns_row f g hd v
  have hfirst := endpoint_total f g hd hdegree v
  have hsecond : (∑ a, ∑ b, directedTurns f g b a v) = 2 := by
    calc
      (∑ a, ∑ b, directedTurns f g b a v) =
          ∑ b, ∑ a, directedTurns f g b v a := by
            rw [sum_comm]
            exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
              turns_symm f g b a v
      _ = 2 := endpoint_total f g hd hdegree v
  rw [hrow, hfirst, hsecond]
  norm_num

private def internalRows (f g : V → V) (A : Finset V) : Finset V :=
  A.filter fun i => f i ∈ A ∧ g i ∈ A

private theorem two_exit_rows (f g : V → V)
    (hexpand : ∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
      ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r))
    (A : Finset V) (hA : 2 ≤ A.card) (hproper : A ≠ univ) :
    (internalRows f g A).card + 2 ≤ A.card := by
  have hne : A.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) hA)
  obtain ⟨r, hrA⟩ := hne
  have erased_strict (v : V) (hv : v ∈ A) : A.erase v ⊂ univ.erase v := by
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro x hx
      simp only [mem_erase] at hx ⊢
      exact ⟨hx.1, mem_univ x⟩
    · intro heq
      apply hproper
      ext x
      by_cases hxv : x = v
      · subst x
        simp [hv]
      · have hx : x ∈ A.erase v ↔ x ∈ univ.erase v := by rw [heq]
        simpa [hxv] using hx
  have herase_nonempty (v : V) (hv : v ∈ A) : (A.erase v).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have hc : A.card = 1 := by
      rw [← card_erase_add_one hv, he]
      simp
    omega
  obtain ⟨i, hiS, hiout⟩ := hexpand r (A.erase r)
    (herase_nonempty r hrA) (erased_strict r hrA)
  have hiA : i ∈ A := (mem_erase.mp hiS).2
  have hir : i ≠ r := (mem_erase.mp hiS).1
  have hiExit : f i ∉ A ∨ g i ∉ A := by
    rcases hiout with ⟨hfS, hfr⟩ | ⟨hgS, hgr⟩
    · left
      intro hfA
      exact hfS (mem_erase.mpr ⟨hfr, hfA⟩)
    · right
      intro hgA
      exact hgS (mem_erase.mpr ⟨hgr, hgA⟩)
  obtain ⟨j, hjS, hjout⟩ := hexpand i (A.erase i)
    (herase_nonempty i hiA) (erased_strict i hiA)
  have hjA : j ∈ A := (mem_erase.mp hjS).2
  have hji : j ≠ i := (mem_erase.mp hjS).1
  have hjExit : f j ∉ A ∨ g j ∉ A := by
    rcases hjout with ⟨hfS, hfi⟩ | ⟨hgS, hgi⟩
    · left
      intro hfA
      exact hfS (mem_erase.mpr ⟨hfi, hfA⟩)
    · right
      intro hgA
      exact hgS (mem_erase.mpr ⟨hgi, hgA⟩)
  have hiNot : i ∉ internalRows f g A := by
    intro hi
    obtain ⟨_, hf, hg⟩ := mem_filter.mp hi
    exact hiExit.elim (fun h => h hf) (fun h => h hg)
  have hjNot : j ∉ internalRows f g A := by
    intro hj
    obtain ⟨_, hf, hg⟩ := mem_filter.mp hj
    exact hjExit.elim (fun h => h hf) (fun h => h hg)
  have hsub : internalRows f g A ⊆ (A.erase i).erase j := by
    intro x hx
    simp only [mem_erase]
    exact ⟨fun h => hjNot (h ▸ hx), fun h => hiNot (h ▸ hx),
      (mem_filter.mp hx).1⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hji, hjA⟩), card_erase_of_mem hiA] at hcard
  omega

omit [Fintype V] in
private theorem turns_mass (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i) (A : Finset V) :
    tripleMass (directedTurns f g) A = 2 * ((internalRows f g A).card : ℝ) := by
  have hterm (i : V) : (∑ a ∈ A, ∑ b ∈ A, directedTurns f g i a b) =
      if f i ∈ A ∧ g i ∈ A then 2 else 0 := by
    have hfg := (hd i).2.2
    have hpoint (a b : V) : directedTurns f g i a b =
        (if a = f i ∧ b = g i then 1 else 0) +
          if a = g i ∧ b = f i then 1 else 0 := by
      by_cases hp : a = f i ∧ b = g i
      · have hn : ¬(a = g i ∧ b = f i) := by
          rintro ⟨ha, _⟩
          exact hfg (hp.1.symm.trans ha)
        simp [directedTurns, hp, hn, hfg, Ne.symm hfg]
      · by_cases hq : a = g i ∧ b = f i
        · simp [directedTurns, hp, hq, hfg, Ne.symm hfg]
        · simp [directedTurns, hp, hq]
    simp_rw [hpoint, sum_add_distrib]
    simp only [ite_and]
    by_cases hf : f i ∈ A <;> by_cases hg : g i ∈ A
    all_goals norm_num [hf, hg, hfg, Ne.symm hfg]
  unfold tripleMass
  simp_rw [hterm]
  rw [← sum_filter]
  simp [internalRows, mul_comm]

omit [Fintype V] in
private theorem triples_mass (f g : V → V) (A : Finset V) :
    tripleMass (directedTriples f g) A = tripleMass (directedTurns f g) A := by
  unfold directedTriples symmetrizeTurns tripleMass
  simp_rw [div_eq_mul_inv, add_mul]
  simp only [sum_add_distrib, ← sum_mul]
  have hswap : (∑ i ∈ A, ∑ a ∈ A, ∑ b ∈ A, directedTurns f g a i b) =
      ∑ i ∈ A, ∑ a ∈ A, ∑ b ∈ A, directedTurns f g i a b := by
    rw [sum_comm]
  have hcycle : (∑ i ∈ A, ∑ a ∈ A, ∑ b ∈ A, directedTurns f g b a i) =
      ∑ i ∈ A, ∑ a ∈ A, ∑ b ∈ A, directedTurns f g i a b := by
    calc
      (∑ i ∈ A, ∑ a ∈ A, ∑ b ∈ A, directedTurns f g b a i) =
          ∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ A, directedTurns f g b a i := by
            rw [sum_comm]
            apply sum_congr rfl
            intro a _
            rw [sum_comm]
      _ = ∑ i ∈ A, ∑ a ∈ A, ∑ b ∈ A, directedTurns f g i a b := by
        rw [sum_comm]
  rw [hswap, hcycle]
  ring

/-- Directed triples with two endpoint occurrences satisfy all triple constraints. -/
theorem directed_triples_weights (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (hdegree : ∀ v,
      (univ.filter fun i => f i = v).card +
        (univ.filter fun i => g i = v).card = 2)
    (hexpand : ∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
      ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r)) :
    TripleWeights (directedTriples f g) := by
  refine ⟨triples_nonneg f g, triples_arms f g, triples_centers f g,
    triples_diag f g hd, triples_degree f g hd hdegree, ?_⟩
  intro A hA hproper
  rw [triples_mass, turns_mass f g hd]
  have hrows := two_exit_rows f g hexpand A hA hproper
  have hrows' : ((internalRows f g A).card : ℝ) + 2 ≤ A.card := by
    exact_mod_cast hrows
  linarith

private def triplePerimeter (c : V → V → ℝ) (i a b : V) : ℝ :=
  c i a + c i b + c a b

omit [Fintype V] [DecidableEq V] in
private theorem perimeter_swap (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) (i a b : V) :
    triplePerimeter c i a b = triplePerimeter c a i b := by
  unfold triplePerimeter
  rw [hc i a]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem perimeter_cycle (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) (i a b : V) :
    triplePerimeter c i a b = triplePerimeter c b a i := by
  unfold triplePerimeter
  rw [hc i b, hc a b, hc i a]
  ring

private theorem triples_payment (f g : V → V) (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a) :
    payment (directedTriples f g) (triplePerimeter c) =
      payment (directedTurns f g) (triplePerimeter c) := by
  have hswap :
      (∑ i, ∑ a, ∑ b, triplePerimeter c i a b * directedTurns f g a i b) =
        payment (directedTurns f g) (triplePerimeter c) := by
    unfold payment
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [perimeter_swap c hc]
  have hcycle :
      (∑ i, ∑ a, ∑ b, triplePerimeter c i a b * directedTurns f g b a i) =
        payment (directedTurns f g) (triplePerimeter c) := by
    unfold payment
    calc
      (∑ i, ∑ a, ∑ b, triplePerimeter c i a b * directedTurns f g b a i) =
          ∑ a, ∑ b, ∑ i, triplePerimeter c i a b * directedTurns f g b a i := by
            rw [sum_comm]
            apply sum_congr rfl
            intro a _
            rw [sum_comm]
      _ = ∑ b, ∑ a, ∑ i, triplePerimeter c i a b * directedTurns f g b a i := by
        rw [sum_comm]
      _ = ∑ b, ∑ a, ∑ i, triplePerimeter c b a i * directedTurns f g b a i := by
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro i _
        rw [perimeter_cycle c hc]
      _ = ∑ i, ∑ a, ∑ b, triplePerimeter c i a b * directedTurns f g i a b := by
        rfl
  have hbase :
      (∑ i, ∑ a, ∑ b, triplePerimeter c i a b * directedTurns f g i a b) =
        payment (directedTurns f g) (triplePerimeter c) := rfl
  unfold payment directedTriples symmetrizeTurns
  have hexpand (i a b : V) :
      triplePerimeter c i a b *
          ((directedTurns f g i a b + directedTurns f g a i b +
            directedTurns f g b a i) / 3) =
        (triplePerimeter c i a b * directedTurns f g i a b +
          triplePerimeter c i a b * directedTurns f g a i b +
          triplePerimeter c i a b * directedTurns f g b a i) / 3 := by
    ring
  simp_rw [hexpand]
  simp only [sum_add_distrib, ← sum_div]
  rw [hswap, hcycle]
  rw [hbase]
  ring

private theorem turns_payment (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) :
    payment (directedTurns f g) (triplePerimeter c) =
      2 * ∑ i, triplePerimeter c i (f i) (g i) := by
  have hrow (i : V) :
      (∑ a, ∑ b, triplePerimeter c i a b * directedTurns f g i a b) =
        2 * triplePerimeter c i (f i) (g i) := by
    have hfg := (hd i).2.2
    have hpoint (a b : V) : directedTurns f g i a b =
        (if a = f i ∧ b = g i then 1 else 0) +
          if a = g i ∧ b = f i then 1 else 0 := by
      by_cases hp : a = f i ∧ b = g i
      · have hn : ¬(a = g i ∧ b = f i) := by
          rintro ⟨ha, _⟩
          exact hfg (hp.1.symm.trans ha)
        simp [directedTurns, hp, hn, hfg, Ne.symm hfg]
      · by_cases hq : a = g i ∧ b = f i
        · simp [directedTurns, hp, hq, hfg, Ne.symm hfg]
        · simp [directedTurns, hp, hq]
    simp_rw [hpoint, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
    simp only [ite_and]
    simp [hfg, Ne.symm hfg]
    unfold triplePerimeter
    rw [hc (g i) (f i)]
    ring
  unfold payment
  simp_rw [hrow]
  rw [← mul_sum]

/-- The objective is one third of the sum of the triple perimeters. -/
theorem directed_triples_objective (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (hdegree : ∀ v,
      (univ.filter fun i => f i = v).card +
        (univ.filter fun i => g i = v).card = 2)
    (hexpand : ∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
      ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r))
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) :
    objective c (used (directedTriples f g)) =
      (1 / 3 : ℝ) * ∑ i, (c i (f i) + c i (g i) + c (f i) (g i)) := by
  let hu := directed_triples_weights f g hd hdegree hexpand
  have hp := hu.triangle_payment c
  have hpay : payment (directedTriples f g) (triplePerimeter c) =
      2 * ∑ i, triplePerimeter c i (f i) (g i) := by
    rw [triples_payment f g c hc, turns_payment f g hd c hc]
  change payment (directedTriples f g) (triplePerimeter c) =
    6 * objective c (used (directedTriples f g)) at hp
  rw [hpay] at hp
  simp only [triplePerimeter] at hp
  linarith

#print axioms directed_triples_weights
#print axioms directed_triples_objective

end

end FractionalCuts
