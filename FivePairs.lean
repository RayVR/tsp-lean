import StrictBundles

/-!
# Second disjoint tight pair on five ordered blocks

Five ordered blocks divide the vertex set `Σ i : Fin 5, W i`.
A subtour feasible point has tight suffix cuts on each block and one tight pair `{i, j}`.
The complement of `{i, j}` has three blocks with cut weight `2` on each block.
The cut weight of their union is also `2`.

Thus the three inter-block masses in the complement add to `2`.
If no pair in the complement is tight, then each of the three masses is in `(0, 1)`.
If the point is half-integral, then the complement contains a second disjoint tight pair `{k, l}`.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

section BlockTripleHelpers

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (W i)] in
/-- Show that `bundleMass` is symmetric when edge weights are symmetric. -/
lemma bundleMass_symm
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hsym : ∀ u v, x u v = x v u) (i j : I) :
    bundleMass x i j = bundleMass x j i := by
  unfold bundleMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hsym ⟨i, u⟩ ⟨j, v⟩

/-- Show the sum of singleton block cuts from the union cut and the internal block masses. -/
lemma sum_cutWeight_armUnion_singleton
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (S : Finset I) :
    ∑ r ∈ S, FractionalCuts.cutWeight x (armUnion W {r}) =
      FractionalCuts.cutWeight x (armUnion W S) +
        ∑ r ∈ S, ∑ s ∈ S.erase r, bundleMass x r s := by
  have hterm : ∀ r ∈ S,
      FractionalCuts.cutWeight x (armUnion W {r}) =
        (∑ s ∈ Sᶜ, bundleMass x r s) + ∑ s ∈ S.erase r, bundleMass x r s := by
    intro r hr
    rw [cutWeight_armUnion_singleton_eq_sum]
    have hdisj : Disjoint Sᶜ (S.erase r) :=
      Finset.disjoint_left.mpr fun s hs hser =>
        (Finset.mem_compl.mp hs) (Finset.mem_of_mem_erase hser)
    have hunion : Sᶜ ∪ S.erase r = Finset.univ.erase r := by
      ext s
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hs : s ∈ S
      · simp [hs]
      · constructor
        · rintro (h | ⟨hne, _⟩)
          · intro hsr
            exact h (hsr ▸ hr)
          · exact hne
        · intro _
          exact Or.inl hs
    rw [← hunion, Finset.sum_union hdisj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  unfold armUnion
  exact (cutWeight_block_set x S).symm

/-- Calculate the cut weight of three blocks from the three cuts and the three masses between them. -/
lemma cutWeight_armUnion_triple
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hsym : ∀ u v, x u v = x v u)
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    FractionalCuts.cutWeight x (armUnion W ({a, b, c} : Finset I)) +
        2 * (bundleMass x a b + bundleMass x a c + bundleMass x b c) =
      FractionalCuts.cutWeight x (armUnion W {a}) +
        FractionalCuts.cutWeight x (armUnion W {b}) +
        FractionalCuts.cutWeight x (armUnion W {c}) := by
  have hsum := sum_cutWeight_armUnion_singleton (W := W) x ({a, b, c} : Finset I)
  have ha_not : a ∉ ({b, c} : Finset I) := by simp [hab, hac]
  have hb_not : b ∉ ({c} : Finset I) := by simp [hbc]
  have herase_a : ({a, b, c} : Finset I).erase a = {b, c} :=
    Finset.erase_insert ha_not
  have herase_b : ({a, b, c} : Finset I).erase b = {a, c} := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsb, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hsb
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hab, Or.inl rfl⟩
      · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
  have herase_c : ({a, b, c} : Finset I).erase c = {a, b} := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsc, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hsc
    · rintro (rfl | rfl)
      · exact ⟨hac, Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
  have hlhs :
      (∑ r ∈ ({a, b, c} : Finset I), FractionalCuts.cutWeight x (armUnion W {r})) =
        FractionalCuts.cutWeight x (armUnion W {a}) +
          FractionalCuts.cutWeight x (armUnion W {b}) +
          FractionalCuts.cutWeight x (armUnion W {c}) := by
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
    ring
  have hinternal :
      (∑ r ∈ ({a, b, c} : Finset I),
          ∑ s ∈ ({a, b, c} : Finset I).erase r, bundleMass x r s) =
        2 * (bundleMass x a b + bundleMass x a c + bundleMass x b c) := by
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
    rw [herase_a, herase_b, herase_c]
    rw [Finset.sum_pair hbc, Finset.sum_pair hac, Finset.sum_pair hab]
    rw [bundleMass_symm hsym b a, bundleMass_symm hsym c a, bundleMass_symm hsym c b]
    ring
  rw [hlhs, hinternal] at hsum
  linarith

end BlockTripleHelpers

section FivePairs

variable {W : Fin 5 → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]

/-- Show that the complement of two different indices in `Fin 5` has three different elements. -/
private lemma exists_compl_triple_fin5 {i j : Fin 5} (hij : i ≠ j) :
    ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({i, j} : Finset (Fin 5))ᶜ = {a, b, c} := by
  have hcard : ({i, j} : Finset (Fin 5))ᶜ.card = 3 := by
    have hpair : ({i, j} : Finset (Fin 5)).card = 2 := Finset.card_pair hij
    have htot := Finset.card_add_card_compl ({i, j} : Finset (Fin 5))
    rw [Fintype.card_fin] at htot
    omega
  exact Finset.card_eq_three.mp hcard

/-- Show that the union of two blocks in `Fin 5` is nonempty. -/
private lemma armUnion_pair_nonempty (k l : Fin 5) :
    (armUnion W ({k, l} : Finset (Fin 5))).Nonempty := by
  refine ⟨⟨k, ⊤⟩, ?_⟩
  rw [armUnion_pair]
  exact Finset.mem_union_left _ (by simp [armUnion])

/-- Show that the union of two blocks in `Fin 5` is not the full vertex set. -/
private lemma armUnion_pair_ne_univ (k l : Fin 5) :
    armUnion W ({k, l} : Finset (Fin 5)) ≠ Finset.univ := by
  have hcard_le : ({k, l} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
  have htot := Finset.card_add_card_compl ({k, l} : Finset (Fin 5))
  rw [Fintype.card_fin] at htot
  have hcompl_pos : 0 < ({k, l} : Finset (Fin 5))ᶜ.card := by omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcompl_pos
  have hm_not : m ∉ ({k, l} : Finset (Fin 5)) := Finset.mem_compl.mp hm
  intro hall
  have hmem : (⟨m, ⊤⟩ : Σ r : Fin 5, W r) ∈ armUnion W ({k, l} : Finset (Fin 5)) := by
    rw [hall]
    exact Finset.mem_univ _
  exact hm_not (Finset.mem_filter.mp hmem).2

/-- Show that a non-tight pair has inter-block mass less than `1`. -/
lemma bundleMass_lt_one_of_pair_ne_two
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ r (w : W r), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W r => w ≤ t).image (Sigma.mk r : W r → Σ m, W m)) = 2)
    {k l : Fin 5} (hkl : k ≠ l)
    (hne : FractionalCuts.cutWeight x (armUnion W {k, l}) ≠ 2) :
    bundleMass x k l < 1 := by
  have hcut_ge : 2 ≤ FractionalCuts.cutWeight x (armUnion W {k, l}) :=
    hx.subtour (armUnion W {k, l}) (armUnion_pair_nonempty k l) (armUnion_pair_ne_univ k l)
  have hcut_gt : 2 < FractionalCuts.cutWeight x (armUnion W {k, l}) :=
    lt_of_le_of_ne hcut_ge hne.symm
  have hcut_k : FractionalCuts.cutWeight x (armUnion W {k}) = 2 :=
    cutWeight_armUnion_singleton k (ht k)
  have hcut_l : FractionalCuts.cutWeight x (armUnion W {l}) = 2 :=
    cutWeight_armUnion_singleton l (ht l)
  have heq := cutWeight_armUnion_pair hx.symm hkl
  rw [hcut_k, hcut_l] at heq
  linarith

/-- Show that the three inter-block masses in the complement of a tight pair add to `2`. -/
theorem compl_triple_bundleMass_sum_eq_two
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ r (w : W r), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W r => w ≤ t).image (Sigma.mk r : W r → Σ m, W m)) = 2)
    {i j : Fin 5}
    (hpair : FractionalCuts.cutWeight x (armUnion W {i, j}) = 2)
    {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcompl : ({i, j} : Finset (Fin 5))ᶜ = {a, b, c}) :
    bundleMass x a b + bundleMass x a c + bundleMass x b c = 2 := by
  have hcut_T : FractionalCuts.cutWeight x (armUnion W ({a, b, c} : Finset (Fin 5))) = 2 := by
    rw [← hcompl, ← armUnion_compl, FractionalCuts.cutWeight_compl hx.symm]
    exact hpair
  have hcut_a : FractionalCuts.cutWeight x (armUnion W {a}) = 2 :=
    cutWeight_armUnion_singleton a (ht a)
  have hcut_b : FractionalCuts.cutWeight x (armUnion W {b}) = 2 :=
    cutWeight_armUnion_singleton b (ht b)
  have hcut_c : FractionalCuts.cutWeight x (armUnion W {c}) = 2 :=
    cutWeight_armUnion_singleton c (ht c)
  have htriple := cutWeight_armUnion_triple (W := W) hx.symm hab hac hbc
  rw [hcut_T, hcut_a, hcut_b, hcut_c] at htriple
  linarith

/-- If no second disjoint pair is tight, then each mass in the complement is in `(0, 1)`.
The three masses in the complement also add to `2`. -/
theorem compl_masses_in_open_unit_of_no_second_pair
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ r (w : W r), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W r => w ≤ t).image (Sigma.mk r : W r → Σ m, W m)) = 2)
    {i j : Fin 5} (hij : i ≠ j)
    (hpair : FractionalCuts.cutWeight x (armUnion W {i, j}) = 2)
    (hno : ¬ ∃ k l : Fin 5, k ≠ l ∧
      k ∉ ({i, j} : Finset (Fin 5)) ∧ l ∉ ({i, j} : Finset (Fin 5)) ∧
      FractionalCuts.cutWeight x (armUnion W {k, l}) = 2) :
    (∀ k l : Fin 5, k ≠ l →
      k ∉ ({i, j} : Finset (Fin 5)) → l ∉ ({i, j} : Finset (Fin 5)) →
      0 < bundleMass x k l ∧ bundleMass x k l < 1) ∧
    ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ({i, j} : Finset (Fin 5))ᶜ = {a, b, c} ∧
      bundleMass x a b + bundleMass x a c + bundleMass x b c = 2 := by
  obtain ⟨a, b, c, hab, hac, hbc, hcompl⟩ := exists_compl_triple_fin5 hij
  have hsum : bundleMass x a b + bundleMass x a c + bundleMass x b c = 2 :=
    compl_triple_bundleMass_sum_eq_two hx ht hpair hab hac hbc hcompl
  have ha : a ∉ ({i, j} : Finset (Fin 5)) := by
    have hmem : a ∈ ({i, j} : Finset (Fin 5))ᶜ := by rw [hcompl]; simp
    exact Finset.mem_compl.mp hmem
  have hb : b ∉ ({i, j} : Finset (Fin 5)) := by
    have hmem : b ∈ ({i, j} : Finset (Fin 5))ᶜ := by rw [hcompl]; simp
    exact Finset.mem_compl.mp hmem
  have hc : c ∉ ({i, j} : Finset (Fin 5)) := by
    have hmem : c ∈ ({i, j} : Finset (Fin 5))ᶜ := by rw [hcompl]; simp
    exact Finset.mem_compl.mp hmem
  have hlt_all : ∀ k l : Fin 5, k ≠ l →
      k ∉ ({i, j} : Finset (Fin 5)) → l ∉ ({i, j} : Finset (Fin 5)) →
      bundleMass x k l < 1 := by
    intro k l hkl hk hl
    have hne : FractionalCuts.cutWeight x (armUnion W {k, l}) ≠ 2 := fun hcut =>
      hno ⟨k, l, hkl, hk, hl, hcut⟩
    exact bundleMass_lt_one_of_pair_ne_two hx ht hkl hne
  have hab_lt : bundleMass x a b < 1 := hlt_all a b hab ha hb
  have hac_lt : bundleMass x a c < 1 := hlt_all a c hac ha hc
  have hbc_lt : bundleMass x b c < 1 := hlt_all b c hbc hb hc
  have hab_pos : 0 < bundleMass x a b := by linarith
  have hac_pos : 0 < bundleMass x a c := by linarith
  have hbc_pos : 0 < bundleMass x b c := by linarith
  refine ⟨?_, a, b, c, hab, hac, hbc, hcompl, hsum⟩
  intro k l hkl hk hl
  refine ⟨?_, hlt_all k l hkl hk hl⟩
  have hk_mem : k ∈ ({a, b, c} : Finset (Fin 5)) := by
    rw [← hcompl]
    exact Finset.mem_compl.mpr hk
  have hl_mem : l ∈ ({a, b, c} : Finset (Fin 5)) := by
    rw [← hcompl]
    exact Finset.mem_compl.mpr hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem hl_mem
  rcases hk_mem with rfl | rfl | rfl <;> rcases hl_mem with rfl | rfl | rfl
  · exact absurd rfl hkl
  · exact hab_pos
  · exact hac_pos
  · rw [bundleMass_symm hx.symm]
    exact hab_pos
  · exact absurd rfl hkl
  · exact hbc_pos
  · rw [bundleMass_symm hx.symm]
    exact hac_pos
  · rw [bundleMass_symm hx.symm]
    exact hbc_pos
  · exact absurd rfl hkl

/-- A half-integral subtour point on five ordered blocks with one tight pair has a second
disjoint tight pair. -/
theorem exists_second_disjoint_tight_pair
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ r (w : W r), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W r => w ≤ t).image (Sigma.mk r : W r → Σ m, W m)) = 2)
    (hhalf : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    {i j : Fin 5} (hij : i ≠ j)
    (hpair : FractionalCuts.cutWeight x (armUnion W {i, j}) = 2) :
    ∃ k l : Fin 5, k ≠ l ∧
      k ∉ ({i, j} : Finset (Fin 5)) ∧ l ∉ ({i, j} : Finset (Fin 5)) ∧
      FractionalCuts.cutWeight x (armUnion W {k, l}) = 2 := by
  by_contra hno
  obtain ⟨hopen, a, b, c, hab, hac, hbc, hcompl, hsum⟩ :=
    compl_masses_in_open_unit_of_no_second_pair hx ht hij hpair hno
  have ha : a ∉ ({i, j} : Finset (Fin 5)) := by
    have hmem : a ∈ ({i, j} : Finset (Fin 5))ᶜ := by rw [hcompl]; simp
    exact Finset.mem_compl.mp hmem
  have hb : b ∉ ({i, j} : Finset (Fin 5)) := by
    have hmem : b ∈ ({i, j} : Finset (Fin 5))ᶜ := by rw [hcompl]; simp
    exact Finset.mem_compl.mp hmem
  have hc : c ∉ ({i, j} : Finset (Fin 5)) := by
    have hmem : c ∈ ({i, j} : Finset (Fin 5))ᶜ := by rw [hcompl]; simp
    exact Finset.mem_compl.mp hmem
  have hhalf_eq : ∀ p q : Fin 5, 0 < bundleMass x p q → bundleMass x p q < 1 →
      bundleMass x p q = 1 / 2 := by
    intro p q hpos hlt
    obtain ⟨n, hn⟩ := bundleMass_half_integral hhalf p q
    have hn_pos : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
    have hn_lt : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
    have hn1 : n = 1 := by omega
    subst hn1
    simp only [Nat.cast_one] at hn
    linarith
  have hab_eq : bundleMass x a b = 1 / 2 :=
    hhalf_eq a b (hopen a b hab ha hb).1 (hopen a b hab ha hb).2
  have hac_eq : bundleMass x a c = 1 / 2 :=
    hhalf_eq a c (hopen a c hac ha hc).1 (hopen a c hac ha hc).2
  have hbc_eq : bundleMass x b c = 1 / 2 :=
    hhalf_eq b c (hopen b c hbc hb hc).1 (hopen b c hbc hb hc).2
  linarith

end FivePairs

#print axioms compl_triple_bundleMass_sum_eq_two
#print axioms compl_masses_in_open_unit_of_no_second_pair
#print axioms exists_second_disjoint_tight_pair

end TightChain
