import FiveGraph

/-!
# Three-connectivity on a ring with three shifts

Each left site connects to three adjacent right sites on a ring of size `n`.
If `5 ≤ n`, two disjoint, nonempty sets of sites with no rail between them
omit three or more sites.
-/

namespace CircuitSwitch

open Finset RailBridge
open scoped Classical

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

private lemma fin_two_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 2 % n = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
  omega

/-- A nonconstant Boolean map on `Fin n` changes value at two different positions. -/
private lemma two_changes {n : ℕ} [NeZero n] (f : Fin n → Bool) (h : ∃ x y, f x ≠ f y) :
    ∃ p q : Fin n, p ≠ q ∧ f p ≠ f (p + 1) ∧ f q ≠ f (q + 1) := by
  have hex : ∃ p : Fin n, f p ≠ f (p + 1) := by
    by_contra! he
    have hc : ∀ m : ℕ, f (m : Fin n) = f 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        simpa [Nat.cast_succ] using (he (m : Fin n)).symm.trans ih
    obtain ⟨x, y, hxy⟩ := h
    have hx : f x = f 0 := by simpa using hc x.val
    have hy : f y = f 0 := by simpa using hc y.val
    exact hxy (hx.trans hy.symm)
  obtain ⟨p, hp⟩ := hex
  obtain ⟨q, hpq, hq⟩ := permutation_changes (Equiv.addRight (1 : Fin n)) f (p := p) hp
  exact ⟨p, q, hpq, hp, hq⟩

/-- `RA ∪ RB` omits the two common neighbors of adjacent left sites in opposite sets. -/
private lemma pair_omits_right {n : ℕ} [NeZero n]
    {LA LB RA RB : Finset (Fin n)}
    (hAB : ∀ i, i ∈ LA → i ∉ RB ∧ i + 1 ∉ RB ∧ i + 2 ∉ RB)
    (hBA : ∀ i, i ∈ LB → i ∉ RA ∧ i + 1 ∉ RA ∧ i + 2 ∉ RA)
    {i : Fin n} (hdiff : (i ∈ LA ∧ i + 1 ∈ LB) ∨ (i ∈ LB ∧ i + 1 ∈ LA)) :
    i + 1 ∈ (RA ∪ RB)ᶜ ∧ i + 2 ∈ (RA ∪ RB)ᶜ := by
  have h2 : (i + 1) + 1 = i + 2 := by rw [add_assoc, one_add_one_eq_two]
  rcases hdiff with ⟨hi, hi1⟩ | ⟨hi, hi1⟩
  · refine ⟨mem_compl.mpr ?_, mem_compl.mpr ?_⟩
    · simp [(hBA (i + 1) hi1).1, (hAB i hi).2.1]
    · rw [mem_union, not_or]
      exact ⟨by rw [← h2]; exact (hBA (i + 1) hi1).2.1, (hAB i hi).2.2⟩
  · refine ⟨mem_compl.mpr ?_, mem_compl.mpr ?_⟩
    · simp [(hBA i hi).2.1, (hAB (i + 1) hi1).1]
    · rw [mem_union, not_or]
      exact ⟨(hBA i hi).2.2, by rw [← h2]; exact (hAB (i + 1) hi1).2.1⟩

/-- If `LA ∪ LB` omits at most one site, a site in `RA` gives a site in `LA`. -/
private lemma left_nonempty_of_le_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {LA LB RA : Finset (Fin n)}
    (hBA : ∀ i, i ∈ LB → i ∉ RA ∧ i + 1 ∉ RA ∧ i + 2 ∉ RA)
    (hA : LA.Nonempty ∨ RA.Nonempty)
    (hL : (LA ∪ LB)ᶜ.card ≤ 1) : LA.Nonempty := by
  rcases hA with hLA | ⟨j, hj⟩
  · exact hLA
  have hne : j ≠ j - 1 := by
    intro h
    have h1 : (1 : Fin n) = 0 := by
      have := congrArg (fun x => j - x) h
      simpa using this
    exact fin_one_ne_zero hn h1
  by_cases hjc : j ∈ LA ∪ LB
  · rcases mem_union.mp hjc with h1 | h2
    · exact ⟨j, h1⟩
    · exact False.elim ((hBA j h2).1 hj)
  · have hj1c : j - 1 ∈ LA ∪ LB := by
      by_contra hnot
      have hsub : ({j, j - 1} : Finset (Fin n)) ⊆ (LA ∪ LB)ᶜ := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_compl.mpr ‹_›
      have hcard : ({j, j - 1} : Finset (Fin n)).card = 2 := by simp [hne]
      have := card_le_card hsub
      omega
    rcases mem_union.mp hj1c with h1 | h2
    · exact ⟨j - 1, h1⟩
    · exact False.elim ((hBA (j - 1) h2).2.1 (by simpa using hj))

/-- If `LA ∪ LB` omits at most one site, the two sides omit three or more sites in total. -/
private lemma three_of_le_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {LA LB RA RB : Finset (Fin n)}
    (hdL : Disjoint LA LB)
    (hA : LA.Nonempty ∨ RA.Nonempty) (hB : LB.Nonempty ∨ RB.Nonempty)
    (hAB : ∀ i, i ∈ LA → i ∉ RB ∧ i + 1 ∉ RB ∧ i + 2 ∉ RB)
    (hBA : ∀ i, i ∈ LB → i ∉ RA ∧ i + 1 ∉ RA ∧ i + 2 ∉ RA)
    (hL : (LA ∪ LB)ᶜ.card ≤ 1) :
    3 ≤ (LA ∪ LB)ᶜ.card + (RA ∪ RB)ᶜ.card := by
  have hLA : LA.Nonempty := left_nonempty_of_le_one hn hBA hA hL
  have hLB : LB.Nonempty := by
    have hL' : (LB ∪ LA)ᶜ.card ≤ 1 := by simpa [union_comm] using hL
    exact left_nonempty_of_le_one hn hAB hB hL'
  have h1 : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn
  have h2 : (2 : Fin n) ≠ 0 := fin_two_ne_zero hn
  have hstep : ∀ x : Fin n, x + 1 ≠ x + 2 := by
    intro x h
    have h' : (x + 1) + 0 = (x + 1) + 1 := by
      simpa [add_assoc, one_add_one_eq_two] using h
    exact h1 (add_left_cancel h').symm
  by_contra hlt
  have hsum : (LA ∪ LB)ᶜ.card + (RA ∪ RB)ᶜ.card ≤ 2 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL with hL0 | hL1
  · have hcov : ∀ i : Fin n, i ∈ LA ∪ LB := by
      intro i
      by_contra hi
      have hpos : 0 < (LA ∪ LB)ᶜ.card := card_pos.mpr ⟨i, mem_compl.mpr hi⟩
      omega
    let f : Fin n → Bool := fun i => decide (i ∈ LA)
    obtain ⟨x, hx⟩ := hLA
    obtain ⟨y, hy⟩ := hLB
    have hxy : f x ≠ f y := by
      have hyA : y ∉ LA := disjoint_right.mp hdL hy
      simp [f, hx, hyA]
    obtain ⟨p, q, hpq, hp, hq⟩ := two_changes f ⟨x, y, hxy⟩
    have hpair : ∀ i : Fin n, f i ≠ f (i + 1) →
        i + 1 ∈ (RA ∪ RB)ᶜ ∧ i + 2 ∈ (RA ∪ RB)ᶜ := by
      intro i hi
      apply pair_omits_right hAB hBA
      by_cases hiA : i ∈ LA
      · left
        refine ⟨hiA, ?_⟩
        have hi1A : i + 1 ∉ LA := fun hA1 => hi (by simp [f, hiA, hA1])
        exact (mem_union.mp (hcov (i + 1))).resolve_left hi1A
      · right
        refine ⟨(mem_union.mp (hcov i)).resolve_left hiA, ?_⟩
        by_contra hi1A
        exact hi (by simp [f, hiA, hi1A])
    have ⟨hp1, hp2⟩ := hpair p hp
    have ⟨hq1, hq2⟩ := hpair q hq
    have h3 : 3 ≤ (RA ∪ RB)ᶜ.card := by
      by_cases hmem : q + 1 ∈ ({p + 1, p + 2} : Finset (Fin n))
      · have hq1eq : q + 1 = p + 2 := by
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h
          · exact False.elim (hpq (add_right_cancel h).symm)
          · exact h
        have hq2eq : q + 2 = p + 2 + 1 := by
          have : q + 2 = (q + 1) + 1 := by rw [add_assoc, one_add_one_eq_two]
          rw [this, hq1eq]
        have hq2not1 : q + 2 ≠ p + 1 := by
          rw [hq2eq]
          intro h
          have h' : (p + 1) + 2 = (p + 1) + 0 := by
            simpa [add_assoc, one_add_one_eq_two] using h
          exact h2 (add_left_cancel h')
        have hq2not2 : q + 2 ≠ p + 2 := by
          rw [hq2eq]
          intro h
          have h' : (p + 2) + 1 = (p + 2) + 0 := by simpa using h
          exact h1 (add_left_cancel h')
        have hsub : ({q + 2, p + 1, p + 2} : Finset (Fin n)) ⊆ (RA ∪ RB)ᶜ := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hcard : ({q + 2, p + 1, p + 2} : Finset (Fin n)).card = 3 := by
          simp [hq2not1, hq2not2, hstep p]
        exact hcard ▸ card_le_card hsub
      · have hsub : ({q + 1, p + 1, p + 2} : Finset (Fin n)) ⊆ (RA ∪ RB)ᶜ := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hcard : ({q + 1, p + 1, p + 2} : Finset (Fin n)).card = 3 := by
          simp only [mem_insert, mem_singleton, not_or] at hmem
          simp [hmem.1, hmem.2, hstep p]
        exact hcard ▸ card_le_card hsub
    omega
  · obtain ⟨g, hg⟩ := card_eq_one.mp hL1
    have hmem_of_ne : ∀ i : Fin n, i ≠ g → i ∈ LA ∪ LB := by
      intro i hi
      by_contra hnot
      have : i ∈ ({g} : Finset (Fin n)) := hg ▸ mem_compl.mpr hnot
      exact hi (mem_singleton.mp this)
    have hne_of_mem : ∀ i : Fin n, i ∈ LA ∪ LB → i ≠ g := by
      intro i hi heq
      subst heq
      have : i ∈ (LA ∪ LB)ᶜ := hg.symm ▸ mem_singleton_self i
      exact mem_compl.mp this hi
    let f : Fin n → Bool := fun i => if i = g then decide (g - 1 ∈ LA) else decide (i ∈ LA)
    obtain ⟨x, hx⟩ := hLA
    obtain ⟨y, hy⟩ := hLB
    have hxy : f x ≠ f y := by
      have hxg : x ≠ g := hne_of_mem x (mem_union_left _ hx)
      have hyg : y ≠ g := hne_of_mem y (mem_union_right _ hy)
      have hyA : y ∉ LA := disjoint_right.mp hdL hy
      simp [f, hxg, hyg, hx, hyA]
    obtain ⟨p, q, hpq, hp, hq⟩ := two_changes f ⟨x, y, hxy⟩
    have hnotg1 : ∀ i : Fin n, f i ≠ f (i + 1) → i + 1 ≠ g := by
      intro i hi heq
      have hig : i = g - 1 := eq_sub_of_add_eq heq
      have hgm1 : g - 1 ≠ g := by
        intro h
        have h' : (g - 1) + 0 = (g - 1) + 1 := by simpa [sub_add_cancel] using h
        exact h1 (add_left_cancel h').symm
      rw [heq, hig] at hi
      exact hi (by simp [f, hgm1])
    obtain ⟨i, hi, hig⟩ : ∃ i : Fin n, f i ≠ f (i + 1) ∧ i ≠ g := by
      by_cases hpg : p = g
      · exact ⟨q, hq, fun h => hpq (hpg.trans h.symm)⟩
      · exact ⟨p, hp, hpg⟩
    have hi1g : i + 1 ≠ g := hnotg1 i hi
    have hdiff : (i ∈ LA ∧ i + 1 ∈ LB) ∨ (i ∈ LB ∧ i + 1 ∈ LA) := by
      by_cases hiA : i ∈ LA
      · left
        refine ⟨hiA, ?_⟩
        have hi1A : i + 1 ∉ LA := fun hA1 => hi (by simp [f, hig, hi1g, hiA, hA1])
        exact (mem_union.mp (hmem_of_ne (i + 1) hi1g)).resolve_left hi1A
      · right
        refine ⟨(mem_union.mp (hmem_of_ne i hig)).resolve_left hiA, ?_⟩
        by_cases hi1A : i + 1 ∈ LA
        · exact hi1A
        · exact False.elim (hi (by simp [f, hig, hi1g, hiA, hi1A]))
    have ⟨hi1, hi2⟩ := pair_omits_right hAB hBA hdiff
    have hsub : ({i + 1, i + 2} : Finset (Fin n)) ⊆ (RA ∪ RB)ᶜ := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : ({i + 1, i + 2} : Finset (Fin n)).card = 2 := by simp [hstep i]
    have h2R : 2 ≤ (RA ∪ RB)ᶜ.card := hcard ▸ card_le_card hsub
    omega

variable {n : ℕ} [NeZero n] {E : Type} {s : E × Bool → Bool × Fin n} {M : Finset E}

/-- Three consecutive shifts give a 3-vertex-connected graph after removal of the matching. -/
theorem ring_three_connected (hn : 5 ≤ n) (a : Fin n)
    (hr : ∀ (i : Fin n) (k : Fin 3), ∃ e ∉ M,
      s (e,false) = (false,i) ∧ s (e,true) = (true, i + a + (k.val : Fin n))) :
    After s M := by
  intro A B hA hB hdisj hno
  let LA : Finset (Fin n) := univ.filter fun i => (false, i) ∈ A
  let LB : Finset (Fin n) := univ.filter fun i => (false, i) ∈ B
  let RA : Finset (Fin n) := univ.filter fun j => (true, j + a) ∈ A
  let RB : Finset (Fin n) := univ.filter fun j => (true, j + a) ∈ B
  have hcard : (LA ∪ LB)ᶜ.card + (RA ∪ RB)ᶜ.card = (A ∪ B)ᶜ.card := by
    let eL : Fin n ↪ Bool × Fin n := ⟨fun i => (false, i), fun _ _ h => by simpa using h⟩
    let eR : Fin n ↪ Bool × Fin n :=
      ⟨fun j => (true, j + a), fun _ _ h => by simpa using h⟩
    have hdisjLR : Disjoint ((LA ∪ LB)ᶜ.map eL) ((RA ∪ RB)ᶜ.map eR) := by
      rw [disjoint_left]
      intro x hxL hxR
      rcases mem_map.mp hxL with ⟨i, _, rfl⟩
      rcases mem_map.mp hxR with ⟨j, _, hj⟩
      simp [eL, eR] at hj
    have hunion : (LA ∪ LB)ᶜ.map eL ∪ (RA ∪ RB)ᶜ.map eR = (A ∪ B)ᶜ := by
      ext ⟨b, j⟩
      cases b
      · simp [eL, eR, LA, LB]
      · simp only [mem_union, mem_map, mem_compl, mem_filter, mem_univ, true_and, eL, eR,
          Function.Embedding.coeFn_mk, Prod.mk.injEq, Bool.false_eq_true, false_and, and_false,
          exists_false, false_or, true_and, RA, RB]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hj
          exact ⟨j - a, by simpa [sub_add_cancel] using hj, sub_add_cancel j a⟩
    rw [← hunion, card_union_of_disjoint hdisjLR, card_map, card_map]
  rw [← hcard]
  have hdL : Disjoint LA LB := by
    rw [disjoint_left]
    intro i hiA hiB
    exact disjoint_left.mp hdisj (mem_filter.mp hiA).2 (mem_filter.mp hiB).2
  have hdR : Disjoint RA RB := by
    rw [disjoint_left]
    intro j hjA hjB
    exact disjoint_left.mp hdisj (mem_filter.mp hjA).2 (mem_filter.mp hjB).2
  have hA' : LA.Nonempty ∨ RA.Nonempty := by
    obtain ⟨⟨b, i⟩, hi⟩ := hA
    cases b
    · exact Or.inl ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    · exact Or.inr ⟨i - a, mem_filter.mpr ⟨mem_univ _, by simpa [sub_add_cancel] using hi⟩⟩
  have hB' : LB.Nonempty ∨ RB.Nonempty := by
    obtain ⟨⟨b, i⟩, hi⟩ := hB
    cases b
    · exact Or.inl ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    · exact Or.inr ⟨i - a, mem_filter.mpr ⟨mem_univ _, by simpa [sub_add_cancel] using hi⟩⟩
  have hABk : ∀ (i : Fin n) (k : Fin 3), i ∈ LA → i + (k.val : Fin n) ∉ RB := by
    intro i k hiL hiR
    obtain ⟨e,he,hu,hv⟩ := hr i k
    have hiA : (false, i) ∈ A := (mem_filter.mp hiL).2
    have hiB : (true, i + a + (k.val : Fin n)) ∈ B := by
      simpa [add_right_comm] using (mem_filter.mp hiR).2
    exact hno e he false (by simpa [hu] using hiA) (by simpa [hv] using hiB)
  have hBAk : ∀ (i : Fin n) (k : Fin 3), i ∈ LB → i + (k.val : Fin n) ∉ RA := by
    intro i k hiL hiR
    obtain ⟨e,he,hu,hv⟩ := hr i k
    have hiB : (false, i) ∈ B := (mem_filter.mp hiL).2
    have hiA : (true, i + a + (k.val : Fin n)) ∈ A := by
      simpa [add_right_comm] using (mem_filter.mp hiR).2
    exact hno e he true (by simpa [hv] using hiA) (by simpa [hu] using hiB)
  have hAB : ∀ i, i ∈ LA → i ∉ RB ∧ i + 1 ∉ RB ∧ i + 2 ∉ RB := by
    intro i hi
    refine ⟨?_, ?_, ?_⟩
    · simpa using hABk i 0 hi
    · simpa using hABk i 1 hi
    · simpa using hABk i 2 hi
  have hBA : ∀ i, i ∈ LB → i ∉ RA ∧ i + 1 ∉ RA ∧ i + 2 ∉ RA := by
    intro i hi
    refine ⟨?_, ?_, ?_⟩
    · simpa using hBAk i 0 hi
    · simpa using hBAk i 1 hi
    · simpa using hBAk i 2 hi
  by_cases hL : (LA ∪ LB)ᶜ.card ≤ 1
  · exact three_of_le_one (by omega) hdL hA' hB' hAB hBA hL
  · by_cases hR : (RA ∪ RB)ᶜ.card ≤ 1
    · let RA' : Finset (Fin n) := univ.filter fun i => i + 2 ∈ RA
      let RB' : Finset (Fin n) := univ.filter fun i => i + 2 ∈ RB
      let e2 : Fin n ↪ Fin n := (Equiv.addRight (2 : Fin n)).toEmbedding
      have hmap : (RA' ∪ RB')ᶜ.map e2 = (RA ∪ RB)ᶜ := by
        ext j
        simp only [mem_map, mem_compl, mem_union, mem_filter, mem_univ, true_and, e2,
          Equiv.toEmbedding_apply, Equiv.coe_addRight, RA', RB']
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hj
          exact ⟨j - 2, by simpa [sub_add_cancel] using hj, sub_add_cancel j 2⟩
      have hRcard : (RA' ∪ RB')ᶜ.card = (RA ∪ RB)ᶜ.card := by
        rw [← hmap, card_map]
      have hdR' : Disjoint RA' RB' := by
        rw [disjoint_left]
        intro i hiA hiB
        exact disjoint_left.mp hdR (mem_filter.mp hiA).2 (mem_filter.mp hiB).2
      have hA'' : RA'.Nonempty ∨ LA.Nonempty := by
        rcases hA' with h1 | ⟨j, hj⟩
        · exact Or.inr h1
        · exact Or.inl ⟨j - 2, mem_filter.mpr ⟨mem_univ _, by simpa [sub_add_cancel] using hj⟩⟩
      have hB'' : RB'.Nonempty ∨ LB.Nonempty := by
        rcases hB' with h1 | ⟨j, hj⟩
        · exact Or.inr h1
        · exact Or.inl ⟨j - 2, mem_filter.mpr ⟨mem_univ _, by simpa [sub_add_cancel] using hj⟩⟩
      have hAB' : ∀ i, i ∈ RA' → i ∉ LB ∧ i + 1 ∉ LB ∧ i + 2 ∉ LB := by
        intro i hi
        have hiR : i + 2 ∈ RA := (mem_filter.mp hi).2
        refine ⟨fun h => (hBA i h).2.2 hiR, fun h => ?_, fun h => (hBA (i + 2) h).1 hiR⟩
        exact (hBA (i + 1) h).2.1 (by simpa [add_assoc, one_add_one_eq_two] using hiR)
      have hBA' : ∀ i, i ∈ RB' → i ∉ LA ∧ i + 1 ∉ LA ∧ i + 2 ∉ LA := by
        intro i hi
        have hiR : i + 2 ∈ RB := (mem_filter.mp hi).2
        refine ⟨fun h => (hAB i h).2.2 hiR, fun h => ?_, fun h => (hAB (i + 2) h).1 hiR⟩
        exact (hAB (i + 1) h).2.1 (by simpa [add_assoc, one_add_one_eq_two] using hiR)
      have h3 := three_of_le_one (by omega) hdR' hA'' hB'' hAB' hBA' (hRcard.symm ▸ hR)
      omega
    · omega

#print axioms ring_three_connected

end CircuitSwitch
