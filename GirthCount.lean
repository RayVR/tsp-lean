import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Chain

/-!
A small subset of a group with a girth bound has a small number of generator arcs.
Each nonempty reduced word of length `R` or less has a product that does not equal `1`.
Thus a nonempty subset `A` of size `R` or less has a maximum of `2 * A.card - 2` directed arcs.
-/

namespace GirthCount

/-- The colors that send `a` to an element of `A`. -/
private def outColors {G : Type*} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A : Finset G) (a : G) : Finset (Fin D) :=
  Finset.univ.filter fun i : Fin D => a * g i ∈ A

/-- The directed arcs of `g` that start and end in `A`. -/
private def incidences {G : Type*} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (A : Finset G) : Finset (G × Fin D) :=
  (A ×ˢ Finset.univ).filter fun z : G × Fin D => z.1 * g z.2 ∈ A

/-- The list of `k` colors from `c` that starts at index `m`. -/
private def colorWord {D : ℕ} (c : ℕ → Fin D) (m : ℕ) : ℕ → List (Fin D)
  | 0 => []
  | k + 1 => c m :: colorWord c (m + 1) k

private lemma colorWord_length {D : ℕ} (c : ℕ → Fin D) (m k : ℕ) :
    (colorWord c m k).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [colorWord, ih]

private lemma colorWord_ne_nil {D : ℕ} (c : ℕ → Fin D) (m k : ℕ) (hk : 0 < k) :
    colorWord c m k ≠ [] := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k => simp [colorWord]

private lemma colorWord_chain {D : ℕ} (c : ℕ → Fin D) (hc : ∀ n, c n ≠ c (n + 1)) (m k : ℕ) :
    (colorWord c m k).Chain' (· ≠ ·) := by
  induction k generalizing m with
  | zero => exact List.chain'_nil
  | succ k ih =>
    cases k with
    | zero => exact List.chain'_singleton (c m)
    | succ k =>
      change (c m :: c (m + 1) :: colorWord c (m + 2) k).Chain' (· ≠ ·)
      rw [List.chain'_cons]
      exact ⟨hc m, ih (m + 1)⟩

private lemma walk_prod {G : Type*} [Group G] {D : ℕ} (g : Fin D → G)
    (v : ℕ → G) (c : ℕ → Fin D) (hv : ∀ n, v (n + 1) = v n * g (c n)) (m k : ℕ) :
    v (m + k) = v m * ((colorWord c m k).map g).prod := by
  induction k generalizing m with
  | zero => simp [colorWord]
  | succ k ih =>
    have hstep : m + (k + 1) = (m + 1) + k := by omega
    rw [hstep, ih (m + 1), hv m, mul_assoc]
    simp [colorWord]

/-- Each nonempty subset `A` of size `R` or less has a vertex with a maximum of one color into `A`. -/
private lemma exists_low_degree {G : Type*} [Group G] [DecidableEq G] {D R : ℕ}
    (g : Fin D → G)
    (hfree : ∀ l : List (Fin D), l.Chain' (· ≠ ·) → l ≠ [] → l.length ≤ R →
      (l.map g).prod ≠ (1 : G))
    (A : Finset G) (hA : A.Nonempty) (hsize : A.card ≤ R) :
    ∃ a ∈ A, (outColors g A a).card ≤ 1 := by
  apply Decidable.byContradiction
  intro h
  have hdeg : ∀ a ∈ A, 2 ≤ (outColors g A a).card := by
    intro a ha
    have h1 : ¬ (outColors g A a).card ≤ 1 := fun hle => h ⟨a, ha, hle⟩
    omega
  obtain ⟨a0, ha0⟩ := hA
  have hne0 : (outColors g A a0).Nonempty :=
    Finset.card_pos.mp (by have := hdeg a0 ha0; omega)
  let c0 : Fin D := (outColors g A a0).min' hne0
  have hc0 : a0 * g c0 ∈ A := (Finset.mem_filter.mp (Finset.min'_mem _ hne0)).2
  have hne_erase : ∀ a ∈ A, ∀ prev : Fin D, ((outColors g A a).erase prev).Nonempty := by
    intro a ha prev
    apply Finset.card_pos.mp
    have hcard := hdeg a ha
    by_cases hm : prev ∈ outColors g A a
    · have he := Finset.card_erase_add_one hm
      omega
    · rw [Finset.erase_eq_of_not_mem hm]
      omega
  let step : { p : G × Fin D // p.1 ∈ A ∧ p.1 * g p.2 ∈ A } →
      { p : G × Fin D // p.1 ∈ A ∧ p.1 * g p.2 ∈ A } := fun p =>
    let a' := p.1.1 * g p.1.2
    have ha' : a' ∈ A := p.2.2
    let hne := hne_erase a' ha' p.1.2
    let c' := ((outColors g A a').erase p.1.2).min' hne
    have hc'mem : c' ∈ (outColors g A a').erase p.1.2 := Finset.min'_mem _ hne
    have hc'A : a' * g c' ∈ A :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hc'mem).2).2
    ⟨(a', c'), ha', hc'A⟩
  let walk : ℕ → { p : G × Fin D // p.1 ∈ A ∧ p.1 * g p.2 ∈ A } :=
    Nat.rec ⟨(a0, c0), ha0, hc0⟩ (fun _ prev => step prev)
  let v : ℕ → G := fun n => (walk n).1.1
  let c : ℕ → Fin D := fun n => (walk n).1.2
  have hv_mem : ∀ n, v n ∈ A := fun n => (walk n).2.1
  have hv_step : ∀ n, v (n + 1) = v n * g (c n) := fun _ => rfl
  have hc_ne : ∀ n, c n ≠ c (n + 1) := by
    intro n
    have hmem : c (n + 1) ∈ (outColors g A (v (n + 1))).erase (c n) :=
      Finset.min'_mem _ (hne_erase (v (n + 1)) (hv_mem (n + 1)) (c n))
    exact (Finset.mem_erase.mp hmem).1.symm
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (A.card + 1))), v i.1 ∈ A :=
    fun i _ => hv_mem i.1
  have hlt : A.card < (Finset.univ : Finset (Fin (A.card + 1))).card := by
    simp
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have contra : ∀ {m n : ℕ}, m < n → n ≤ A.card → v m = v n → False := by
    intro m n hmn hn heq'
    set k := n - m
    have hk_pos : 0 < k := by omega
    have hmk : m + k = n := by omega
    have hk_le : k ≤ R := by omega
    have hprod : ((colorWord c m k).map g).prod = 1 := by
      have h1 := walk_prod g v c hv_step m k
      rw [hmk, ← heq'] at h1
      exact left_eq_mul.mp h1
    exact hfree (colorWord c m k) (colorWord_chain c hc_ne m k)
      (colorWord_ne_nil c m k hk_pos) (by rw [colorWord_length]; exact hk_le) hprod
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · exact contra hlt' (Nat.lt_succ_iff.mp j.2) heq
  · exact contra hgt' (Nat.lt_succ_iff.mp i.2) heq.symm

/-- If `a` has a maximum of one color into `A`, the erase step removes a maximum of two directed arcs. -/
private lemma incidences_card_le_erase_add_two {G : Type*} [Group G] [DecidableEq G] {D : ℕ}
    (g : Fin D → G) (hinv : ∀ i, g i * g i = 1) (A : Finset G) (a : G)
    (hdeg : (outColors g A a).card ≤ 1) :
    (incidences g A).card ≤ (incidences g (A.erase a)).card + 2 := by
  let outArcs := (outColors g A a).image fun i => (a, i)
  let inArcs := (outColors g A a).image fun i => (a * g i, i)
  have hsub : incidences g A ⊆ incidences g (A.erase a) ∪ outArcs ∪ inArcs := by
    intro z hz
    rcases z with ⟨x, i⟩
    simp only [incidences, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hz
    rcases hz with ⟨hxA, hxgA⟩
    by_cases hxa : x = a
    · subst hxa
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, by simp [outColors, hxgA], rfl⟩
    · by_cases hxga : x * g i = a
      · apply Finset.mem_union_right
        have hagi : a * g i = x := by
          rw [← hxga, mul_assoc, hinv i, mul_one]
        exact Finset.mem_image.mpr ⟨i, by simp [outColors, hagi, hxA], by simp [hagi]⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        simp [incidences, Finset.mem_erase, hxa, hxA, hxga, hxgA]
  calc
    (incidences g A).card
      ≤ (incidences g (A.erase a) ∪ outArcs ∪ inArcs).card := Finset.card_le_card hsub
    _ ≤ (incidences g (A.erase a) ∪ outArcs).card + inArcs.card := Finset.card_union_le _ _
    _ ≤ (incidences g (A.erase a)).card + outArcs.card + inArcs.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (incidences g (A.erase a)).card + (outColors g A a).card + (outColors g A a).card := by
        have h1 : outArcs.card ≤ (outColors g A a).card := Finset.card_image_le
        have h2 : inArcs.card ≤ (outColors g A a).card := Finset.card_image_le
        omega
    _ ≤ (incidences g (A.erase a)).card + 2 := by omega

/-- Each nonempty subset `A` of size `R` or less has a maximum of `2 * A.card - 2` directed arcs. -/
theorem incidence_le {G : Type*} [Group G] [DecidableEq G] {D R : ℕ}
    (g : Fin D → G)
    (hinv : ∀ i, g i * g i = 1)
    (hfree : ∀ l : List (Fin D), l.Chain' (· ≠ ·) → l ≠ [] → l.length ≤ R →
      (l.map g).prod ≠ (1 : G))
    (A : Finset G) (hA : A.Nonempty) (hsize : A.card ≤ R) :
    (((A ×ˢ Finset.univ).filter fun z : G × Fin D => z.1 * g z.2 ∈ A).card + 2 ≤ 2 * A.card) := by
  change (incidences g A).card + 2 ≤ 2 * A.card
  induction hn : A.card generalizing A with
  | zero =>
    exact absurd hn (Finset.card_ne_zero.mpr hA)
  | succ n ih =>
    cases n with
    | zero =>
      have hempty : incidences g A = ∅ := by
        rw [Finset.eq_empty_iff_forall_not_mem]
        rintro ⟨x, i⟩ hz
        simp only [incidences, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true] at hz
        have hsame : x * g i = x :=
          Finset.card_le_one.mp (by omega : A.card ≤ 1) (x * g i) hz.2 x hz.1
        have hgi : g i = 1 := mul_eq_left.mp hsame
        exact hfree [i] (List.chain'_singleton i) (List.cons_ne_nil i [])
          (by simp; omega) (by simp [hgi])
      rw [hempty]
      simp [hn]
    | succ m =>
      obtain ⟨a, haA, hdeg⟩ := exists_low_degree g hfree A hA hsize
      have hBcard : (A.erase a).card = m + 1 := by
        rw [Finset.card_erase_of_mem haA, hn]
        rfl
      have hBne : (A.erase a).Nonempty := Finset.card_pos.mp (by omega)
      have hBsize : (A.erase a).card ≤ R := by omega
      have hih := ih (A.erase a) hBne hBsize hBcard
      have hstep := incidences_card_le_erase_add_two g hinv A a hdeg
      omega

#print axioms incidence_le

end GirthCount
