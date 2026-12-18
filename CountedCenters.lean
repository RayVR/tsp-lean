import TripleAnchor

/-!
# Centered copies of an integer triple tensor

Each unordered triple receives its integer multiplicity.
The indexed copies satisfy the center theorem and preserve each edge multiplicity.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An unordered set of three cities. -/
abbrev TripleShape (V : Type) [Fintype V] [DecidableEq V] :=
  {S : Finset V // S.card = 3}

private abbrev OrderedShape (S : TripleShape V) :=
  {t : V × V × V //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      S.1 = {t.1, t.2.1, t.2.2}}

private theorem orderedShape_nonempty (S : TripleShape V) : Nonempty (OrderedShape S) := by
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp S.property
  exact ⟨⟨(a, b, c), hab, hac, hbc, he⟩⟩

private noncomputable def shapeOrder (S : TripleShape V) : OrderedShape S :=
  Classical.choice (orderedShape_nonempty S)

/-- The multiplicity of an unordered triple. -/
def shapeCount (m : V → V → V → ℕ) (S : TripleShape V) : ℕ :=
  m (shapeOrder S).1.1 (shapeOrder S).1.2.1 (shapeOrder S).1.2.2

omit [DecidableEq V] in
private theorem repeated_count_zero {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) {i j l : V}
    (h : i = j ∨ i = l ∨ j = l) : m i j l = 0 := by
  rcases h with rfl | rfl | rfl
  · rw [hm.arms, hm.centers, hm.diag]
  · rw [hm.centers, hm.diag]
  · exact hm.diag _ _

private theorem count_permutation {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) {a b c i j l : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (heq : ({a, b, c} : Finset V) = {i, j, l}) :
    m a b c = m i j l := by
  have ha : a = i ∨ a = j ∨ a = l := by
    have : a ∈ ({i, j, l} : Finset V) := heq ▸ (by simp)
    simpa using this
  have hb : b = i ∨ b = j ∨ b = l := by
    have : b ∈ ({i, j, l} : Finset V) := heq ▸ (by simp)
    simpa using this
  have hc : c = i ∨ c = j ∨ c = l := by
    have : c ∈ ({i, j, l} : Finset V) := heq ▸ (by simp)
    simpa using this
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> try contradiction
  all_goals simp_all [hm.arms, hm.centers]

private theorem shapeCount_eq {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (S : TripleShape V) {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hS : S.1 = {i, j, l}) : shapeCount m S = m i j l := by
  let t := shapeOrder S
  exact count_permutation hm t.2.1 t.2.2.1 t.2.2.2.1 hij hil hjl
    (t.2.2.2.2.symm.trans hS)

private def shapeBasis (S : TripleShape V) (i j l : V) : ℕ :=
  if i ∈ S.1 ∧ j ∈ S.1 ∧ l ∈ S.1 ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l then 1 else 0

private def remaining (a b c : V) : Finset V :=
  {x ∈ {a, b, c} | (x = a ∨ x = b ∨ x = c) ∧ ¬a = x ∧ ¬b = x}

omit [Fintype V] in
private theorem remaining_eq {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    remaining a b c = {c} := by
  ext x
  simp only [remaining, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, _, hxa, hxb⟩
    rcases hx with rfl | rfl | rfl
    · exact (hxa rfl).elim
    · exact (hxb rfl).elim
    · rfl
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), hac, hbc⟩

omit [Fintype V] in
private theorem restricted_remaining_eq (S : Finset V) {a b c : V}
    (hmem : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {x ∈ S | x ∈ S ∧ ¬a = x ∧ ¬b = x} = {c} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  rw [hmem]
  constructor
  · rintro ⟨hx, _, hxa, hxb⟩
    rcases hx with rfl | rfl | rfl
    · exact (hxa rfl).elim
    · exact (hxb rfl).elim
    · rfl
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), hac, hbc⟩

private theorem shape_representation {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (i j l : V) :
    ∑ S : TripleShape V, shapeBasis S i j l * shapeCount m S = m i j l := by
  by_cases hij : i = j
  · subst j
    simp [shapeBasis, repeated_count_zero hm (Or.inl rfl)]
  by_cases hil : i = l
  · subst l
    simp [shapeBasis, repeated_count_zero hm (Or.inr (Or.inl rfl))]
  by_cases hjl : j = l
  · subst l
    simp [shapeBasis, repeated_count_zero hm (Or.inr (Or.inr rfl))]
  let S₀ : TripleShape V := ⟨{i, j, l}, by simp [hij, hil, hjl]⟩
  rw [Finset.sum_eq_single S₀]
  · simp [shapeBasis, S₀, hij, hil, hjl, shapeCount_eq hm S₀ hij hil hjl rfl]
  · intro S _ hne
    have hzero : shapeBasis S i j l = 0 := by
      unfold shapeBasis
      rw [if_neg]
      intro h
      have hsub : ({i, j, l} : Finset V) ⊆ S.1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h.1
        · exact h.2.1
        · exact h.2.2.1
      have heq : ({i, j, l} : Finset V) = S.1 :=
        Finset.eq_of_subset_of_card_le hsub (by simp [hij, hil, hjl, S.property])
      exact hne (Subtype.ext heq.symm)
    simp [hzero]
  · simp

private theorem shapeBasis_degree (S : TripleShape V) (i : V) :
    ∑ j, ∑ l, shapeBasis S i j l = if i ∈ S.1 then 2 else 0 := by
  by_cases hi : i ∈ S.1
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp
      (show (S.1.erase i).card = 2 by rw [Finset.card_erase_of_mem hi, S.property])
    have hS : S.1 = {i, a, b} := by rw [← Finset.insert_erase hi, he]
    have hia : i ≠ a := by
      intro h
      have : a ∈ S.1.erase i := by rw [he]; simp
      exact (Finset.mem_erase.mp this).1 h.symm
    have hib : i ≠ b := by
      intro h
      have : b ∈ S.1.erase i := by rw [he]; simp
      exact (Finset.mem_erase.mp this).1 h.symm
    have haS : a ∈ S.1 := by
      have : a ∈ S.1.erase i := by rw [he]; simp
      exact (Finset.mem_erase.mp this).2
    have hbS : b ∈ S.1 := by
      have : b ∈ S.1.erase i := by rw [he]; simp
      exact (Finset.mem_erase.mp this).2
    have hinner (j : V) :
        ∑ l ∈ S.1, shapeBasis S i j l = ∑ l, shapeBasis S i j l := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      have hlout : l ∉ S.1 := by simpa using hl
      simp [shapeBasis, hlout]
    calc
      (∑ j, ∑ l, shapeBasis S i j l) =
          ∑ j ∈ S.1, ∑ l ∈ S.1, shapeBasis S i j l := by
        symm
        simp_rw [hinner]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hjout : j ∉ S.1 := by simpa using hj
        simp [shapeBasis, hjout]
      _ = 2 := by
        rw [hS]
        simp only [Finset.sum_insert, Finset.sum_singleton, shapeBasis]
        simp_rw [hS]
        simp [hia, hib, hab, hia.symm, hib.symm, hab.symm]
        have hmem₁ (x : V) : x ∈ ({i, a, b} : Finset V) ↔ x = i ∨ x = a ∨ x = b := by simp
        have hmem₂ (x : V) : x ∈ ({i, a, b} : Finset V) ↔ x = i ∨ x = b ∨ x = a := by
          simp [or_comm, or_left_comm]
        simp_rw [← hmem₁]
        rw [restricted_remaining_eq {i, a, b} hmem₁ hia hib hab,
          restricted_remaining_eq {i, a, b} hmem₂ hib hia hab.symm]
        simp
      _ = if i ∈ S.1 then 2 else 0 := by simp [hi]
  · simp [shapeBasis, hi]

private theorem shapeBasis_inside (S : TripleShape V) (A : Finset V) :
    ∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, shapeBasis S i j l =
      if S.1 ⊆ A then 6 else 0 := by
  by_cases hSA : S.1 ⊆ A
  · obtain ⟨i, j, l, hij, hil, hjl, hS⟩ := Finset.card_eq_three.mp S.property
    have hiS : i ∈ S.1 := by rw [hS]; simp
    have hjS : j ∈ S.1 := by rw [hS]; simp
    have hlS : l ∈ S.1 := by rw [hS]; simp
    have houter :
        (∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, shapeBasis S i j l) =
          ∑ i ∈ S.1, ∑ j ∈ A, ∑ l ∈ A, shapeBasis S i j l := by
      symm
      apply Finset.sum_subset hSA
      intro a _ ha
      simp [shapeBasis, ha]
    have hmiddle :
        (∑ i ∈ S.1, ∑ j ∈ A, ∑ l ∈ A, shapeBasis S i j l) =
          ∑ i ∈ S.1, ∑ j ∈ S.1, ∑ l ∈ A, shapeBasis S i j l := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      apply Finset.sum_subset hSA
      intro b _ hb
      simp [shapeBasis, hb]
    have hinner :
        (∑ i ∈ S.1, ∑ j ∈ S.1, ∑ l ∈ A, shapeBasis S i j l) =
          ∑ i ∈ S.1, ∑ j ∈ S.1, ∑ l ∈ S.1, shapeBasis S i j l := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      symm
      apply Finset.sum_subset hSA
      intro c _ hc
      simp [shapeBasis, hc]
    rw [houter, hmiddle, hinner, if_pos hSA, hS]
    have hmem (x : V) : x ∈ S.1 ↔ x = i ∨ x = j ∨ x = l := by
      rw [hS]
      simp
    simp [shapeBasis, hmem, hij, hil, hjl, hij.symm, hil.symm, hjl.symm]
    have hmem₁ (x : V) : x ∈ ({i, j, l} : Finset V) ↔ x = i ∨ x = j ∨ x = l := by simp
    have hmem₂ (x : V) : x ∈ ({i, j, l} : Finset V) ↔ x = i ∨ x = l ∨ x = j := by
      simp [or_comm, or_left_comm]
    have hmem₃ (x : V) : x ∈ ({i, j, l} : Finset V) ↔ x = j ∨ x = i ∨ x = l := by
      simp [or_comm, or_left_comm]
    have hmem₄ (x : V) : x ∈ ({i, j, l} : Finset V) ↔ x = j ∨ x = l ∨ x = i := by
      simp [or_comm, or_left_comm]
    have hmem₅ (x : V) : x ∈ ({i, j, l} : Finset V) ↔ x = l ∨ x = i ∨ x = j := by
      simp [or_comm, or_left_comm]
    have hmem₆ (x : V) : x ∈ ({i, j, l} : Finset V) ↔ x = l ∨ x = j ∨ x = i := by
      simp [or_comm, or_left_comm]
    simp_rw [← hmem₁]
    rw [restricted_remaining_eq {i, j, l} hmem₁ hij hil hjl,
      restricted_remaining_eq {i, j, l} hmem₂ hil hij hjl.symm,
      restricted_remaining_eq {i, j, l} hmem₃ hij.symm hjl hil,
      restricted_remaining_eq {i, j, l} hmem₄ hjl hij.symm hil.symm,
      restricted_remaining_eq {i, j, l} hmem₅ hil.symm hjl.symm hij,
      restricted_remaining_eq {i, j, l} hmem₆ hjl.symm hil.symm hij.symm]
    simp
  · have hz : ∀ i ∈ A, ∀ j ∈ A, ∀ l ∈ A, shapeBasis S i j l = 0 := by
      intro i hi j hj l hl
      unfold shapeBasis
      rw [if_neg]
      intro h
      apply hSA
      intro x hx
      have hcard : ({i, j, l} : Finset V).card = 3 := by
        simp [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
      have heq : ({i, j, l} : Finset V) = S.1 := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact h.1
          · exact h.2.1
          · exact h.2.2.1
        · rw [hcard, S.property]
      rw [← heq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hl
    rw [if_neg hSA]
    exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      Finset.sum_eq_zero fun l hl => hz i hi j hj l hl

private theorem shapeBasis_pair (S : TripleShape V) {i j : V} (hij : i ≠ j) :
    ∑ l, shapeBasis S i j l = if i ∈ S.1 ∧ j ∈ S.1 then 1 else 0 := by
  by_cases hi : i ∈ S.1
  · by_cases hj : j ∈ S.1
    · have hcard : (S.1.erase i |>.erase j).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
          Finset.card_erase_of_mem hi, S.property]
      obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcard
      have hli : l ≠ i := by
        have : l ∈ (S.1.erase i).erase j := by rw [hl]; simp
        exact fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 h
      have hlj : l ≠ j := by
        have : l ∈ (S.1.erase i).erase j := by rw [hl]; simp
        exact (Finset.mem_erase.mp this).1
      have hlS : l ∈ S.1 := by
        have hmem : l ∈ (S.1.erase i).erase j := by rw [hl]; simp
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
      rw [Finset.sum_eq_single l]
      · simp [shapeBasis, hi, hj, hlS, hli.symm, hlj.symm, hij]
      · intro x _ hxl
        unfold shapeBasis
        rw [if_neg]
        intro h
        have hx : x ∈ (S.1.erase i).erase j :=
          Finset.mem_erase.mpr ⟨h.2.2.2.2.2.symm, Finset.mem_erase.mpr ⟨h.2.2.2.2.1.symm, h.2.2.1⟩⟩
        rw [hl] at hx
        exact hxl (Finset.mem_singleton.mp hx)
      · simp
    · simp [shapeBasis, hj]
  · simp [shapeBasis, hi]

/-- One indexed object for each copy of an unordered triple. -/
abbrev CountedCopy (m : V → V → V → ℕ) :=
  Σ S : TripleShape V, Fin (shapeCount m S)

/-- The cities of an indexed unordered copy. -/
def copyTriple {m : V → V → V → ℕ} (e : CountedCopy m) : Finset V := e.1.1

private theorem copy_filter_card {m : V → V → V → ℕ}
    (P : TripleShape V → Prop) [DecidablePred P] :
    (Finset.univ.filter fun e : CountedCopy m => P e.1).card =
      ∑ S : TripleShape V, if P S then shapeCount m S else 0 := by
  calc
    (Finset.univ.filter fun e : CountedCopy m => P e.1).card =
        ∑ e : CountedCopy m, if P e.1 then 1 else 0 := by simp
    _ = ∑ S : TripleShape V, ∑ _k : Fin (shapeCount m S), if P S then 1 else 0 := by
      rw [Fintype.sum_sigma]
    _ = ∑ S : TripleShape V, if P S then shapeCount m S else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hP : P S <;> simp [hP]

theorem counted_degree {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (v : V) :
    (Finset.univ.filter fun e : CountedCopy m => v ∈ copyTriple e).card = 3 * q := by
  change (Finset.univ.filter fun e : CountedCopy m => v ∈ e.1.1).card = 3 * q
  rw [copy_filter_card (P := fun S => v ∈ S.1)]
  have htotal : 6 * q =
      2 * ∑ S : TripleShape V, if v ∈ S.1 then shapeCount m S else 0 := by
    calc
      6 * q = ∑ j, ∑ l, m v j l := (hm.degree v).symm
      _ = ∑ j, ∑ l, ∑ S : TripleShape V,
          shapeBasis S v j l * shapeCount m S := by
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro l _
            rw [shape_representation hm]
      _ = ∑ S : TripleShape V,
          (∑ j, ∑ l, shapeBasis S v j l) * shapeCount m S := by
            calc
              (∑ j, ∑ l, ∑ S : TripleShape V,
                  shapeBasis S v j l * shapeCount m S) =
                  ∑ j, ∑ S : TripleShape V, ∑ l,
                    shapeBasis S v j l * shapeCount m S := by
                      apply Finset.sum_congr rfl
                      intro j _
                      rw [Finset.sum_comm]
              _ = ∑ S : TripleShape V, ∑ j, ∑ l,
                  shapeBasis S v j l * shapeCount m S := by rw [Finset.sum_comm]
              _ = ∑ S : TripleShape V,
                  (∑ j, ∑ l, shapeBasis S v j l) * shapeCount m S := by
                    apply Finset.sum_congr rfl
                    intro S _
                    simp_rw [Finset.sum_mul]
      _ = ∑ S : TripleShape V,
          (if v ∈ S.1 then 2 else 0) * shapeCount m S := by
            apply Finset.sum_congr rfl
            intro S _
            rw [shapeBasis_degree]
      _ = 2 * ∑ S : TripleShape V, if v ∈ S.1 then shapeCount m S else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro S _
            by_cases hv : v ∈ S.1 <;> simp [hv]
  omega

theorem counted_sparse {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (A : Finset V) (hA : 2 ≤ A.card) (hp : A ≠ Finset.univ) :
    (Finset.univ.filter fun e : CountedCopy m => copyTriple e ⊆ A).card ≤
      q * (A.card - 2) := by
  change (Finset.univ.filter fun e : CountedCopy m => e.1.1 ⊆ A).card ≤ _
  rw [copy_filter_card (P := fun S => S.1 ⊆ A)]
  have hs := hm.sparse A hA hp
  have hinside :
      (∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, m i j l) =
        6 * ∑ S : TripleShape V, if S.1 ⊆ A then shapeCount m S else 0 := by
    calc
      (∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, m i j l) =
          ∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A,
            ∑ S : TripleShape V, shapeBasis S i j l * shapeCount m S := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro l _
              rw [shape_representation hm]
      _ = ∑ S : TripleShape V,
          (∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, shapeBasis S i j l) *
            shapeCount m S := by
              calc
                (∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A,
                    ∑ S : TripleShape V, shapeBasis S i j l * shapeCount m S) =
                    ∑ i ∈ A, ∑ j ∈ A, ∑ S : TripleShape V,
                      ∑ l ∈ A, shapeBasis S i j l * shapeCount m S := by
                        apply Finset.sum_congr rfl
                        intro i _
                        apply Finset.sum_congr rfl
                        intro j _
                        rw [Finset.sum_comm]
                _ = ∑ i ∈ A, ∑ S : TripleShape V, ∑ j ∈ A,
                    ∑ l ∈ A, shapeBasis S i j l * shapeCount m S := by
                      apply Finset.sum_congr rfl
                      intro i _
                      rw [Finset.sum_comm]
                _ = ∑ S : TripleShape V, ∑ i ∈ A, ∑ j ∈ A,
                    ∑ l ∈ A, shapeBasis S i j l * shapeCount m S := by
                      rw [Finset.sum_comm]
                _ = ∑ S : TripleShape V,
                    (∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A,
                      shapeBasis S i j l) * shapeCount m S := by
                        apply Finset.sum_congr rfl
                        intro S _
                        simp_rw [Finset.sum_mul]
      _ = ∑ S : TripleShape V,
          (if S.1 ⊆ A then 6 else 0) * shapeCount m S := by
              apply Finset.sum_congr rfl
              intro S _
              rw [shapeBasis_inside]
      _ = 6 * ∑ S : TripleShape V, if S.1 ⊆ A then shapeCount m S else 0 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro S _
              by_cases hS : S.1 ⊆ A <;> simp [hS]
  rw [hinside] at hs
  have hs' : 6 * (∑ S : TripleShape V, if S.1 ⊆ A then shapeCount m S else 0) ≤
      6 * (q * (A.card - 2)) := by
    simpa only [Nat.mul_assoc] using hs
  exact Nat.le_of_mul_le_mul_left hs' (by omega)

theorem counted_pair {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) {i j : V} (hij : i ≠ j) :
    (Finset.univ.filter fun e : CountedCopy m => i ∈ copyTriple e ∧ j ∈ copyTriple e).card =
      ∑ l, m i j l := by
  change (Finset.univ.filter fun e : CountedCopy m => i ∈ e.1.1 ∧ j ∈ e.1.1).card = _
  rw [copy_filter_card (P := fun S => i ∈ S.1 ∧ j ∈ S.1)]
  calc
    (∑ S : TripleShape V, if i ∈ S.1 ∧ j ∈ S.1 then shapeCount m S else 0) =
        ∑ S : TripleShape V, (∑ l, shapeBasis S i j l) * shapeCount m S := by
          apply Finset.sum_congr rfl
          intro S _
          rw [shapeBasis_pair S hij]
          by_cases hS : i ∈ S.1 ∧ j ∈ S.1 <;> simp [hS]
    _ = ∑ l, ∑ S : TripleShape V, shapeBasis S i j l * shapeCount m S := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = ∑ l, m i j l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [shape_representation hm]

/-- Each integer triple tensor has one common orientation for all single deletions. -/
theorem TripleCounts.counted_anchor {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) :
    ∃ (h : CenterSlot V q ≃ CountedCopy m) (f g : CenterSlot V q → V),
      (∀ s, copyTriple (h s) = {s.1, f s, g s}) ∧
      (∀ s, s.1 ≠ f s ∧ s.1 ≠ g s ∧ f s ≠ g s) ∧
      (∀ v, (Finset.univ.filter fun s => f s = v).card +
        (Finset.univ.filter fun s => g s = v).card = 2 * q) ∧
      (∀ i j, i ≠ j →
        (Finset.univ.filter fun e : CountedCopy m =>
          i ∈ copyTriple e ∧ j ∈ copyTriple e).card = ∑ l, m i j l) ∧
      (∀ U : Finset V, 2 ≤ U.card → U ≠ univ →
        2*q ≤ (univ.filter fun s : CenterSlot V q =>
          s.1 ∈ U ∧ (f s ∉ U ∨ g s ∉ U)).card) ∧
      (∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
        q ≤ (univ.filter fun s : CenterSlot V q => s.1 ∈ S ∧
          ((f s ∉ S ∧ f s ≠ r) ∨ (g s ∉ S ∧ g s ≠ r))).card) := by
  have hthree : ∀ e : CountedCopy m, (copyTriple e).card = 3 := fun e => e.1.property
  obtain ⟨h, f, g, hrow, hd, hheads, hclosed, hdelete⟩ :=
    triple_anchor q hm.positive (copyTriple (m := m)) hthree (counted_degree hm) (counted_sparse hm)
  exact ⟨h, f, g, hrow, hd, hheads, fun i j hij => counted_pair hm hij, hclosed, hdelete⟩

#print axioms TripleCounts.counted_anchor

end
end FractionalCuts
