import IdlePrice

/-!
# An allowance for small components

A singleton free part has one vertex. Each other free part counts as a large part.
Each component costs `8k` units for a size threshold `k`.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

/-- Vertices that are singleton components of the free edges. -/
def loneFree (g : E → V × V) (D : Finset E) : Finset V :=
  univ.filter fun v => ({v} : Finset V) ∈ (clusters g D univ).parts

/-- Free components with two or more vertices. -/
def largeFree (g : E → V × V) (D : Finset E) : Finset (Finset V) :=
  (clusters g D univ).parts.filter fun A => 2 ≤ A.card

/-- The part of the cost that the vertex and large part allowances do not cover.
An isolated vertex has its own allowance. -/
def partDebt (g : E → V × V) (D : Finset E) (k : ℕ) (A : Finset V) : ℕ :=
  if 2 ≤ A.card then
    8*k - (8 * (A ∩ loneFree g D).card + k * ((largeFree g D).filter fun B => B ⊆ A).card)
  else 0

/-!
# Debt units for union components

Each singleton component of the union is an idle free vertex.
The vertex allowance covers each singleton component.
The vertex allowance, the large part allowance, and the part debt cover each larger component.
Each large free part is a subset of a maximum of one component.
-/

private lemma sum_inter_card (P : Finpartition (univ : Finset V)) (S : Finset V) :
    ∑ A ∈ P.parts, (A ∩ S).card = S.card := by
  rw [← card_biUnion]
  · congr 1
    ext v
    simp only [mem_biUnion, mem_inter]
    exact ⟨fun ⟨_, _, _, hv⟩ => hv,
      fun hv => ⟨P.part v, P.part_mem.mpr (mem_univ v), P.mem_part (mem_univ v), hv⟩⟩
  · intro A hA B hB hne
    exact disjoint_left.mpr fun v hvA hvB =>
      hne (P.eq_of_mem_parts hA hB (mem_inter.mp hvA).1 (mem_inter.mp hvB).1)

private lemma sum_subset_card (P : Finpartition (univ : Finset V))
    (L : Finset (Finset V)) (hne : ∀ B ∈ L, B.Nonempty) :
    ∑ A ∈ P.parts, (L.filter fun B => B ⊆ A).card ≤ L.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 1) fun B hB => ?_).trans (by simp)
  rw [← card_filter]
  refine card_le_one.mpr fun A₁ hA₁ A₂ hA₂ => ?_
  obtain ⟨v, hv⟩ := hne B hB
  exact P.eq_of_mem_parts (mem_filter.mp hA₁).1 (mem_filter.mp hA₂).1
    ((mem_filter.mp hA₁).2 hv) ((mem_filter.mp hA₂).2 hv)

private lemma single_mem_idle {v : V}
    (hv : ({v} : Finset V) ∈ (clusters g (X ∪ D) univ).parts) :
    v ∈ loneFree g D ∧ Disjoint X (border g {v}) := by
  have hdisj : Disjoint (X ∪ D) (border g {v}) := by
    simpa [across_full] using (mem_clusters.mp hv).2.2.2
  rw [disjoint_union_left] at hdisj
  refine ⟨mem_filter.mpr ⟨mem_univ v,
    mem_clusters.mpr ⟨singleton_nonempty v, subset_univ _, ?_, ?_⟩⟩, hdisj.1⟩
  · intro x hx y hy f _
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
  · simpa [across_full] using hdisj.2

theorem debt_parts (g : E → V × V) (D X : Finset E) {k : ℕ} (hk : 1 ≤ k) :
    let C := (clusters g (X ∪ D) univ).parts
    let R := loneFree g D
    8*k * C.card ≤ 8 * R.card + 8*(k-1) * (R.filter fun v => Disjoint X (border g {v})).card +
      k * (largeFree g D).card + ∑ A ∈ C, partDebt g D k A := by
  intro C R
  let P := clusters g (X ∪ D) univ
  let I := R.filter fun v => Disjoint X (border g {v})
  let L := largeFree g D
  have hpart : ∀ A ∈ C,
      8 * k ≤ 8 * (A ∩ R).card + 8 * (k - 1) * (A ∩ I).card +
        k * (L.filter fun B => B ⊆ A).card + partDebt g D k A := by
    intro A hA
    by_cases h2 : 2 ≤ A.card
    · simp only [partDebt, if_pos h2, R, L]
      omega
    · have h1 : A.card = 1 := by
        have hpos := (P.nonempty_of_mem_parts hA).card_pos
        omega
      obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      obtain ⟨hvR, hvX⟩ := single_mem_idle hA
      have hvI : v ∈ I := mem_filter.mpr ⟨hvR, hvX⟩
      have hR1 : ({v} ∩ R).card = 1 := by
        rw [singleton_inter_of_mem hvR, card_singleton]
      have hI1 : ({v} ∩ I).card = 1 := by
        rw [singleton_inter_of_mem hvI, card_singleton]
      rw [hR1, hI1]
      omega
  have hsum := sum_le_sum hpart
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
  have hR : ∑ A ∈ C, (A ∩ R).card = R.card := sum_inter_card P R
  have hI : ∑ A ∈ C, (A ∩ I).card = I.card := sum_inter_card P I
  have hL : ∑ A ∈ C, (L.filter fun B => B ⊆ A).card ≤ L.card :=
    sum_subset_card P L fun B hB => card_pos.mp (by have := (mem_filter.mp hB).2; omega)
  have hkL : k * ∑ A ∈ C, (L.filter fun B => B ⊆ A).card ≤ k * L.card :=
    Nat.mul_le_mul_left k hL
  rw [mul_comm C.card (8 * k), hR, hI] at hsum
  change 8 * k * C.card ≤ 8 * R.card + 8 * (k - 1) * I.card + k * L.card +
    ∑ A ∈ C, partDebt g D k A
  omega

#print axioms RailBridge.Uniform.debt_parts

theorem part_debt_window {A : Finset V} {k : ℕ}
    (ha : partDebt g D k A ≠ 0) :
    2 ≤ A.card ∧ (A ∩ loneFree g D).card < k ∧
      ((largeFree g D).filter fun B => B ⊆ A).card < 8 := by
  unfold partDebt at ha
  split at ha
  · rename_i hA
    have hc := Nat.lt_of_sub_ne_zero ha
    exact ⟨hA, by omega, lt_of_not_ge fun h => by
      have := Nat.mul_le_mul_left k h
      rw [mul_comm k 8] at this
      omega⟩
  · exact (ha rfl).elim

/-- Calculate the probabilities only for components with a positive deficit. -/
theorem debt_as_masses {w : Finset E → ℝ} (D : Finset E) (k : ℕ) :
    ∑ X : Finset E, w X *
      ((∑ A ∈ (clusters g (X ∪ D) univ).parts, partDebt g D k A : ℕ) : ℝ) =
    ∑ A ∈ univ.filter (fun S => partDebt g D k S ≠ 0),
      mass w (fun X => A ∈ (clusters g (X ∪ D) univ).parts) * partDebt g D k A := by
  classical
  rw [sum_filter]
  calc
    _ = ∑ X : Finset E, ∑ A : Finset V,
        if A ∈ (clusters g (X ∪ D) univ).parts then w X * partDebt g D k A else 0 := by
      apply sum_congr rfl
      intro X _
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, Nat.cast_sum, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      by_cases ha : partDebt g D k A = 0
      · simp [ha]
      rw [if_pos ha, mass, sum_mul]
      apply sum_congr rfl
      intro X _
      by_cases hm : A ∈ (clusters g (X ∪ D) univ).parts <;> simp [hm]

theorem debt_test {w : Finset E → ℝ} (hw : VoidLaw g w)
    (hs : ∀ v : V, mass w (fun X => Disjoint X (border g {v})) = 1 / 8)
    {k : ℕ} (hk : 1 ≤ k)
    (hd : 3 * (((k : ℝ) + 7) * (loneFree g D).card + k * ((largeFree g D).card : ℝ) +
      (∑ X : Finset E, w X *
      ((∑ A ∈ (clusters g (X ∪ D) univ).parts, partDebt g D k A : ℕ) : ℝ))) ≤
      2 * k * ((univ \ D).card : ℝ) + 24 * k) :
    priceExcess g w D ≤ 0 := by
  let R := loneFree g D
  let H := largeFree g D
  let L := fun X => ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1
  let I := fun X => ((R.filter fun v => Disjoint X (border g {v})).card : ℝ)
  let T := fun X => ((∑ A ∈ (clusters g (X ∪ D) univ).parts, partDebt g D k A : ℕ) : ℝ)
  have h1 : 8 * k * (∑ X, w X * L X) ≤
      (8 * R.card + k * (H.card : ℝ) - 8*k) * ∑ X, w X +
      8 * ((k:ℝ) - 1) * (∑ X, w X * I X) + ∑ X, w X * T X := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro X _
    have hp : 8 * (k:ℝ) * ((clusters g (X ∪ D) univ).parts.card : ℝ) ≤
        8 * R.card + 8 * (((k-1 : ℕ) : ℝ)) * I X + k * (H.card : ℝ) + T X := by
      dsimp only [I,T]
      exact_mod_cast debt_parts g D X hk
    rw [Nat.cast_sub hk, Nat.cast_one] at hp
    dsimp only [L]
    linarith only [mul_le_mul_of_nonneg_left hp (hw.1 X)]
  have hi : ∑ X, w X * I X = R.card / 8 := idle_average hs R
  rw [hw.2.1, hi] at h1
  change 3 * (((k : ℝ) + 7) * R.card + k * (H.card : ℝ) + (∑ X, w X * T X)) ≤ _ at hd
  change 12 * (∑ X, w X * L X) - ((univ \ D).card : ℝ) ≤ 0
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast hk)
  linarith only [h1, hd]

#print axioms part_debt_window
#print axioms debt_as_masses
#print axioms debt_test


end
end RailBridge.Uniform
