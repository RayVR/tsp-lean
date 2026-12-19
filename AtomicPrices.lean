import TightDualPrices

/-!
# Vertex prices at a subtour optimum

If each tight cut has a side of size one, the cost on each support edge splits into two vertex prices.
-/

namespace TightPrice

open Finset FractionalCuts CutObjectives

/-- The vertex prices are nonnegative. Their sum is half the objective value. -/
theorem exists_vertex_prices {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x c : V → V → ℝ}
    (hx : SubtourFeasible x) (hc : ∀ i j, c i j = c j i) (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (hatomic : ∀ S, IsTightCut x S → S.card = 1 ∨ Sᶜ.card = 1) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧
      (∀ i j, x i j ≠ 0 → c i j = p i + p j) ∧
      objective c x = 2 * ∑ i, p i := by
  classical
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  obtain ⟨q, hq_nonneg, hq_tight, hq_rep⟩ := exists_prices hx hc htri hmin r
  let p : V → ℝ := fun v =>
    if v = r then
      if ({r}ᶜ : Finset V).card = 1 then 0 else q {r}ᶜ
    else
      q {v}
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    intro i
    dsimp only [p]
    split_ifs
    · exact le_rfl
    · exact hq_nonneg {r}ᶜ
    · exact hq_nonneg {i}
  have hdelta_compl : ∀ (S : Finset V) (i j : V), delta Sᶜ i j = delta S i j := by
    intro S i j
    simp only [delta, Finset.mem_compl]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  have hdelta_single : ∀ (v i j : V), i ≠ j →
      delta {v} i j = (if v = i then 1 else 0) + (if v = j then 1 else 0) := by
    intro v i j hij
    simp only [delta, Finset.mem_singleton]
    by_cases hvi : v = i <;> by_cases hvj : v = j
    · exact absurd (hvi.symm.trans hvj) hij
    · simp [hvi, hvj, hij, eq_comm]
    · simp [hvi, hvj, hij, eq_comm]
    · simp [hvi, hvj, eq_comm]
  let T₁ : Finset (Finset V) := (univ.erase r).image fun v => {v}
  let T : Finset (Finset V) := if ({r}ᶜ : Finset V).card = 1 then T₁ else insert {r}ᶜ T₁
  have hzero : ∀ S : Finset V, S ∉ T → q S = 0 := by
    intro S hST
    by_cases hpos : 0 < q S
    · exfalso
      obtain ⟨hStight, hrS⟩ := hq_tight S hpos
      by_cases h1 : S.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        have hvr : v ≠ r := fun h => hrS (by simp [h])
        have hmem1 : ({v} : Finset V) ∈ T₁ :=
          Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩, rfl⟩
        apply hST
        dsimp only [T]
        split_ifs
        · exact hmem1
        · exact Finset.mem_insert_of_mem hmem1
      · have h2 : Sᶜ.card = 1 := (hatomic S hStight).resolve_left h1
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h2
        have hrv : r = v := by
          have hrSc : r ∈ Sᶜ := Finset.mem_compl.mpr hrS
          rw [hv] at hrSc
          exact Finset.mem_singleton.mp hrSc
        have hS_eq : S = {r}ᶜ := by
          rw [← compl_compl S, hv, ← hrv]
        have hcard : ({r}ᶜ : Finset V).card ≠ 1 := by
          rwa [← hS_eq]
        apply hST
        dsimp only [T]
        rw [if_neg hcard, hS_eq]
        exact Finset.mem_insert_self _ _
    · exact le_antisymm (not_lt.mp hpos) (hq_nonneg S)
  have hp_rep : ∀ i j, x i j ≠ 0 → c i j = p i + p j := by
    intro i j hxij
    have hij : i ≠ j := by
      intro h
      exact hxij (h ▸ hx.diag_zero i)
    rw [hq_rep i j hxij]
    have hsumT : (∑ S : Finset V, q S * delta S i j) = ∑ S ∈ T, q S * delta S i j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun S _ hST => ?_
      rw [hzero S hST, zero_mul]
    have hsumT₁ : (∑ S ∈ T₁, q S * delta S i j) = ∑ v ∈ univ.erase r, p v * delta {v} i j := by
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
      simp [p, hvr]
    have hsum_eq : (∑ S ∈ T, q S * delta S i j) = ∑ v : V, p v * delta {v} i j := by
      rw [← Finset.add_sum_erase univ (fun v => p v * delta {v} i j) (Finset.mem_univ r)]
      dsimp only [T]
      by_cases hcard : ({r}ᶜ : Finset V).card = 1
      · rw [if_pos hcard, hsumT₁]
        simp [p, hcard]
      · have hnotmem : ({r}ᶜ : Finset V) ∉ T₁ := by
          intro hmem
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
          have hc1 : ({r}ᶜ : Finset V).card = 1 := by
            rw [← hv]
            exact Finset.card_singleton v
          exact hcard hc1
        rw [if_neg hcard, Finset.sum_insert hnotmem, hsumT₁, hdelta_compl {r} i j]
        simp [p, hcard]
    have hsumV : (∑ v : V, p v * delta {v} i j) = p i + p j := by
      have hterm : ∀ v : V,
          p v * delta {v} i j = (if v = i then p v else 0) + (if v = j then p v else 0) := by
        intro v
        rw [hdelta_single v i j hij]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hsumT, hsum_eq, hsumV]
  have hobj : objective c x = 2 * ∑ i, p i := by
    rw [← objective_potential hx.symm hx.row_sum p]
    unfold objective
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hxij : x i j = 0
    · simp [hxij]
    · rw [hp_rep i j hxij]
  exact ⟨p, hp_nonneg, hp_rep, hobj⟩

#print axioms exists_vertex_prices

end TightPrice
