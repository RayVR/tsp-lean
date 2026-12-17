import CliqueChain
import Mathlib.Tactic

namespace CliqueChain

open Finset FractionalCuts

noncomputable section

variable {h : ℕ}

theorem leaves_card (hh : 1 ≤ h) : (leaves h).card = h + 2 := by
  have hne : (0 : Fin (h + 1)) ≠ Fin.last h := by
    apply Fin.ne_of_val_ne
    simp
    omega
  have himage : (univ.image (Sum.inl : Fin h → Tooth h)).card = h := by
    rw [card_image_of_injective _ Sum.inl_injective]
    simp
  have hfirst : (Sum.inr (0 : Fin (h + 1)) : Tooth h) ∉
      insert (Sum.inr (Fin.last h)) (univ.image Sum.inl) := by simp [hne]
  have hlast : (Sum.inr (Fin.last h) : Tooth h) ∉ univ.image Sum.inl := by simp
  unfold leaves
  rw [card_insert_of_not_mem hfirst, card_insert_of_not_mem hlast, himage]

private theorem outer_symm (t s : Tooth h) : outer t s = outer s t := by
  unfold outer
  by_cases ht : t ∈ leaves h <;> by_cases hs : s ∈ leaves h <;>
    by_cases hts : t = s <;> simp [ht, hs, hts, eq_comm]

theorem point_symm (u v : City h) : point u v = point v u := by
  rcases u with ⟨i, a⟩ | t <;> rcases v with ⟨j, b⟩ | s
  · simp only [point]
    by_cases hij : i = j
    · subst j
      simp [ne_comm]
    · simp [hij, Ne.symm hij]
  · rfl
  · rfl
  · exact outer_symm t s

theorem point_nonneg (u v : City h) : 0 ≤ point u v := by
  rcases u with ⟨i, a⟩ | t <;> rcases v with ⟨j, b⟩ | s <;>
    simp [point, outer] <;> positivity

theorem point_diag (v : City h) : point v v = 0 := by
  rcases v with ⟨i, a⟩ | t <;> simp [point, outer]

private theorem handle_row (i : Fin h) (a : Fin 3) :
    ∑ u : Fin h × Fin 3, point (Sum.inl (i, a)) (Sum.inl u) = 1 := by
  have hhalf : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · rw [Fin.sum_univ_three]
    fin_cases a <;> simpa [point] using hhalf
  · intro j _ hji
    simp [point, Ne.symm hji]
  · simp

private theorem port_row (i : Fin h) (a : Fin 3) :
    ∑ t : Tooth h, point (Sum.inl (i, a)) (Sum.inr t) = 1 := by
  simp [point]

private theorem sum_castSucc (k : Fin (h + 1)) :
    (∑ i : Fin h, if i.castSucc = k then (1 : ℝ) else 0) =
      if k = Fin.last h then 0 else 1 := by
  by_cases hk : k = Fin.last h
  · subst k
    simp
  · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
    simp

private theorem sum_succ (k : Fin (h + 1)) :
    (∑ i : Fin h, if i.succ = k then (1 : ℝ) else 0) =
      if k = 0 then 0 else 1 := by
  by_cases hk : k = 0
  · subst k
    simp
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    simp

private theorem incidence_row (hh : 1 ≤ h) (t : Tooth h) :
    ∑ u : Fin h × Fin 3, point (Sum.inr t) (Sum.inl u) =
      if t ∈ leaves h then 1 else 2 := by
  rw [Fintype.sum_prod_type]
  rcases t with k | k
  · simp_rw [Fin.sum_univ_three]
    simp [point, port, leaves]
  · simp_rw [Fin.sum_univ_three]
    have hp0 (x : Fin h) : port x 0 = Sum.inr x.castSucc := by simp [port]
    have hp1 (x : Fin h) : port x 1 = Sum.inl x := by simp [port]
    have hp2 (x : Fin h) : port x 2 = Sum.inr x.succ := by simp [port]
    simp only [point, hp0, hp1, hp2, Sum.inr.injEq]
    simp only [Sum.inl_ne_inr, if_false]
    change (∑ x : Fin h,
      ((if x.castSucc = k then (1 : ℝ) else 0) + 0 +
        if x.succ = k then 1 else 0)) = if Sum.inr k ∈ leaves h then 1 else 2
    simp only [add_zero]
    rw [sum_add_distrib]
    rw [sum_castSucc, sum_succ]
    have hne : (0 : Fin (h + 1)) ≠ Fin.last h := by
      apply Fin.ne_of_val_ne
      simp
      omega
    have hh0 : h ≠ 0 := by omega
    by_cases hk0 : k = 0 <;> by_cases hkl : k = Fin.last h <;>
      simp [point, port, leaves, hk0, hkl, hne, hh0]
    norm_num

private theorem outer_row (hh : 1 ≤ h) (t : Tooth h) :
    ∑ u, outer t u = if t ∈ leaves h then 1 else 0 := by
  by_cases ht : t ∈ leaves h
  · simp only [outer, ht, true_and]
    rw [← sum_filter]
    have heq : univ.filter (fun u : Tooth h ↦ u ∈ leaves h ∧ t ≠ u) =
        (leaves h).erase t := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      tauto
    rw [heq]
    simp only [sum_const, card_erase_of_mem ht, leaves_card hh,
      Nat.add_sub_cancel, nsmul_eq_mul, if_pos ht]
    have hpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    field_simp
  · simp [outer, ht]

theorem point_rows (hh : 1 ≤ h) (v : City h) : ∑ u, point v u = 2 := by
  rcases v with ⟨i, a⟩ | t
  · rw [Fintype.sum_sum_type, handle_row, port_row]
    norm_num
  · rw [Fintype.sum_sum_type, incidence_row hh]
    change (if t ∈ leaves h then 1 else 2) + ∑ u, outer t u = 2
    rw [outer_row hh]
    split <;> norm_num

theorem point_degree (hh : 1 ≤ h) (v : City h) : degree point v = 2 := by
  rw [degree, cutWeight, crossWeight, sum_singleton]
  calc
    ∑ u ∈ {v}ᶜ, point v u = ∑ u, point v u := by
      rw [← sum_add_sum_compl {v}, sum_singleton, point_diag, zero_add]
    _ = 2 := point_rows hh v

#print axioms leaves_card
#print axioms point_symm
#print axioms point_nonneg
#print axioms point_diag
#print axioms point_rows
#print axioms point_degree

end

end CliqueChain
