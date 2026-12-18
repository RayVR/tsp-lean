import TripleCovers

/-!
# Integral joint assignments at the four path ends

Complete each pair of rows to a square matrix with constant row and column sums.
A matching of the two lists of permutations makes their missing labels distinct.
-/

namespace FractionalCuts
open Finset
noncomputable section

private theorem integral_path_rows (d : ℕ) (x y : Fin 3 → ℕ)
    (hx : ∑ i, x i = d) (hy : ∑ i, y i = d) (hc : ∀ i, x i + y i ≤ d) :
    ∃ P : Fin d → Equiv.Perm (Fin 3),
      (∀ i, (∑ s, if P s 0 = i then 1 else 0) = x i) ∧
      (∀ i, (∑ s, if P s 1 = i then 1 else 0) = y i) ∧
      ∀ i, #(univ.filter fun s => P s 2 = i) = d - (x i + y i) := by
  let z := fun i => d - (x i + y i)
  have hz : ∑ i, z i = d := by
    have h : ∑ i, (x i + y i + z i) = ∑ _ : Fin 3, d := by
      refine sum_congr rfl fun i _ => ?_
      exact Nat.add_sub_of_le (hc i)
    rw [sum_add_distrib,sum_add_distrib,hx,hy,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul] at h
    omega
  let A : Fin 3 → Fin 3 → ℕ := ![x,y,z]
  have hr : ∀ i, ∑ j, A i j = d := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have hv : ∀ j, ∑ i, A i j = d := by
    intro j
    rw [Fin.sum_univ_three]
    exact Nat.add_sub_of_le (hc j)
  obtain ⟨P,hP⟩ := permutation_layers d A hr hv
  refine ⟨P,hP 0,hP 1,fun i => ?_⟩
  rw [card_filter]
  exact hP 2 i

private theorem match_missing_labels {d : ℕ} (p q : Fin d → Fin 3)
    (hc : ∀ i, #(univ.filter fun s => p s = i) + #(univ.filter fun s => q s = i) ≤ d) :
    ∃ e : Equiv.Perm (Fin d), ∀ s, p s ≠ q (e s) := by
  let R := fun s => univ.filter fun t => p s ≠ q t
  have hall (S : Finset (Fin d)) : S.card ≤ #(S.biUnion R) := by
    by_cases hall : S.biUnion R = univ
    · rw [hall]
      exact card_le_univ S
    obtain ⟨t,ht⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hall)
    have hst (s) (hs : s ∈ S) : p s = q t := by
      by_contra h
      exact ht (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have hsub : S ⊆ univ.filter fun s => p s = q t :=
      fun s hs => mem_filter.mpr ⟨mem_univ _,hst s hs⟩
    rcases S.eq_empty_or_nonempty with he|⟨s,hs⟩
    · simp [he]
    have hr : (univ.filter fun u => q u = q t)ᶜ ⊆ S.biUnion R := by
      intro u hu
      refine mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [hst s hs,ne_comm]
      simpa using hu
    have hle := card_le_card hr
    rw [card_compl,Fintype.card_fin] at hle
    exact (card_le_card hsub).trans ((Nat.le_sub_of_add_le (hc (q t))).trans hle)
  obtain ⟨e,hinj,he⟩ := (all_card_le_biUnion_card_iff_exists_injective R).mp hall
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj),
    fun s => (mem_filter.mp (he s)).2⟩

/-- An integer assignment exists if and only if the endpoint inequalities hold.
The number of assignments equals the common row sum. -/
theorem integer_boundary_coupling (d : ℕ) (t : Fin 4 → Fin 3 → ℕ) :
    ((∀ s, ∑ i, t s i = d) ∧ (∀ i, t 0 i + t 1 i ≤ d) ∧
      (∀ i, t 2 i + t 3 i ≤ d) ∧ (∀ i, d ≤ ∑ s, t s i)) ↔
    ∃ f : Fin d → Fin 4 → Fin 3, (∀ j, f j 0 ≠ f j 1 ∧ f j 2 ≠ f j 3 ∧
      Function.Surjective (f j)) ∧
      ∀ s i, (∑ j, if f j s = i then 1 else 0) = t s i := by
  constructor
  · rintro ⟨hr,hx,hy,hc⟩
    obtain ⟨P,hp0,hp1,hp2⟩ := integral_path_rows d (t 0) (t 1) (hr 0) (hr 1) hx
    obtain ⟨Q,hq0,hq1,hq2⟩ := integral_path_rows d (t 2) (t 3) (hr 2) (hr 3) hy
    have hcol (i) : #(univ.filter fun s => P s 2 = i) + #(univ.filter fun s => Q s 2 = i)
        ≤ d := by
      rw [hp2,hq2]
      have h := hc i
      rw [Fin.sum_univ_four] at h
      omega
    obtain ⟨e,he⟩ := match_missing_labels (fun s => P s 2) (fun s => Q s 2) hcol
    let f : Fin d → Fin 4 → Fin 3 := fun j => ![P j 0,P j 1,Q (e j) 0,Q (e j) 1]
    refine ⟨f,fun j => ⟨(P j).injective.ne (by decide : (0:Fin 3) ≠ 1),
      (Q (e j)).injective.ne (by decide : (0:Fin 3) ≠ 1),?_⟩,?_⟩
    · intro i
      obtain ⟨u,hu⟩ := (P j).surjective i
      obtain ⟨v,hv⟩ := (Q (e j)).surjective i
      fin_cases u
      · exact ⟨0,hu⟩
      · exact ⟨1,hu⟩
      fin_cases v
      · exact ⟨2,hv⟩
      · exact ⟨3,hv⟩
      exact (he j (hu.trans hv.symm)).elim
    intro s i
    fin_cases s
    · exact hp0 i
    · exact hp1 i
    · exact (Equiv.sum_comp e (fun j => if Q j 0 = i then 1 else 0)).trans (hq0 i)
    · exact (Equiv.sum_comp e (fun j => if Q j 1 = i then 1 else 0)).trans (hq1 i)
  rintro ⟨f,hvalid,hf⟩
  have hpair (s u : Fin 4) (h : ∀ j, f j s ≠ f j u) (i : Fin 3) : t s i + t u i ≤ d := by
    rw [← hf,← hf,← sum_add_distrib]
    have he : (∑ _ : Fin d, 1) = d := by simp
    refine le_trans (sum_le_sum fun j _ => ?_) he.le
    split_ifs with hs hu hu
    · exact (h j (hs.trans hu.symm)).elim
    all_goals decide
  refine ⟨?_,hpair _ _ (fun j => (hvalid j).1),hpair _ _ (fun j => (hvalid j).2.1),?_⟩
  · intro s
    simp_rw [← hf]
    rw [sum_comm]
    simp
  intro i
  simp_rw [← hf]
  rw [sum_comm]
  have he : (∑ _ : Fin d, 1) = d := by simp
  refine he.ge.trans (sum_le_sum fun j _ => ?_)
  obtain ⟨s,hs⟩ := (hvalid j).2.2 i
  exact le_trans (by simp [hs]) (single_le_sum (f := fun u => if f j u = i then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ s))

#print axioms integer_boundary_coupling

/-- The quarter threshold is sharp if all four ends can use the same profile.
For a profile with entries 2, 1 and 1, four assignments suffice. -/
theorem universal_end_shares {A : Type} (d : ℕ) (p : A → Fin 3 → ℕ)
    (hr : ∀ a, ∑ i, p a i = d) :
    (∀ a i, d ≤ 4 * p a i) ↔ ∀ u : Fin 4 → A,
      ∃ f : Fin d → Fin 4 → Fin 3, (∀ j, f j 0 ≠ f j 1 ∧ f j 2 ≠ f j 3 ∧
        Function.Surjective (f j)) ∧
        ∀ s i, (∑ j, if f j s = i then 1 else 0) = p (u s) i := by
  constructor
  · intro h u
    have hhalf (a) (i) : 2 * p a i ≤ d := by
      have he := hr a
      rw [Fin.sum_univ_three] at he
      have h0 := h a 0
      have h1 := h a 1
      have h2 := h a 2
      fin_cases i <;> simp <;> omega
    apply (integer_boundary_coupling d (fun s => p (u s))).mp
    refine ⟨fun s => hr _,?_,?_,?_⟩
    · intro i
      have := hhalf (u 0) i
      have := hhalf (u 1) i
      omega
    · intro i
      have := hhalf (u 2) i
      have := hhalf (u 3) i
      omega
    · intro i
      rw [Fin.sum_univ_four]
      have := h (u 0) i
      have := h (u 1) i
      have := h (u 2) i
      have := h (u 3) i
      omega
  intro h a i
  have he := ((integer_boundary_coupling d (fun _ => p a)).mpr (h (fun _ => a))).2.2.2 i
  simpa using he

#print axioms universal_end_shares

end
end FractionalCuts
