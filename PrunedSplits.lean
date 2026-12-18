import FreeUncross

/-!
# Prune split families with a price deficit

Remove a minimum zero-free shore and lower each price on that shore.
-/

namespace HalfCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The deficit persists if the coefficient of the split count is at most two. -/
theorem pruned_splits (e : ℕ) (he : 0 < e) (he2 : e ≤ 2)
    (M : Multiset (Finset V)) (b : V → ℕ)
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (hdef : 2 * ∑ i, b i < e * M.card) :
    ∃ r : V, ∃ c : V → ℕ, ∃ K : Multiset (Finset V),
      (2 * ∑ i, c i < e * K.card) ∧ c r = 0 ∧
      (∀ S ∈ K, S.Nonempty ∧ r ∉ S ∧ ∃ i ∈ S, c i = 0) ∧
      (∀ S ∈ K, ∀ T ∈ K, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      ∀ i j, lengthSum M i j ≤ b i + b j → lengthSum K i j ≤ c i + c j := by
  have hMne : M ≠ 0 := by
    intro h
    rw [h, Multiset.card_zero] at hdef
    omega
  obtain ⟨S₀, hS₀⟩ := Multiset.exists_mem_of_ne_zero hMne
  obtain ⟨r₀, hr₀⟩ := (hm S₀ hS₀).1
  let r : V := if h : ∃ v, b v = 0 then Classical.choose h else r₀
  have hrzero (h : ∃ v, b v = 0) : b r = 0 := by
    simp [r, h, Classical.choose_spec h]
  obtain ⟨L, hcard, hroot, hlam, hlen⟩ := laminar_reduction r M hm
  by_cases hall : ∀ S ∈ L, ∃ i ∈ S, b i = 0
  · have hz : ∃ v, b v = 0 := by
      have hLne : L ≠ 0 := by
        intro hL
        apply hMne
        apply Multiset.card_eq_zero.mp
        rw [← hcard, hL]
        rfl
      obtain ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hLne
      obtain ⟨v, _, hv⟩ := hall S hS
      exact ⟨v, hv⟩
    refine ⟨r, b, L, ?_, hrzero hz, ?_, hlam, ?_⟩
    · simpa [hcard] using hdef
    · intro S hS
      exact ⟨(hroot S hS).1, (hroot S hS).2, hall S hS⟩
    · intro i j hij
      exact (hlen i j).trans hij
  · push_neg at hall
    obtain ⟨Q, hQL, hQzero⟩ := hall
    let F : Finset (Finset V) := L.toFinset.filter fun S => ∀ i ∈ S, 0 < b i
    have hQF : Q ∈ F := by
      simp only [F, mem_filter, Multiset.mem_toFinset, hQL, true_and]
      intro i hi
      exact Nat.pos_of_ne_zero (hQzero i hi)
    obtain ⟨A, hAF, hAmin⟩ := Finset.exists_min_image F Finset.card ⟨Q, hQF⟩
    have hAL : A ∈ L := by
      exact Multiset.mem_toFinset.mp (mem_filter.mp hAF).1
    have hApos : ∀ i ∈ A, 0 < b i := (mem_filter.mp hAF).2
    let N := L.erase A
    let c : V → ℕ := fun i => if i ∈ A then b i - 1 else b i
    have hNcard : N.card + 1 = M.card := by
      rw [show N.card + 1 = L.card by exact Multiset.card_erase_add_one hAL, hcard]
    have hsum : (∑ i, c i) + A.card = ∑ i, b i := by
      have hind : (∑ i, if i ∈ A then 1 else 0) = A.card := by simp
      rw [← hind]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · have hp := hApos i hi
        simp [c, hi]
        omega
      · simp [c, hi]
    have hAcard : 0 < A.card := card_pos.mpr (hroot A hAL).1
    have hdef' : 2 * ∑ i, c i < e * N.card := by
      rw [← hsum, ← hNcard, mul_add] at hdef
      have heq : e = 1 ∨ e = 2 := by omega
      rcases heq with rfl | rfl <;> omega
    have hNm : ∀ S ∈ N, S.Nonempty ∧ S ≠ univ := by
      intro S hS
      have hSL : S ∈ L := Multiset.mem_of_mem_erase hS
      refine ⟨(hroot S hSL).1, ?_⟩
      intro hSu
      exact (hroot S hSL).2 (by rw [hSu]; simp)
    obtain ⟨r', d, K, hKd, hdr, hKroot, hKlam, hKaff⟩ :=
      pruned_splits e he he2 N c hNm hdef'
    refine ⟨r', d, K, hKd, hdr, hKroot, hKlam, ?_⟩
    intro i j hij
    apply hKaff i j
    have hLij : lengthSum L i j ≤ b i + b j := (hlen i j).trans hij
    have hcons : lengthSum L i j = across A i j + lengthSum N i j := by
      rw [← Multiset.cons_erase hAL, lengthSum_cons]
    have hinside {u v : V} (hu : u ∈ A) (hv : v ∈ A) : lengthSum N u v = 0 := by
      unfold lengthSum
      apply Multiset.sum_eq_zero
      intro z hz
      obtain ⟨T, hTN, rfl⟩ := Multiset.mem_map.mp hz
      have hTL : T ∈ L := Multiset.mem_of_mem_erase hTN
      rcases hlam A hAL T hTL with hdisj | hAT | hTA
      · have huT : u ∉ T := fun h => Finset.disjoint_left.mp hdisj hu h
        have hvT : v ∉ T := fun h => Finset.disjoint_left.mp hdisj hv h
        simp [across, huT, hvT]
      · simp [across, hAT hu, hAT hv]
      · have hTF : T ∈ F := by
          simp only [F, mem_filter, Multiset.mem_toFinset, hTL, true_and]
          intro w hw
          exact hApos w (hTA hw)
        have hcardle : A.card ≤ T.card := hAmin T hTF
        have hEq : T = A := Finset.eq_of_subset_of_card_le hTA hcardle
        simp [hEq, across, hu, hv]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · rw [hinside hi hj]
      simp [c, hi, hj]
    · have hacross : across A i j = 1 := by simp [across, hi, hj]
      rw [hcons, hacross] at hLij
      simp [c, hi, hj, hApos i hi]
      omega
    · have hacross : across A i j = 1 := by simp [across, hi, hj]
      rw [hcons, hacross] at hLij
      simp [c, hi, hj, hApos j hj]
      omega
    · have hacross : across A i j = 0 := by simp [across, hi, hj]
      rw [hcons, hacross, zero_add] at hLij
      simpa [c, hi, hj] using hLij
termination_by M.card
decreasing_by
  change (L.erase A).card < M.card
  have he := Multiset.card_erase_lt_of_mem hAL
  omega

#print axioms pruned_splits
end
end HalfCuts
