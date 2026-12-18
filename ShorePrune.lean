import FreeUncross

/-!
# Rooted pruning in one shore

Uncrossing first makes the split family laminar. Pruning then removes each
minimal split that has no zero-price vertex.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem prune_laminar (r : V) (A : Finset V) (hrA : r ∉ A) :
    ∀ (K : Multiset (Finset V)) (b : V → ℕ),
      (∀ S ∈ K, S.Nonempty ∧ S ⊆ A) →
      (∀ S ∈ K, ∀ T ∈ K, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) →
      (∀ i ∉ A, b i = 0) →
      ∃ L : Multiset (Finset V), ∃ c : V → ℕ,
        (∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, c i = 0) ∧
        (∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
        L.card ≤ K.card ∧
        (∑ i ∈ A, c i) + K.card ≤ (∑ i ∈ A, b i) + L.card ∧
        (∀ i ∉ A, c i = 0) ∧
        (∀ i ∈ A, lengthSum L r i + b i = lengthSum K r i + c i) ∧
        ∀ i ∈ A, ∀ j ∈ A,
          lengthSum K i j ≤ b i + b j → lengthSum L i j ≤ c i + c j := by
  intro K b hK hlam hb0
  by_cases hall : ∀ S ∈ K, ∃ i ∈ S, b i = 0
  · refine ⟨K, b, ?_, hlam, le_rfl, by omega, hb0, ?_, ?_⟩
    · intro S hS
      exact ⟨(hK S hS).1, (hK S hS).2, hall S hS⟩
    · intro i _
      rfl
    · intro i _ j _ hij
      exact hij
  · push_neg at hall
    obtain ⟨Q, hQK, hQzero⟩ := hall
    let F : Finset (Finset V) := K.toFinset.filter fun S => ∀ i ∈ S, 0 < b i
    have hQF : Q ∈ F := by
      simp only [F, mem_filter, Multiset.mem_toFinset, hQK, true_and]
      intro i hi
      exact Nat.pos_of_ne_zero (hQzero i hi)
    obtain ⟨B, hBF, hBmin⟩ := Finset.exists_min_image F Finset.card ⟨Q, hQF⟩
    have hBK : B ∈ K := Multiset.mem_toFinset.mp (mem_filter.mp hBF).1
    have hBpos : ∀ i ∈ B, 0 < b i := (mem_filter.mp hBF).2
    have hBdata := hK B hBK
    let N := K.erase B
    let d : V → ℕ := fun i => if i ∈ B then b i - 1 else b i
    have hNK : N ≤ K := Multiset.erase_le B K
    have hNdata : ∀ S ∈ N, S.Nonempty ∧ S ⊆ A := by
      intro S hS
      exact hK S (Multiset.mem_of_le hNK hS)
    have hNlam : ∀ S ∈ N, ∀ T ∈ N, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
      intro S hS T hT
      exact hlam S (Multiset.mem_of_le hNK hS) T (Multiset.mem_of_le hNK hT)
    have hd0 : ∀ i ∉ A, d i = 0 := by
      intro i hi
      have hiB : i ∉ B := fun hiB => hi (hBdata.2 hiB)
      simp [d, hiB, hb0 i hi]
    have hNcard : N.card + 1 = K.card := Multiset.card_erase_add_one hBK
    have hsum : (∑ i ∈ A, d i) + B.card = ∑ i ∈ A, b i := by
      have hcount : (∑ i ∈ A, if i ∈ B then 1 else 0) = B.card := by
        simp [sum_ite, filter_mem_eq_inter, inter_eq_right.mpr hBdata.2]
      rw [← hcount, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      by_cases hiB : i ∈ B
      · have hp := hBpos i hiB
        simp [d, hiB]
        omega
      · simp [d, hiB]
    have hBcard : 0 < B.card := card_pos.mpr hBdata.1
    obtain ⟨L, c, hLdata, hLlam, hLcard, hbudget, hc0, hheight, hafford⟩ :=
      prune_laminar r A hrA N d hNdata hNlam hd0
    refine ⟨L, c, hLdata, hLlam, ?_, ?_, hc0, ?_, ?_⟩
    · omega
    · omega
    · intro i hi
      have hrec := hheight i hi
      have hdecomp : lengthSum K r i = across B r i + lengthSum N r i := by
        rw [← Multiset.cons_erase hBK, lengthSum_cons]
      have hrB : r ∉ B := fun hrB => hrA (hBdata.2 hrB)
      by_cases hiB : i ∈ B
      · have hacross : across B r i = 1 := by simp [across, hrB, hiB]
        have hbpred : b i - 1 + 1 = b i := Nat.sub_add_cancel (hBpos i hiB)
        rw [hdecomp, hacross]
        simp [d, hiB, hBpos i hiB] at hrec
        omega
      · have hacross : across B r i = 0 := by simp [across, hrB, hiB]
        rw [hdecomp, hacross, zero_add]
        simpa [d, hiB] using hrec
    · intro i hi j hj hij
      apply hafford i hi j hj
      have hdecomp : lengthSum K i j = across B i j + lengthSum N i j := by
        rw [← Multiset.cons_erase hBK, lengthSum_cons]
      have hinside {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
          lengthSum N u v = 0 := by
        unfold lengthSum
        apply Multiset.sum_eq_zero
        intro z hz
        obtain ⟨T, hTN, rfl⟩ := Multiset.mem_map.mp hz
        have hTK : T ∈ K := Multiset.mem_of_mem_erase hTN
        rcases hlam B hBK T hTK with hdisj | hBT | hTB
        · have huT : u ∉ T := fun h => Finset.disjoint_left.mp hdisj hu h
          have hvT : v ∉ T := fun h => Finset.disjoint_left.mp hdisj hv h
          simp [across, huT, hvT]
        · simp [across, hBT hu, hBT hv]
        · have hTF : T ∈ F := by
            simp only [F, mem_filter, Multiset.mem_toFinset, hTK, true_and]
            intro w hw
            exact hBpos w (hTB hw)
          have hcardle : B.card ≤ T.card := hBmin T hTF
          have hEq : T = B := Finset.eq_of_subset_of_card_le hTB hcardle
          simp [hEq, across, hu, hv]
      by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
      · rw [hinside hiB hjB]
        simp [d, hiB, hjB]
      · have hacross : across B i j = 1 := by simp [across, hiB, hjB]
        rw [hdecomp, hacross] at hij
        simp [d, hiB, hjB, hBpos i hiB]
        omega
      · have hacross : across B i j = 1 := by simp [across, hiB, hjB]
        rw [hdecomp, hacross] at hij
        simp [d, hiB, hjB, hBpos j hjB]
        omega
      · have hacross : across B i j = 0 := by simp [across, hiB, hjB]
        rw [hdecomp, hacross, zero_add] at hij
        simpa [d, hiB, hjB] using hij
termination_by K _ => K.card
decreasing_by
  change (K.erase B).card < K.card
  exact Multiset.card_erase_lt_of_mem hBK

/-- A laminar input preserves each rooted height minus its price. -/
theorem shore_prune_laminar (r : V) (A : Finset V) (hrA : r ∉ A)
    (M : Multiset (Finset V)) (b : V → ℕ)
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ⊆ A)
    (hlam : ∀ S ∈ M, ∀ T ∈ M, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hb : ∀ i ∈ A, b i ≤ lengthSum M r i) :
    ∃ L : Multiset (Finset V), ∃ c : V → ℕ,
      (∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, c i = 0) ∧
      (∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      L.card ≤ M.card ∧
      (∑ i ∈ A, c i) + M.card ≤ (∑ i ∈ A, b i) + L.card ∧
      (∀ i ∉ A, c i = 0) ∧
      (∀ i ∈ A, lengthSum L r i + b i = lengthSum M r i + c i) ∧
      (∀ i ∈ A, c i ≤ lengthSum L r i) ∧
      ∀ i ∈ A, ∀ j ∈ A,
        lengthSum M i j ≤ b i + b j → lengthSum L i j ≤ c i + c j := by
  let b₀ : V → ℕ := fun i => if i ∈ A then b i else 0
  have hb₀ : ∀ i ∉ A, b₀ i = 0 := by
    intro i hi
    simp [b₀, hi]
  obtain ⟨L, c, hLdata, hLlam, hLcard, hbudget, hc0, hheight, hafford⟩ :=
    prune_laminar r A hrA M b₀ hm hlam hb₀
  refine ⟨L, c, hLdata, hLlam, hLcard, ?_, hc0, ?_, ?_, ?_⟩
  · simpa [b₀] using hbudget
  · intro i hi
    simpa [b₀, hi] using hheight i hi
  · intro i hi
    have he := hheight i hi
    have hbi := hb i hi
    simp only [b₀, hi, if_true] at he
    omega
  · intro i hi j hj hij
    apply hafford i hi j hj
    simpa [b₀, hi, hj] using hij

theorem shore_prune (r : V) (A : Finset V) (hrA : r ∉ A)
    (M : Multiset (Finset V)) (b : V → ℕ)
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ⊆ A)
    (hb : ∀ i ∈ A, b i ≤ lengthSum M r i) :
    ∃ L : Multiset (Finset V), ∃ c : V → ℕ,
      (∀ S ∈ L, S.Nonempty ∧ S ⊆ A ∧ ∃ i ∈ S, c i = 0) ∧
      (∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      L.card ≤ M.card ∧
      (∑ i ∈ A, c i) + M.card ≤ (∑ i ∈ A, b i) + L.card ∧
      (∀ i ∉ A, c i = 0) ∧
      (∀ i ∈ A, lengthSum L r i + b i = lengthSum M r i + c i) ∧
      (∀ i ∈ A, c i ≤ lengthSum L r i) ∧
      ∀ i ∈ A, ∀ j ∈ A,
        lengthSum M i j ≤ b i + b j → lengthSum L i j ≤ c i + c j := by
  have hroot : ∀ S ∈ M, S.Nonempty ∧ r ∉ S := by
    intro S hS
    have hdata := hm S hS
    exact ⟨hdata.1, fun hrS => hrA (hdata.2 hrS)⟩
  obtain ⟨K, hKcard, hKroot, hKlam, hkr, _, hlen⟩ := uncross r M hroot
  have hKshore : ∀ S ∈ K, S.Nonempty ∧ S ⊆ A := by
    intro S hS
    refine ⟨(hKroot S hS).1, ?_⟩
    intro i hiS
    by_contra hiA
    have hMzero : lengthSum M r i = 0 := by
      unfold lengthSum
      apply Multiset.sum_eq_zero
      intro z hz
      obtain ⟨T, hTM, rfl⟩ := Multiset.mem_map.mp hz
      have hT := hm T hTM
      have hrT : r ∉ T := fun hrT => hrA (hT.2 hrT)
      have hiT : i ∉ T := fun hiT => hiA (hT.2 hiT)
      simp [across, hrT, hiT]
    have hpos : 1 ≤ lengthSum K r i := by
      obtain ⟨N, hKN⟩ := Multiset.exists_cons_of_mem hS
      rw [hKN, lengthSum_cons]
      have hrS := (hKroot S hS).2
      simp [across, hrS, hiS]
    have hle := hlen r i
    rw [hMzero] at hle
    omega
  obtain ⟨L,c,hLdata,hLlam,hLcard,hbudget,hc0,hheight,hc,hafford⟩ :=
    shore_prune_laminar r A hrA K b hKshore hKlam
      (fun i hi => (hb i hi).trans_eq (hkr i).symm)
  refine ⟨L,c,hLdata,hLlam,hLcard.trans_eq hKcard,by rwa [hKcard] at hbudget,
    hc0,?_,hc,fun i hi j hj hij => hafford i hi j hj ((hlen i j).trans hij)⟩
  intro i hi
  rw [hheight i hi,hkr]

#print axioms shore_prune
#print axioms shore_prune_laminar

end

end HalfCuts
