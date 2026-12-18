import PhaseLower

/-!
# Induced matching prices

Three cuts at each separated pair give a metric objective lower bound.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A large-cut bound strengthens the price from separated endpoint pairs. -/
theorem SubtourFeasible.induced_price_of_large_cut
    {J : Type} [Fintype J] [DecidableEq J]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (d : V → V → ℕ)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (A B : J → V) (hcard : 2 ≤ Fintype.card J)
    (b : ℝ)
    (hlarge : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → b ≤ cutWeight x S)
    (hpairs : ∀ i, 1 ≤ d (A i) (B i))
    (hAA : ∀ i j, i ≠ j → 2 ≤ d (A i) (A j))
    (hAB : ∀ i j, i ≠ j → 2 ≤ d (A i) (B j))
    (hBA : ∀ i j, i ≠ j → 2 ≤ d (B i) (A j))
    (hBB : ∀ i j, i ≠ j → 2 ≤ d (B i) (B j)) :
    (2 + b / 2) * (Fintype.card J : ℝ) ≤
      objective (fun u v ↦ (d u v : ℝ)) x := by
  let Z (a : V) := Finset.univ.filter fun v ↦ d a v = 0
  let P (i : J) := Z (A i) ∪ Z (B i)
  let charge (i : J) (u v : V) :=
    (delta (Z (A i)) u v + delta (Z (B i)) u v + delta (P i) u v) / 2
  have hZ (a v : V) : v ∈ Z a ↔ d a v = 0 := by simp [Z]
  have hz (a u v : V) (huv : d u v = 0) : d a u = d a v := by
    have h₁ := ht a u v
    have h₂ := ht a v u
    rw [hs v u, huv, add_zero] at h₂
    rw [huv, add_zero] at h₁
    omega
  have htransport (a b u v : V) (hau : d a u = 0) (hbv : d b v = 0) :
      d u v = d a b := by
    have hua : d u a = 0 := by rw [hs]; exact hau
    have hvb : d v b = 0 := by rw [hs]; exact hbv
    calc
      d u v = d v u := hs _ _
      _ = d v a := hz v u a hua
      _ = d a v := hs _ _
      _ = d a b := hz a v b hvb
  have hdisjoint (i : J) : Disjoint (Z (A i)) (Z (B i)) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hzero := htransport (A i) (B i) v v (hZ _ _ |>.mp hvA) (hZ _ _ |>.mp hvB)
    have hfar := hpairs i
    rw [hd] at hzero
    omega
  have hPunique (v : V) : (Finset.univ.filter fun i ↦ v ∈ P i).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_cases hij : i = j
    · exact hij
    rcases Finset.mem_union.mp hi with hi | hi <;>
      rcases Finset.mem_union.mp hj with hj | hj
    · have hzero := htransport (A i) (A j) v v (hZ _ _ |>.mp hi) (hZ _ _ |>.mp hj)
      have hfar := hAA i j hij
      rw [hd] at hzero
      omega
    · have hzero := htransport (A i) (B j) v v (hZ _ _ |>.mp hi) (hZ _ _ |>.mp hj)
      have hfar := hAB i j hij
      rw [hd] at hzero
      omega
    · have hzero := htransport (B i) (A j) v v (hZ _ _ |>.mp hi) (hZ _ _ |>.mp hj)
      have hfar := hBA i j hij
      rw [hd] at hzero
      omega
    · have hzero := htransport (B i) (B j) v v (hZ _ _ |>.mp hi) (hZ _ _ |>.mp hj)
      have hfar := hBB i j hij
      rw [hd] at hzero
      omega
  have hPcross {i j : J} (hij : i ≠ j) {u v : V}
      (hu : u ∈ P i) (hv : v ∈ P j) : 2 ≤ d u v := by
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · rw [htransport (A i) (A j) u v (hZ _ _ |>.mp hu) (hZ _ _ |>.mp hv)]
      exact hAA i j hij
    · rw [htransport (A i) (B j) u v (hZ _ _ |>.mp hu) (hZ _ _ |>.mp hv)]
      exact hAB i j hij
    · rw [htransport (B i) (A j) u v (hZ _ _ |>.mp hu) (hZ _ _ |>.mp hv)]
      exact hBA i j hij
    · rw [htransport (B i) (B j) u v (hZ _ _ |>.mp hu) (hZ _ _ |>.mp hv)]
      exact hBB i j hij
  have hcharge (i : J) (u v : V) :
      0 ≤ charge i u v ∧ charge i u v ≤ 1 := by
    have hnone (w : V) (hw : w ∈ Z (A i)) : w ∉ Z (B i) :=
      fun hw' ↦ Finset.disjoint_left.mp (hdisjoint i) hw hw'
    by_cases huA : u ∈ Z (A i)
    · have huB := hnone u huA
      by_cases hvA : v ∈ Z (A i)
      · have hvB := hnone v hvA
        simp [charge, P, delta, huA, huB, hvA, hvB]
      · by_cases hvB : v ∈ Z (B i)
        · simp [charge, P, delta, huA, huB, hvA, hvB]
        · simp [charge, P, delta, huA, huB, hvA, hvB]
    · by_cases huB : u ∈ Z (B i)
      · by_cases hvA : v ∈ Z (A i)
        · have hvB := hnone v hvA
          simp [charge, P, delta, huA, huB, hvA, hvB]
        · by_cases hvB : v ∈ Z (B i)
          · simp [charge, P, delta, huA, huB, hvA, hvB]
          · simp [charge, P, delta, huA, huB, hvA, hvB]
      · by_cases hvA : v ∈ Z (A i)
        · have hvB := hnone v hvA
          simp [charge, P, delta, huA, huB, hvA, hvB]
        · by_cases hvB : v ∈ Z (B i)
          · simp [charge, P, delta, huA, huB, hvA, hvB]
          · simp [charge, P, delta, huA, huB, hvA, hvB]
  have hsupport (i : J) (u v : V) :
      charge i u v ≤ if i ∈ (Finset.univ.filter fun k ↦ u ∈ P k) ∪
          (Finset.univ.filter fun k ↦ v ∈ P k) then 1 else 0 := by
    by_cases hi : i ∈ (Finset.univ.filter fun k ↦ u ∈ P k) ∪
        (Finset.univ.filter fun k ↦ v ∈ P k)
    · simpa [hi] using (hcharge i u v).2
    · have huP : u ∉ P i := by
        intro h
        apply hi
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hvP : v ∉ P i := by
        intro h
        apply hi
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have huA : u ∉ Z (A i) := fun h ↦ huP (Finset.mem_union_left _ h)
      have huB : u ∉ Z (B i) := fun h ↦ huP (Finset.mem_union_right _ h)
      have hvA : v ∉ Z (A i) := fun h ↦ hvP (Finset.mem_union_left _ h)
      have hvB : v ∉ Z (B i) := fun h ↦ hvP (Finset.mem_union_right _ h)
      simp [hi, charge, delta, huA, huB, hvA, hvB, huP, hvP]
  have hpoint (u v : V) : (∑ i, charge i u v) ≤ d u v := by
    let Iu := Finset.univ.filter fun i ↦ u ∈ P i
    let Iv := Finset.univ.filter fun i ↦ v ∈ P i
    have hsum : (∑ i, charge i u v) ≤ ((Iu ∪ Iv).card : ℝ) := by
      calc
        (∑ i, charge i u v) ≤
            ∑ i, if i ∈ Iu ∪ Iv then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun i _ ↦ hsupport i u v
        _ = ((Iu ∪ Iv).card : ℝ) := by
          have hfilter : Finset.univ.filter (fun i ↦ i ∈ Iu ∪ Iv) = Iu ∪ Iv := by
            ext i
            simp
          simp only [Finset.sum_boole, hfilter]
    have huCard : Iu.card ≤ 1 := hPunique u
    have hvCard : Iv.card ≤ 1 := hPunique v
    by_cases huv : d u v = 0
    · have hzero : ∀ i, charge i u v = 0 := by
        intro i
        have hAu : d (A i) u = d (A i) v := hz _ _ _ huv
        have hBu : d (B i) u = d (B i) v := hz _ _ _ huv
        simp [charge, delta, P, hZ, hAu, hBu]
      simp [hzero, huv]
    by_cases huv2 : 2 ≤ d u v
    · have hcardUnion : (Iu ∪ Iv).card ≤ 2 := by
        calc
          (Iu ∪ Iv).card ≤ Iu.card + Iv.card := Finset.card_union_le Iu Iv
          _ ≤ 2 := by omega
      exact hsum.trans (by exact_mod_cast hcardUnion.trans huv2)
    · have hcardUnion : (Iu ∪ Iv).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        rcases Finset.mem_union.mp hi with hi | hi <;>
          rcases Finset.mem_union.mp hj with hj | hj
        · exact Finset.card_le_one.mp huCard i hi j hj
        · by_cases hij : i = j
          · exact hij
          · have hi' : u ∈ P i := by simpa only [Iu, Finset.mem_filter,
                Finset.mem_univ, true_and] using hi
            have hj' : v ∈ P j := by simpa only [Iv, Finset.mem_filter,
                Finset.mem_univ, true_and] using hj
            have := hPcross hij hi' hj'
            omega
        · by_cases hij : i = j
          · exact hij
          · have hi' : v ∈ P i := by simpa only [Iv, Finset.mem_filter,
                Finset.mem_univ, true_and] using hi
            have hj' : u ∈ P j := by simpa only [Iu, Finset.mem_filter,
                Finset.mem_univ, true_and] using hj
            have := hPcross (Ne.symm hij) hj' hi'
            omega
        · exact Finset.card_le_one.mp hvCard i hi j hj
      have hone : d u v = 1 := by omega
      exact hsum.trans (by exact_mod_cast hcardUnion.trans_eq hone.symm)
  have hlower (i : J) : 2 + b / 2 ≤ objective (charge i) x := by
    obtain ⟨j, hij⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) i
    have hZA : 2 ≤ cutWeight x (Z (A i)) := by
      apply hx.subtour
      · exact ⟨A i, hZ _ _ |>.mpr (hd _)⟩
      · intro heq
        have : B i ∈ Z (A i) := heq.symm ▸ Finset.mem_univ _
        have hzero := hZ _ _ |>.mp this
        have hfar := hpairs i
        omega
    have hZB : 2 ≤ cutWeight x (Z (B i)) := by
      apply hx.subtour
      · exact ⟨B i, hZ _ _ |>.mpr (hd _)⟩
      · intro heq
        have : A i ∈ Z (B i) := heq.symm ▸ Finset.mem_univ _
        have hz' := hZ _ _ |>.mp this
        have hfar := hpairs i
        rw [hs] at hz'
        omega
    have hABne : A i ≠ B i := by
      intro heq
      have hfar := hpairs i
      rw [heq, hd] at hfar
      omega
    have hPcard : 2 ≤ (P i).card := by
      exact Finset.one_lt_card.mpr ⟨A i,
        Finset.mem_union_left _ (hZ _ _ |>.mpr (hd _)), B i,
        Finset.mem_union_right _ (hZ _ _ |>.mpr (hd _)), hABne⟩
    have hij' : i ≠ j := Ne.symm hij
    have hAj : A j ∉ P i := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · have hz' := hZ _ _ |>.mp h
        have hfar := hAA i j hij'
        omega
      · have hz' := hZ _ _ |>.mp h
        have hfar := hBA i j hij'
        omega
    have hBj : B j ∉ P i := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · have hz' := hZ _ _ |>.mp h
        have hfar := hAB i j hij'
        omega
      · have hz' := hZ _ _ |>.mp h
        have hfar := hBB i j hij'
        omega
    have hABjne : A j ≠ B j := by
      intro heq
      have hfar := hpairs j
      rw [heq, hd] at hfar
      omega
    have hPcomplCard : 2 ≤ (P i)ᶜ.card := by
      exact Finset.one_lt_card.mpr ⟨A j, by simp [hAj], B j, by simp [hBj], hABjne⟩
    have hP : b ≤ cutWeight x (P i) := hlarge (P i) hPcard hPcomplCard
    have hZA' := objective_delta hx.symm (Z (A i))
    have hZB' := objective_delta hx.symm (Z (B i))
    have hP' := objective_delta hx.symm (P i)
    unfold charge
    rw [show (fun u v ↦ (delta (Z (A i)) u v + delta (Z (B i)) u v +
        delta (P i) u v) / 2) = fun u v ↦
          (1 / 2 : ℝ) * (delta (Z (A i)) u v + delta (Z (B i)) u v + delta (P i) u v) by
      funext u v; ring,
      objective_mul, objective_add, objective_add, hZA', hZB', hP']
    linarith
  calc
    (2 + b / 2) * (Fintype.card J : ℝ) = ∑ i : J, (2 + b / 2 : ℝ) := by
      simp
      ring
    _ ≤ ∑ i, objective (charge i) x := Finset.sum_le_sum fun i _ ↦ hlower i
    _ = objective (fun u v ↦ ∑ i, charge i u v) x := by rw [objective_sum]
    _ ≤ objective (fun u v ↦ (d u v : ℝ)) x :=
      HalfCuts.objective_mono hx hpoint

/-- Separated endpoint pairs charge three units for each index. -/
theorem SubtourFeasible.induced_price {J : Type} [Fintype J] [DecidableEq J]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (d : V → V → ℕ)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (A B : J → V) (hcard : 2 ≤ Fintype.card J)
    (hpairs : ∀ i, 1 ≤ d (A i) (B i))
    (hAA : ∀ i j, i ≠ j → 2 ≤ d (A i) (A j))
    (hAB : ∀ i j, i ≠ j → 2 ≤ d (A i) (B j))
    (hBA : ∀ i j, i ≠ j → 2 ≤ d (B i) (A j))
    (hBB : ∀ i j, i ≠ j → 2 ≤ d (B i) (B j)) :
    3 * (Fintype.card J : ℝ) ≤
      objective (fun u v ↦ (d u v : ℝ)) x := by
  convert hx.induced_price_of_large_cut d hs hd ht A B hcard 2
    (fun S hS hSc ↦ hx.subtour S (Finset.card_pos.mp (by omega))
      (fun h ↦ by rw [h, Finset.compl_univ] at hSc; simp at hSc))
    hpairs hAA hAB hBA hBB using 1
  ring

#print axioms SubtourFeasible.induced_price_of_large_cut
#print axioms SubtourFeasible.induced_price

end

end FractionalCuts
