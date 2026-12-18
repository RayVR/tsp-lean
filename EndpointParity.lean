import HeavyStar

/-!
# A joint endpoint parity obstruction
-/

namespace FractionalCuts

open Finset

/-- The exterior city at each end of the three fixed tours. -/
def endpointCity : Fin 3 → Fin 4 → Fin 4 := ![
  ![3, 3, 1, 0],
  ![0, 2, 1, 3],
  ![1, 1, 3, 2]]

/-- The required count of each label at each exterior city. -/
def endpointTarget : Fin 4 → Fin 3 → ℕ := ![
  ![0, 1, 1],
  ![2, 0, 2],
  ![0, 1, 1],
  ![2, 2, 0]]

/-- Each pair of ends is a path, and each tour uses all three labels. -/
def ValidEndpointAssignment (f : Fin 3 → Fin 4 → Fin 3) : Prop :=
  ∀ j, f j 0 ≠ f j 1 ∧ f j 2 ≠ f j 3 ∧ Function.Surjective (f j)

/-- Count the uses of one label at one exterior city. -/
def endpointCount (f : Fin 3 → Fin 4 → Fin 3) (v : Fin 4) (i : Fin 3) : ℕ :=
  ∑ j, ∑ s, if endpointCity j s = v ∧ f j s = i then 1 else 0

/-- Two assignments for each fixed tour. -/
def doubledEndpointAssignment : Fin 2 → Fin 3 → Fin 4 → Fin 3 := ![
  ![
    ![0, 1, 0, 2],
    ![1, 2, 0, 1],
    ![0, 2, 0, 1]],
  ![
    ![0, 1, 2, 1],
    ![2, 1, 2, 0],
    ![0, 2, 1, 2]]]

/-- The two copies satisfy each local path condition. -/
theorem doubledEndpointAssignment_valid (k : Fin 2) :
    ValidEndpointAssignment (doubledEndpointAssignment k) := by
  intro j
  fin_cases k <;> fin_cases j <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    intro i <;> fin_cases i <;> decide

/-- The counts for the two copies equal two times the specified counts. -/
theorem doubledEndpointAssignment_counts (v : Fin 4) (i : Fin 3) :
    (∑ k, endpointCount (doubledEndpointAssignment k) v i) =
      2 * endpointTarget v i := by
  fin_cases v <;> fin_cases i <;> decide

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem zero_count_of_not_two {x y : Fin 3}
    (hx : x ≠ 2) (hy : y ≠ 2) (hxy : x ≠ y) :
    (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) = 1 := by
  rcases fin3_cases x with rfl | rfl | rfl <;>
    rcases fin3_cases y with rfl | rfl | rfl <;> simp_all

private theorem zero_count_of_not_one {x y : Fin 3}
    (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) = 1 := by
  rcases fin3_cases x with rfl | rfl | rfl <;>
    rcases fin3_cases y with rfl | rfl | rfl <;> simp_all

/-- One copy of each fixed exterior tour has no valid joint assignment. -/
theorem no_endpoint_assignment :
    ¬ ∃ f : Fin 3 → Fin 4 → Fin 3,
      ValidEndpointAssignment f ∧
      ∀ v i, endpointCount f v i = endpointTarget v i := by
  rintro ⟨f, hvalid, hcount⟩
  have h00 := hcount 0 0
  have h01 := hcount 0 1
  have h10 := hcount 1 0
  have h11 := hcount 1 1
  have h20 := hcount 2 0
  have h21 := hcount 2 1
  have h30 := hcount 3 0
  have h32 := hcount 3 2
  simp only [endpointCount] at h00 h01 h10 h11 h20 h21 h30 h32
  simp_rw [Fin.sum_univ_three, Fin.sum_univ_four] at h00 h01 h10 h11 h20 h21 h30 h32
  simp [endpointCity, endpointTarget] at h00 h01 h10 h11 h20 h21 h30 h32
  rcases fin3_cases (f 0 3) with ha | ha | ha
  · simp [ha] at h00
  · have hB : f 1 0 = 2 := by
      rcases fin3_cases (f 1 0) with hB | hB | hB
      · simp [hB] at h00
      · simp [ha, hB] at h01
      · exact hB
    have hC : f 1 1 = 1 := by
      rcases fin3_cases (f 1 1) with hC | hC | hC
      · simp [hC] at h20
      · exact hC
      · exact ((hvalid 1).1 (hB.trans hC.symm)).elim
    have hD : f 2 3 = 2 := by
      rcases fin3_cases (f 2 3) with hD | hD | hD
      · simp [hD] at h20
      · simp [hC, hD] at h21
      · exact hD
    have hE : f 0 2 = 2 := by
      obtain ⟨s, hs⟩ := (hvalid 0).2.2 (2 : Fin 3)
      fin_cases s
      · change f 0 0 = 2 at hs; simp [hs] at h32
      · change f 0 1 = 2 at hs; simp [hs] at h32
      · change f 0 2 = 2 at hs; exact hs
      · change f 0 3 = 2 at hs; simp [ha] at hs
    have hL : f 2 2 = 1 := by
      obtain ⟨s, hs⟩ := (hvalid 2).2.2 (1 : Fin 3)
      fin_cases s
      · change f 2 0 = 1 at hs; simp [hs] at h11
      · change f 2 1 = 1 at hs; simp [hs] at h11
      · change f 2 2 = 1 at hs; exact hs
      · change f 2 3 = 1 at hs; simp [hD] at hs
    have hI2 : f 0 0 ≠ 2 := by intro h; simp [h] at h32
    have hJ2 : f 0 1 ≠ 2 := by intro h; simp [h] at h32
    have hK2 : f 1 3 ≠ 2 := by intro h; simp [h] at h32
    have hIJ := zero_count_of_not_two hI2 hJ2 (hvalid 0).1
    have hK : f 1 3 = 0 := by
      have hk0 : (if f 1 3 = 0 then 1 else 0) = 1 := by
        simp [hL] at h30
        omega
      simpa using hk0
    have hF : f 1 2 = 2 := by
      rcases fin3_cases (f 1 2) with hF | hF | hF
      · exact ((hvalid 1).2.1 (hF.trans hK.symm)).elim
      · simp [hF] at h11
      · exact hF
    have hG1 : f 2 0 ≠ 1 := by intro h; simp [h] at h11
    have hH1 : f 2 1 ≠ 1 := by intro h; simp [h] at h11
    have hGH := zero_count_of_not_one hG1 hH1 (hvalid 2).1
    simp [hE, hF] at h10
    omega
  · have hB : f 1 0 = 1 := by
      rcases fin3_cases (f 1 0) with hB | hB | hB
      · simp [hB] at h00
      · exact hB
      · simp [ha, hB] at h01
    have hC : f 1 1 = 2 := by
      rcases fin3_cases (f 1 1) with hC | hC | hC
      · simp [hC] at h20
      · exact ((hvalid 1).1 (hB.trans hC.symm)).elim
      · exact hC
    have hD : f 2 3 = 1 := by
      rcases fin3_cases (f 2 3) with hD | hD | hD
      · simp [hD] at h20
      · exact hD
      · simp [hC, hD] at h21
    have hE : f 0 2 = 0 := by
      rcases fin3_cases (f 0 2) with hE | hE | hE
      · exact hE
      · simp [hE] at h11
      · exact ((hvalid 0).2.1 (hE.trans ha.symm)).elim
    have hL : f 2 2 = 0 := by
      rcases fin3_cases (f 2 2) with hL | hL | hL
      · exact hL
      · exact ((hvalid 2).2.1 (hL.trans hD.symm)).elim
      · simp [hL] at h32
    have hI2 : f 0 0 ≠ 2 := by intro h; simp [h] at h32
    have hJ2 : f 0 1 ≠ 2 := by intro h; simp [h] at h32
    have hK2 : f 1 3 ≠ 2 := by intro h; simp [h] at h32
    have hIJ := zero_count_of_not_two hI2 hJ2 (hvalid 0).1
    have hK : f 1 3 = 1 := by
      have hk0 : (if f 1 3 = 0 then 1 else 0) = 0 := by
        simp [hL] at h30
        omega
      rcases fin3_cases (f 1 3) with hK | hK | hK
      · simp [hK] at hk0
      · exact hK
      · exact (hK2 hK).elim
    have hF : f 1 2 = 0 := by
      obtain ⟨s, hs⟩ := (hvalid 1).2.2 (0 : Fin 3)
      fin_cases s
      · change f 1 0 = 0 at hs; simp [hB] at hs
      · change f 1 1 = 0 at hs; simp [hC] at hs
      · change f 1 2 = 0 at hs; exact hs
      · change f 1 3 = 0 at hs; simp [hK] at hs
    have hG1 : f 2 0 ≠ 1 := by intro h; simp [h] at h11
    have hH1 : f 2 1 ≠ 1 := by intro h; simp [h] at h11
    have hG0 : f 2 0 ≠ 0 := by
      intro h
      simp [hE, hF, h] at h10
    have hH0 : f 2 1 ≠ 0 := by
      intro h
      simp [hE, hF, h] at h10
    rcases fin3_cases (f 2 0) with hG | hG | hG
    · exact hG0 hG
    · exact hG1 hG
    · rcases fin3_cases (f 2 1) with hH | hH | hH
      · exact hH0 hH
      · exact hH1 hH
      · exact ((hvalid 2).1 (hG.trans hH.symm)).elim

/-- Two copies of the table have a solution. One copy has none. -/
theorem endpoint_assignment_period_two :
    (¬ ∃ f : Fin 3 → Fin 4 → Fin 3,
      ValidEndpointAssignment f ∧
      ∀ v i, endpointCount f v i = endpointTarget v i) ∧
    ∃ f : Fin 2 → Fin 3 → Fin 4 → Fin 3,
      (∀ k, ValidEndpointAssignment (f k)) ∧
      ∀ v i, (∑ k, endpointCount (f k) v i) = 2 * endpointTarget v i := by
  exact ⟨no_endpoint_assignment,
    ⟨doubledEndpointAssignment, doubledEndpointAssignment_valid,
      doubledEndpointAssignment_counts⟩⟩

/-- Each positive triple at a city with two heavy edges contains one of those edges.
The given budgets thus force zero weight on the internal triple. -/
theorem endpoint_target_excludes_triple {V : Type} [Fintype V] [DecidableEq V]
    (hn : 4 ≤ Fintype.card V) {U : V → V → V → ℝ} (hu : TripleWeights U)
    (a : Fin 3 → V) (b : Fin 4 → V) (hb : Function.Injective b)
    (hd : ∀ i j, a i ≠ b j)
    (hm : ∀ j i, 3 * used U (a i) (b j) = (endpointTarget j i : ℝ)) :
    U (a 0) (a 1) (a 2) = 0 := by
  have h1 := hm 1 0
  have h3 := hm 3 0
  rw [show endpointTarget 1 0 = 2 by rfl,Nat.cast_ofNat] at h1
  rw [show endpointTarget 3 0 = 2 by rfl,Nat.cast_ofNat] at h3
  exact (hu.heavy_pair hn (v := a 0) (a := b 1) (b := b 3)
    (by linarith) (by linarith) (hb.ne (by decide))).2 _ (hd _ _) (hd _ _) _ (hd _ _) (hd _ _)

#print axioms endpoint_target_excludes_triple
#print axioms no_endpoint_assignment
#print axioms doubledEndpointAssignment_counts
#print axioms endpoint_assignment_period_two

end FractionalCuts
