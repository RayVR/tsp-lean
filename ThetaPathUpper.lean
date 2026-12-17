import StretchRails
import ThetaUpper

/-!
# Path upper bound on two stretched rails

This file gives a Hamilton path between the endpoints of the fixed third rail.
-/

namespace ThetaPathUpper

open Finset

noncomputable section

/-- A path on the two rails attains the lower bound. -/
theorem exists_path_cost {V : Type*} [Fintype V] [DecidableEq V]
    (h : ℕ) (hh : 3 ≤ h) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h)
    (hcover : ∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h →
      ∃ v, lane v = i ∧ pos v = j)
    (hlineTwo : ∀ v, lane v = 2 → pos v = 0 ∨ pos v = h)
    (huni : StretchRails.InteriorUnique h lane pos)
    (s t : V) (hs : lane s = 2 ∧ pos s = 0)
    (ht : lane t = 2 ∧ pos t = h) :
    ∃ l, (s :: (l ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (l ++ [t])) ∧
      TSPRealTours.pathCost (StretchRails.graphDist h lane pos) s l t =
        (Fintype.card V : ℝ) + h - 4 := by
  let c := ThetaUpper.graphCost h lane pos
  let rail : Fin 2 → Fin 3 := fun i => Fin.castLE (by omega) i
  have rail_ne_two : ∀ i, rail i ≠ 2 := by
    intro i hi
    have := congrArg Fin.val hi
    simp [rail] at this
    omega
  let pt : Fin 2 → ℕ → V := fun i j =>
    Classical.choose (hcover (rail i) (rail_ne_two i)
      (min j h) (Nat.min_le_right j h))
  have pt_lane : ∀ i j, lane (pt i j) = rail i := fun i j =>
    (Classical.choose_spec (hcover (rail i) (rail_ne_two i)
      (min j h) (Nat.min_le_right j h))).1
  have pt_pos : ∀ i j, j ≤ h → pos (pt i j) = j := fun i j hj =>
    (Classical.choose_spec (hcover (rail i) (rail_ne_two i)
      (min j h) (Nat.min_le_right j h))).2.trans (Nat.min_eq_left hj)
  let leftSet : Finset V := univ.filter (fun v => pos v = 0)
  let rightSet : Finset V := univ.filter (fun v => pos v = h)
  let P : V := pt 1 1
  let L : V := pt 0 0
  let Ltail : List V := ((leftSet.erase s).erase L).toList
  let R : V := pt 0 h
  let R1 : V := pt 1 h
  let Rtail : List V := (((rightSet.erase R).erase R1).erase t).toList
  let f0 : ℕ → V := fun k => pt 0 (k + 1)
  let f1 : ℕ → V := fun k => pt 1 (h - 1 - k)
  let b2 : List V := L :: Ltail
  let b3 : List V := f0 0 :: ThetaUpper.chain (V := V) f0 (h - 2)
  let b5 : List V := f1 0 :: ThetaUpper.chain (V := V) f1 (h - 3)
  let b6 : List V := R1 :: Rtail
  let l : List V := P :: (b2 ++ (b3 ++ (R :: (b5 ++ b6))))
  have hs_ne_t : s ≠ t := by
    intro hst
    subst t
    omega
  have hP_pos : pos P = 1 := pt_pos 1 1 (by omega)
  have hP_lane : lane P = 1 := pt_lane 1 1
  have hL_pos : pos L = 0 := pt_pos 0 0 (by omega)
  have hL_lane : lane L = 0 := pt_lane 0 0
  have hL_ne_s : L ≠ s := by
    intro heq
    have := congrArg lane heq
    rw [hL_lane,hs.1] at this
    exact absurd this (by decide)
  have hR_pos : pos R = h := pt_pos 0 h le_rfl
  have hR_lane : lane R = 0 := pt_lane 0 h
  have hR1_pos : pos R1 = h := pt_pos 1 h le_rfl
  have hR1_lane : lane R1 = 1 := pt_lane 1 h
  have hR1_ne_R : R1 ≠ R := by
    intro heq
    have hx := congrArg lane heq
    rw [hR1_lane,hR_lane] at hx
    exact absurd hx (by decide)
  have hR_ne_t : R ≠ t := by
    intro heq
    have hx := congrArg lane heq
    rw [hR_lane,ht.1] at hx
    exact absurd hx (by decide)
  have hR1_ne_t : R1 ≠ t := by
    intro heq
    have hx := congrArg lane heq
    rw [hR1_lane,ht.1] at hx
    exact absurd hx (by decide)
  have hLtail_pos : ∀ v ∈ Ltail, pos v = 0 := by
    intro v hv
    have hv' := mem_toList.mp hv
    simp only [leftSet,mem_erase,mem_filter,mem_univ,true_and] at hv'
    exact hv'.2.2
  have hRtail_pos : ∀ v ∈ Rtail, pos v = h := by
    intro v hv
    have hv' := mem_toList.mp hv
    simp only [rightSet,mem_erase,mem_filter,mem_univ,true_and] at hv'
    exact hv'.2.2.2
  have hb2_nd : b2.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,nodup_toList _⟩
    intro hm
    exact (mem_erase.mp (mem_toList.mp hm)).1 rfl
  have hb3_nd : b3.Nodup := by
    rw [show b3 = (List.range (h - 2 + 1)).map f0 from
      ThetaUpper.cons_chain_eq_map f0 (h - 2)]
    refine List.nodup_range.map_on ?_
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have hp := congrArg pos hij
    rw [pt_pos 0 (i + 1) (by omega),pt_pos 0 (j + 1) (by omega)] at hp
    omega
  have hb5_nd : b5.Nodup := by
    rw [show b5 = (List.range (h - 3 + 1)).map f1 from
      ThetaUpper.cons_chain_eq_map f1 (h - 3)]
    refine List.nodup_range.map_on ?_
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have hp := congrArg pos hij
    rw [pt_pos 1 (h - 1 - i) (by omega),pt_pos 1 (h - 1 - j) (by omega)] at hp
    omega
  have hb6_nd : b6.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,nodup_toList _⟩
    intro hm
    exact (mem_erase.mp (mem_erase.mp (mem_toList.mp hm)).2).1 rfl
  let tag : V → ℕ := fun v =>
    if v = s then 0
    else if pos v = 1 ∧ lane v = 1 then 1
    else if pos v = 0 then 2
    else if pos v = h then if v = R then 4 else if v = t then 7 else 6
    else if lane v = 0 then 3 else 5
  have htag_s : tag s = 0 := by simp [tag]
  have htag_P : tag P = 1 := by
    have hPs : P ≠ s := by
      intro heq
      have hp := congrArg pos heq
      rw [hP_pos,hs.2] at hp
      omega
    simp [tag,hPs,hP_pos,hP_lane]
  have htag_b2 : ∀ v ∈ b2, tag v = 2 := by
    intro v hv
    have hv0 : pos v = 0 := by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hL_pos
      · exact hLtail_pos v hv'
    have hvs : v ≠ s := by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hL_ne_s
      · exact (mem_erase.mp (mem_erase.mp (mem_toList.mp hv')).2).1
    simp [tag,hvs,hv0,show (0 : ℕ) ≠ 1 by decide]
  have htag_b3 : ∀ v ∈ b3, tag v = 3 := by
    intro v hv
    rw [show b3 = (List.range (h - 2 + 1)).map f0 from
      ThetaUpper.cons_chain_eq_map f0 (h - 2),List.mem_map] at hv
    obtain ⟨k,hk,rfl⟩ := hv
    rw [List.mem_range] at hk
    have hp : pos (f0 k) = k + 1 := pt_pos 0 (k + 1) (by omega)
    have hl : lane (f0 k) = 0 := pt_lane 0 (k + 1)
    have hfs : f0 k ≠ s := by intro heq; have := congrArg lane heq; simp [hl,hs.1] at this
    simp [tag,hfs,hp,hl,show (0 : Fin 3) ≠ 1 by decide,
      show k + 1 ≠ h by omega]
  have htag_R : tag R = 4 := by
    have hRs : R ≠ s := by
      intro heq
      have hp := congrArg pos heq
      rw [hR_pos,hs.2] at hp
      omega
    simp [tag,hRs,hR_ne_t,Ne.symm hR_ne_t,hR_pos,hR_lane,show h ≠ 0 by omega,
      show h ≠ 1 by omega]
  have htag_b5 : ∀ v ∈ b5, tag v = 5 := by
    intro v hv
    rw [show b5 = (List.range (h - 3 + 1)).map f1 from
      ThetaUpper.cons_chain_eq_map f1 (h - 3),List.mem_map] at hv
    obtain ⟨k,hk,rfl⟩ := hv
    rw [List.mem_range] at hk
    have hp : pos (f1 k) = h - 1 - k := pt_pos 1 (h - 1 - k) (by omega)
    have hl : lane (f1 k) = 1 := pt_lane 1 (h - 1 - k)
    have hfs : f1 k ≠ s := by
      intro heq
      have hx := congrArg pos heq
      rw [hp,hs.2] at hx
      omega
    have hfR : f1 k ≠ R := by intro heq; have := congrArg lane heq; simp [hl,hR_lane] at this
    simp [tag,hfs,hp,hl,hfR,show (1 : Fin 3) ≠ 0 by decide,
      show h - 1 - k ≠ h by omega,show h - 1 - k ≠ 1 by omega,
      show h - 1 - k ≠ 0 by omega]
  have htag_b6 : ∀ v ∈ b6, tag v = 6 := by
    intro v hv
    have hvh : pos v = h := by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hR1_pos
      · exact hRtail_pos v hv'
    have hvs : v ≠ s := by intro heq; subst v; omega
    have hvR : v ≠ R := by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hR1_ne_R
      · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_toList.mp hv')).2).2).1
    have hvt : v ≠ t := by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hR1_ne_t
      · exact (mem_erase.mp (mem_toList.mp hv')).1
    simp [tag,hvs,hvh,hvR,hvt,show h ≠ 0 by omega,show h ≠ 1 by omega]
  have htag_t : tag t = 7 := by
    simp [tag,Ne.symm hs_ne_t,ht.2,ht.1,Ne.symm hR_ne_t,show h ≠ 0 by omega,
      show h ≠ 1 by omega]
  have hb6t_nd : (b6 ++ [t]).Nodup :=
    ThetaUpper.nodup_append_of_tag (k := 6) tag hb6_nd (by simp) htag_b6
      (fun v hv => by simp only [List.mem_singleton] at hv; subst v; rw [htag_t])
  have hb5_6t_nd : (b5 ++ (b6 ++ [t])).Nodup :=
    ThetaUpper.nodup_append_of_tag tag hb5_nd hb6t_nd htag_b5 (fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · rw [htag_b6 v hv]
      · simp only [List.mem_singleton] at hv
        subst v
        rw [htag_t]
        omega)
  have hR_5_nd : (R :: (b5 ++ (b6 ++ [t]))).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,hb5_6t_nd⟩
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · have := htag_b5 R hm; rw [htag_R] at this; omega
    · rcases List.mem_append.mp hm with hm | hm
      · have := htag_b6 R hm; rw [htag_R] at this; omega
      · simp at hm
        exact hR_ne_t hm
  have hb3_R_nd : (b3 ++ (R :: (b5 ++ (b6 ++ [t])))).Nodup :=
    ThetaUpper.nodup_append_of_tag tag hb3_nd hR_5_nd htag_b3 (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [htag_R]
      · rcases List.mem_append.mp hv with hv | hv
        · rw [htag_b5 v hv]; omega
        · rcases List.mem_append.mp hv with hv | hv
          · rw [htag_b6 v hv]; omega
          · simp only [List.mem_singleton] at hv
            subst v
            rw [htag_t]
            omega)
  have hb2_3_nd : (b2 ++ (b3 ++ (R :: (b5 ++ (b6 ++ [t]))))).Nodup :=
    ThetaUpper.nodup_append_of_tag tag hb2_nd hb3_R_nd htag_b2 (fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · rw [htag_b3 v hv]
      · rcases List.mem_cons.mp hv with rfl | hv
        · rw [htag_R]; omega
        · rcases List.mem_append.mp hv with hv | hv
          · rw [htag_b5 v hv]; omega
          · rcases List.mem_append.mp hv with hv | hv
            · rw [htag_b6 v hv]; omega
            · simp only [List.mem_singleton] at hv
              subst v
              rw [htag_t]
              omega)
  have hP_rest_nd : (P :: (b2 ++ (b3 ++ (R :: (b5 ++ (b6 ++ [t])))))).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,hb2_3_nd⟩
    intro hm
    have htag_ge : 2 ≤ tag P := by
      rcases List.mem_append.mp hm with hm | hm
      · rw [htag_b2 P hm]
      · rcases List.mem_append.mp hm with hm | hm
        · rw [htag_b3 P hm]; omega
        · rcases List.mem_cons.mp hm with hPR | hm
          · have h := htag_P
            rw [hPR,htag_R] at h
            omega
          · rcases List.mem_append.mp hm with hm | hm
            · rw [htag_b5 P hm]; omega
            · rcases List.mem_append.mp hm with hm | hm
              · rw [htag_b6 P hm]; omega
              · simp only [List.mem_singleton] at hm
                have hx := htag_P
                rw [hm,htag_t] at hx
                omega
    rw [htag_P] at htag_ge
    omega
  have hfull_nd : (s :: (l ++ [t])).Nodup := by
    have hcore : (s :: (P :: (b2 ++ (b3 ++ (R :: (b5 ++ (b6 ++ [t]))))))).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,hP_rest_nd⟩
      intro hm
      have hp : 1 ≤ tag s := by
        rcases List.mem_cons.mp hm with hsP | hm
        · have hx := htag_s
          rw [hsP,htag_P] at hx
          omega
        · rcases List.mem_append.mp hm with hm | hm
          · rw [htag_b2 s hm]; omega
          · rcases List.mem_append.mp hm with hm | hm
            · rw [htag_b3 s hm]; omega
            · rcases List.mem_cons.mp hm with hsR | hm
              · have hx := htag_s
                rw [hsR,htag_R] at hx
                omega
              · rcases List.mem_append.mp hm with hm | hm
                · rw [htag_b5 s hm]; omega
                · rcases List.mem_append.mp hm with hm | hm
                  · rw [htag_b6 s hm]; omega
                  · simp only [List.mem_singleton] at hm
                    subst t
                    rw [htag_t] at htag_s
                    omega
      rw [htag_s] at hp
      omega
    simpa [l,b2,b3,b5,b6,List.append_assoc] using hcore
  have hmem_all : ∀ v, v ∈ s :: (l ++ [t]) := by
    intro v
    by_cases hvs : v = s
    · simp [hvs]
    have hvle := hpos v
    by_cases hv0 : pos v = 0
    · have hvb2 : v ∈ b2 := by
        by_cases hvL : v = L
        · simp [b2,hvL]
        · refine List.mem_cons.mpr (Or.inr (mem_toList.mpr ?_))
          simp [Ltail,leftSet,hvL,hvs,hv0]
      simp [l,hvb2]
    · by_cases hvh : pos v = h
      · by_cases hvR : v = R
        · simp [l,hvR]
        · by_cases hvt : v = t
          · simp [hvt]
          · have hvb6 : v ∈ b6 := by
              by_cases hvR1 : v = R1
              · simp [b6,hvR1]
              · refine List.mem_cons.mpr (Or.inr (mem_toList.mpr ?_))
                simp [Rtail,rightSet,hvR1,hvR,hvt,hvh]
            simp [l,hvb6]
      · have hvgt : 0 < pos v := by omega
        have hvlt : pos v < h := by omega
        have hnotTwo : lane v ≠ 2 := by
          intro hl
          rcases hlineTwo v hl with hvzero | hvheight <;> omega
        have hlane : lane v = 0 ∨ lane v = 1 := by
          generalize hi : lane v = i
          fin_cases i
          · simp at hi ⊢
          · simp at hi ⊢
          · exact (hnotTwo hi).elim
        rcases hlane with hlane | hlane
        · have hvb3 : v ∈ b3 := by
            rw [show b3 = (List.range (h - 2 + 1)).map f0 from
              ThetaUpper.cons_chain_eq_map f0 (h - 2),List.mem_map]
            refine ⟨pos v - 1,List.mem_range.mpr (by omega),?_⟩
            apply huni
            · rw [pt_pos 0 (pos v - 1 + 1) (by omega)]; omega
            · rw [pt_pos 0 (pos v - 1 + 1) (by omega)]; omega
            · rw [pt_lane,hlane]
              simp [rail]
            · rw [pt_pos 0 (pos v - 1 + 1) (by omega)]; omega
          simp [l,hvb3]
        · by_cases hv1 : pos v = 1
          · have hvP : v = P := by
              apply huni v P hvgt hvlt
              · rw [hlane,hP_lane]
              · rw [hv1,hP_pos]
            simp [l,hvP]
          · have hvb5 : v ∈ b5 := by
              rw [show b5 = (List.range (h - 3 + 1)).map f1 from
                ThetaUpper.cons_chain_eq_map f1 (h - 3),List.mem_map]
              refine ⟨h - 1 - pos v,List.mem_range.mpr (by omega),?_⟩
              apply huni
              · rw [pt_pos 1 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
              · rw [pt_pos 1 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
              · rw [pt_lane,hlane]
                simp [rail]
              · rw [pt_pos 1 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
            simp [l,hvb5]
  have hcard : (s :: (l ++ [t])).length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hfull_nd]
    congr 1
    ext v
    simpa using hmem_all v
  have hlen : Fintype.card V = 2 * h + 3 + Ltail.length + Rtail.length := by
    rw [← hcard]
    simp [l,b2,b3,b5,b6,ThetaUpper.chain]
    omega
  have hc_sP : c s P = 1 :=
    ThetaUpper.graphCost_zero_one h (by omega) lane pos hs.2 hP_pos
  have hc_PL : c P L = 1 := by
    dsimp only [c]
    rw [ThetaUpper.graphCost_symm]
    exact ThetaUpper.graphCost_zero_one h (by omega) lane pos hL_pos hP_pos
  have hc_left : TSPRealTours.pathCost c L Ltail (f0 0) = (Ltail.length : ℝ) + 1 := by
    exact ThetaUpper.pathCost_const_pos c pos 0
      (fun x y hx hy hne => ThetaUpper.graphCost_zero_zero h lane pos hx hy hne)
      (f0 0) (fun x hx => ThetaUpper.graphCost_zero_one h (by omega) lane pos hx
        (pt_pos 0 1 (by omega))) Ltail L hL_pos hLtail_pos hb2_nd
  have hc_f0 : TSPRealTours.pathCost c (f0 0) (ThetaUpper.chain f0 (h - 2)) R =
      ((h - 2 : ℕ) : ℝ) + 1 := by
    rw [ThetaUpper.pathCost_chain c f0 (h - 2) R]
    · have hlast : c (f0 (h - 2)) R = 1 := by
        dsimp only [c]
        rw [ThetaUpper.graphCost_symm]
        exact ThetaUpper.graphCost_h_pred h (by omega) lane pos hR_pos
          (by rw [pt_pos 0 (h - 2 + 1) (by omega)]; omega)
      rw [hlast]
    · intro k hk
      refine ThetaUpper.graphCost_same_step h lane pos (by simp [f0,pt_lane]) ?_
      rw [pt_pos 0 (k + 1) (by omega),pt_pos 0 (k + 1 + 1) (by omega),Nat.dist]
      omega
  have hc_R_f1 : c R (f1 0) = 1 :=
    ThetaUpper.graphCost_h_pred h (by omega) lane pos hR_pos
      (by rw [pt_pos 1 (h - 1 - 0) (by omega)]; omega)
  have hc_f1 : TSPRealTours.pathCost c (f1 0) (ThetaUpper.chain f1 (h - 3)) R1 =
      ((h - 3 : ℕ) : ℝ) + ((h : ℝ) - 2) := by
    rw [ThetaUpper.pathCost_chain c f1 (h - 3) R1]
    · have hlast : c (f1 (h - 3)) R1 = (h : ℝ) - 2 := by
        dsimp only [c]
        exact ThetaUpper.graphCost_two_h h hh lane pos
          (by rw [pt_pos 1 (h - 1 - (h - 3)) (by omega)]; omega) hR1_pos
      rw [hlast]
    · intro k hk
      refine ThetaUpper.graphCost_same_step h lane pos (by simp [f1,pt_lane]) ?_
      rw [pt_pos 1 (h - 1 - k) (by omega),
        pt_pos 1 (h - 1 - (k + 1)) (by omega),Nat.dist]
      omega
  have ht_not_b6 : t ∉ b6 := by
    intro hm
    have := htag_b6 t hm
    rw [htag_t] at this
    omega
  have hc_right : TSPRealTours.pathCost c R1 Rtail t = (Rtail.length : ℝ) + 1 := by
    exact ThetaUpper.pathCost_const_pos_end c pos h
      (fun x y hx hy hne => ThetaUpper.graphCost_h_h h lane pos hx hy hne)
      t (fun x hx hne => ThetaUpper.graphCost_h_h h lane pos hx ht.2 hne)
      Rtail R1 hR1_pos hRtail_pos hb6_nd ht_not_b6
  have hcost : TSPRealTours.pathCost c s l t = (Fintype.card V : ℝ) + h - 4 := by
    have hsplit : TSPRealTours.pathCost c s l t =
        c s P + c P L + TSPRealTours.pathCost c L Ltail (f0 0) +
        TSPRealTours.pathCost c (f0 0) (ThetaUpper.chain f0 (h - 2)) R +
        c R (f1 0) +
        TSPRealTours.pathCost c (f1 0) (ThetaUpper.chain f1 (h - 3)) R1 +
        TSPRealTours.pathCost c R1 Rtail t := by
      simp only [l,b2,b3,b5,b6,List.append_assoc,List.cons_append]
      rw [ThetaUpper.pathCost_cons,ThetaUpper.pathCost_cons]
      rw [RobustTwoOptWitness.pathCost_split c L (f0 0) t Ltail
        (ThetaUpper.chain f0 (h - 2) ++
          R :: f1 0 :: (ThetaUpper.chain f1 (h - 3) ++ R1 :: Rtail))]
      rw [RobustTwoOptWitness.pathCost_split c (f0 0) R t
        (ThetaUpper.chain f0 (h - 2))
        (f1 0 :: (ThetaUpper.chain f1 (h - 3) ++ R1 :: Rtail))]
      rw [ThetaUpper.pathCost_cons]
      rw [RobustTwoOptWitness.pathCost_split c (f1 0) R1 t
        (ThetaUpper.chain f1 (h - 3)) Rtail]
      ring
    rw [hsplit,hc_sP,hc_PL,hc_left,hc_f0,hc_R_f1,hc_f1,hc_right]
    have hcardR : (Fintype.card V : ℝ) =
        2 * (h : ℝ) + 3 + Ltail.length + Rtail.length := by
      exact_mod_cast hlen
    rw [hcardR,Nat.cast_sub (by omega : 2 ≤ h),Nat.cast_sub (by omega : 3 ≤ h)]
    push_cast
    ring
  exact ⟨l,hfull_nd,hmem_all,by simpa [c,ThetaUpper.graphCost,StretchRails.graphDist] using hcost⟩

#print axioms exists_path_cost

end


end ThetaPathUpper
