import ThetaMetric
import TourPermutation

/-!
# Tour upper bound on three rails

This file gives a tour on the three-rail graph metric.
Its cost is equal to the vertex count plus `h - 3`.
-/

namespace ThetaUpper

def graphCost {V : Type*} [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) (u v : V) : ℝ :=
  if u = v then 0 else max 1 (ThetaMetric.dist h lane pos u v)

theorem graphCost_symm {V : Type*} [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) (u v : V) :
    graphCost h lane pos u v = graphCost h lane pos v u := by
  by_cases huv : u = v
  · subst huv
    rfl
  · have hvu : v ≠ u := Ne.symm huv
    simp [graphCost, huv, hvu, ThetaMetric.dist_symm]

theorem graphCost_zero_zero {V : Type*} [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {u v : V} (hu : pos u = 0) (hv : pos v = 0) (hne : u ≠ v) :
    graphCost h lane pos u v = 1 := by
  simp only [graphCost, hne, ↓reduceIte]
  by_cases hlane : lane u = lane v
  · simp [ThetaMetric.dist_same h lane pos hlane, hu, hv]
  · rw [ThetaMetric.dist_cross h lane pos hlane, hu, hv]
    have h0 : (0 : ℝ) ≤ 2 * (h : ℝ) := by positivity
    rw [Nat.cast_zero, add_zero, sub_zero, sub_zero, min_eq_left h0]
    norm_num

theorem graphCost_h_h {V : Type*} [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {u v : V} (hu : pos u = h) (hv : pos v = h) (hne : u ≠ v) :
    graphCost h lane pos u v = 1 := by
  simp only [graphCost, hne, ↓reduceIte]
  by_cases hlane : lane u = lane v
  · simp [ThetaMetric.dist_same h lane pos hlane, hu, hv]
  · rw [ThetaMetric.dist_cross h lane pos hlane, hu, hv]
    have h0 : (0 : ℝ) ≤ (h : ℝ) + (h : ℝ) := by positivity
    have hsub : 2 * (h : ℝ) - (h : ℝ) - (h : ℝ) = 0 := by ring
    rw [hsub, min_eq_right h0]
    norm_num

theorem graphCost_zero_one {V : Type*} [DecidableEq V]
    (h : ℕ) (hh : 1 ≤ h) (lane : V → Fin 3) (pos : V → ℕ)
    {u v : V} (hu : pos u = 0) (hv : pos v = 1) :
    graphCost h lane pos u v = 1 := by
  have hne : u ≠ v := by
    intro heq
    subst heq
    omega
  simp only [graphCost, hne, ↓reduceIte]
  by_cases hlane : lane u = lane v
  · simp [ThetaMetric.dist_same h lane pos hlane, hu, hv, Nat.dist]
  · rw [ThetaMetric.dist_cross h lane pos hlane, hu, hv]
    have hr : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hmin : min ((0 : ℝ) + 1) (2 * (h : ℝ) - 0 - 1) = 1 := by
      rw [min_eq_left] <;> linarith
    simp [hmin]

theorem graphCost_h_pred {V : Type*} [DecidableEq V]
    (h : ℕ) (hh : 1 ≤ h) (lane : V → Fin 3) (pos : V → ℕ)
    {u v : V} (hu : pos u = h) (hv : pos v = h - 1) :
    graphCost h lane pos u v = 1 := by
  have hne : u ≠ v := by
    intro heq
    subst heq
    omega
  simp only [graphCost, hne, ↓reduceIte]
  by_cases hlane : lane u = lane v
  · rw [ThetaMetric.dist_same h lane pos hlane, hu, hv]
    have hd : Nat.dist h (h - 1) = 1 := by
      rw [Nat.dist]
      omega
    rw [hd]
    norm_num
  · rw [ThetaMetric.dist_cross h lane pos hlane, hu, hv, Nat.cast_sub hh, Nat.cast_one]
    have hr : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hmin : min ((h : ℝ) + ((h : ℝ) - 1)) (2 * (h : ℝ) - (h : ℝ) - ((h : ℝ) - 1)) = 1 := by
      rw [min_eq_right] <;> linarith
    rw [hmin]
    norm_num

theorem graphCost_same_step {V : Type*} [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {u v : V} (hlane : lane u = lane v) (hd : Nat.dist (pos u) (pos v) = 1) :
    graphCost h lane pos u v = 1 := by
  have hne : u ≠ v := by
    intro heq
    subst heq
    simp at hd
  simp [graphCost, hne, ThetaMetric.dist_same h lane pos hlane, hd]

theorem graphCost_two_h {V : Type*} [DecidableEq V]
    (h : ℕ) (hh : 3 ≤ h) (lane : V → Fin 3) (pos : V → ℕ)
    {u v : V} (hu : pos u = 2) (hv : pos v = h) :
    graphCost h lane pos u v = (h : ℝ) - 2 := by
  have hne : u ≠ v := by
    intro heq
    subst heq
    omega
  have hr : (3 : ℝ) ≤ h := by exact_mod_cast hh
  simp only [graphCost, hne, ↓reduceIte]
  by_cases hlane : lane u = lane v
  · rw [ThetaMetric.dist_same h lane pos hlane, hu, hv]
    have hd : Nat.dist 2 h = h - 2 := by
      rw [Nat.dist]
      omega
    rw [hd, Nat.cast_sub (by omega : 2 ≤ h), Nat.cast_ofNat]
    exact max_eq_right (by linarith)
  · rw [ThetaMetric.dist_cross h lane pos hlane, hu, hv]
    have hmin : min ((2 : ℝ) + (h : ℝ)) (2 * (h : ℝ) - 2 - (h : ℝ)) = (h : ℝ) - 2 := by
      rw [min_eq_right] <;> linarith
    simpa [hmin] using max_eq_right (show (1 : ℝ) ≤ (h : ℝ) - 2 by linarith)

def chain {V : Type*} (f : ℕ → V) (n : ℕ) : List V :=
  (List.range n).map (fun k => f (k + 1))

theorem cons_chain_eq_map {V : Type*} (f : ℕ → V) (n : ℕ) :
    f 0 :: chain f n = (List.range (n + 1)).map f := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem pathCost_chain {V : Type*} (c : V → V → ℝ) (f : ℕ → V) :
    ∀ (n : ℕ) (z : V), (∀ k < n, c (f k) (f (k + 1)) = 1) →
      TSPRealTours.pathCost c (f 0) (chain f n) z = (n : ℝ) + c (f n) z
  | 0, z, _ => by simp [chain, TSPRealTours.pathCost]
  | n + 1, z, hstep => by
    have hsplit : chain f (n + 1) = chain f n ++ [f (n + 1)] := by
      simp [chain, List.range_succ]
    rw [hsplit, TSPRealTours.pathCost_snoc,
      pathCost_chain c f n (f (n + 1)) (fun k hk => hstep k (Nat.lt_succ_of_lt hk)),
      hstep n (Nat.lt_succ_self n)]
    push_cast
    ring

/-- The first list vertex gives the first path edge. -/
theorem pathCost_cons {V : Type*} (c : V → V → ℝ)
    (a b z : V) (l : List V) :
    TSPRealTours.pathCost c a (b :: l) z =
      c a b + TSPRealTours.pathCost c b l z := by
  rw [TSPRealTours.pathCost]

theorem pathCost_const_pos {V : Type*} (c : V → V → ℝ) (pos : V → ℕ) (p : ℕ)
    (hstep : ∀ x y, pos x = p → pos y = p → x ≠ y → c x y = 1)
    (z : V) (hz : ∀ x, pos x = p → c x z = 1) :
    ∀ (xs : List V) (a : V),
      pos a = p → (∀ x ∈ xs, pos x = p) → (a :: xs).Nodup →
      TSPRealTours.pathCost c a xs z = (xs.length : ℝ) + 1
  | [], a, ha, _, _ => by
    simp [TSPRealTours.pathCost, hz a ha]
  | b :: ys, a, ha, hxs, hnd => by
    obtain ⟨ha_not, hnd_by⟩ := List.nodup_cons.mp hnd
    have hab : a ≠ b := fun heq => ha_not (by simp [heq])
    have hb : pos b = p := hxs b (by simp)
    have hys : ∀ x ∈ ys, pos x = p := fun x hx => hxs x (by simp [hx])
    rw [TSPRealTours.pathCost, hstep a b ha hb hab,
      pathCost_const_pos c pos p hstep z hz ys b hb hys hnd_by]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- A constant-position path can end at an excluded vertex of that position. -/
theorem pathCost_const_pos_end {V : Type*} (c : V → V → ℝ)
    (pos : V → ℕ) (p : ℕ)
    (hstep : ∀ x y, pos x = p → pos y = p → x ≠ y → c x y = 1)
    (z : V) (hz : ∀ x, pos x = p → x ≠ z → c x z = 1) :
    ∀ (xs : List V) (a : V),
      pos a = p → (∀ x ∈ xs, pos x = p) → (a :: xs).Nodup →
      z ∉ a :: xs → TSPRealTours.pathCost c a xs z = (xs.length : ℝ) + 1
  | [], a, ha, _, _, hnot => by
      have hne : a ≠ z := by
        intro heq
        apply hnot
        simp [heq]
      simp [TSPRealTours.pathCost,hz a ha hne]
  | b :: ys, a, ha, hxs, hnd, hnot => by
      obtain ⟨ha_not,hnd_by⟩ := List.nodup_cons.mp hnd
      have hab : a ≠ b := fun heq => ha_not (by simp [heq])
      have hb : pos b = p := hxs b (by simp)
      have hys : ∀ x ∈ ys, pos x = p := fun x hx => hxs x (by simp [hx])
      have hznot : z ∉ b :: ys := by
        intro hm
        exact hnot (List.mem_cons.mpr (Or.inr hm))
      rw [TSPRealTours.pathCost,hstep a b ha hb hab,
        pathCost_const_pos_end c pos p hstep z hz ys b hb hys hnd_by hznot]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring

theorem nodup_append_of_tag {V : Type*} (tag : V → ℕ) {xs ys : List V} {k : ℕ}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (htx : ∀ x ∈ xs, tag x = k) (hty : ∀ y ∈ ys, k + 1 ≤ tag y) :
    (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨hx, hy, ?_⟩
  intro x hx' hy'
  have h1 := htx x hx'
  have h2 := hty x hy'
  omega

/-- There is a tour on the three-rail graph metric.
Its cost is equal to the vertex count plus `h - 3`. -/
theorem exists_tour_cost {V : Type} [Fintype V] [DecidableEq V]
    (h : ℕ) (hh : 3 ≤ h) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h)
    (hcover : ∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, lane v = i ∧ pos v = j)
    (huni : ∀ u v, 0 < pos u → pos u < h → lane u = lane v → pos u = pos v → u = v) :
    ∃ r l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost
        (fun u v => if u = v then (0 : ℝ) else max 1 (ThetaMetric.dist h lane pos u v))
        r l r = (Fintype.card V : ℝ) + (h : ℝ) - 3 := by
  let c : V → V → ℝ := graphCost h lane pos
  let pt : Fin 3 → ℕ → V := fun i j =>
    Classical.choose (hcover i (min j h) (Nat.min_le_right j h))
  have pt_lane : ∀ i j, lane (pt i j) = i := fun i j =>
    (Classical.choose_spec (hcover i (min j h) (Nat.min_le_right j h))).1
  have pt_pos : ∀ i j, j ≤ h → pos (pt i j) = j := fun i j hj =>
    (Classical.choose_spec (hcover i (min j h) (Nat.min_le_right j h))).2.trans
      (Nat.min_eq_left hj)
  let leftSet : Finset V := Finset.univ.filter (fun v => pos v = 0)
  let rightSet : Finset V := Finset.univ.filter (fun v => pos v = h)
  let L : V := pt 0 0
  let L1 : V := pt 1 0
  let Ltail : List V := ((leftSet.erase L).erase L1).toList
  let R : V := pt 0 h
  let R1 : V := pt 1 h
  let Rtail : List V := ((rightSet.erase R).erase R1).toList
  let f0 : ℕ → V := fun k => pt 0 (k + 1)
  let f2 : ℕ → V := fun k => pt 2 (h - 1 - k)
  let f1 : ℕ → V := fun k => pt 1 (h - 1 - k)
  let b8 : List V := f1 0 :: chain f1 (h - 2)
  let b7 : List V := R1 :: Rtail
  let b6 : List V := f2 0 :: chain f2 (h - 3)
  let b4 : List V := f0 0 :: chain f0 (h - 2)
  let b3 : List V := L1 :: Ltail
  let s7 : List V := R1 :: (Rtail ++ b8)
  let s6 : List V := f2 0 :: (chain f2 (h - 3) ++ s7)
  let s5 : List V := R :: s6
  let s4 : List V := f0 0 :: (chain f0 (h - 2) ++ s5)
  let s3 : List V := L1 :: (Ltail ++ s4)
  let l : List V := pt 2 1 :: s3
  have hL_pos : pos L = 0 := pt_pos 0 0 (by omega)
  have hL1_pos : pos L1 = 0 := pt_pos 1 0 (by omega)
  have hL1_ne : L1 ≠ L := by
    intro heq
    have hl := congrArg lane heq
    rw [pt_lane, pt_lane] at hl
    exact absurd hl (by decide)
  have hR_pos : pos R = h := pt_pos 0 h le_rfl
  have hR1_pos : pos R1 = h := pt_pos 1 h le_rfl
  have hR1_ne : R1 ≠ R := by
    intro heq
    have hl := congrArg lane heq
    rw [pt_lane, pt_lane] at hl
    exact absurd hl (by decide)
  have hLtail_pos : ∀ v ∈ Ltail, pos v = 0 := by
    intro v hv
    have hv' := (Finset.mem_toList.mp hv)
    simp only [leftSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
    exact hv'.2.2
  have hLtail_ne_L : ∀ v ∈ Ltail, v ≠ L := by
    intro v hv
    have hv' := Finset.mem_toList.mp hv
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hv').2).1
  have hRtail_pos : ∀ v ∈ Rtail, pos v = h := by
    intro v hv
    have hv' := Finset.mem_toList.mp hv
    simp only [rightSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
    exact hv'.2.2
  have hRtail_ne_R : ∀ v ∈ Rtail, v ≠ R := by
    intro v hv
    have hv' := Finset.mem_toList.mp hv
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hv').2).1
  have hb3_nd : b3.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, Finset.nodup_toList _⟩
    intro hmem
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hmem)).1 rfl
  have hb7_nd : b7.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, Finset.nodup_toList _⟩
    intro hmem
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hmem)).1 rfl
  have hb4_nd : b4.Nodup := by
    rw [show b4 = (List.range (h - 2 + 1)).map f0 from cons_chain_eq_map f0 (h - 2)]
    refine List.nodup_range.map_on ?_
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have hp := congrArg pos hij
    rw [pt_pos 0 (i + 1) (by omega), pt_pos 0 (j + 1) (by omega)] at hp
    omega
  have hb6_nd : b6.Nodup := by
    rw [show b6 = (List.range (h - 3 + 1)).map f2 from cons_chain_eq_map f2 (h - 3)]
    refine List.nodup_range.map_on ?_
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have hp := congrArg pos hij
    rw [pt_pos 2 (h - 1 - i) (by omega), pt_pos 2 (h - 1 - j) (by omega)] at hp
    omega
  have hb8_nd : b8.Nodup := by
    rw [show b8 = (List.range (h - 2 + 1)).map f1 from cons_chain_eq_map f1 (h - 2)]
    refine List.nodup_range.map_on ?_
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have hp := congrArg pos hij
    rw [pt_pos 1 (h - 1 - i) (by omega), pt_pos 1 (h - 1 - j) (by omega)] at hp
    omega
  let tag : V → ℕ := fun v =>
    if pos v = 0 then if v = L then 0 else 2
    else if pos v = h then if v = R then 4 else 6
    else if lane v = 0 then 3
    else if lane v = 1 then 7
    else if pos v = 1 then 1 else 5
  have htag_L : tag L = 0 := by simp [tag, hL_pos]
  have htag_p21 : tag (pt 2 1) = 1 := by
    have hp : pos (pt 2 1) = 1 := pt_pos 2 1 (by omega)
    have hl : lane (pt 2 1) = 2 := pt_lane 2 1
    simp [tag, hp, hl, show (1 : ℕ) ≠ h by omega]
  have htag_b3 : ∀ v ∈ b3, tag v = 2 := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp [tag, hL1_pos, hL1_ne]
    · simp [tag, hLtail_pos v hv', hLtail_ne_L v hv']
  have htag_b4 : ∀ v ∈ b4, tag v = 3 := by
    intro v hv
    rw [show b4 = (List.range (h - 2 + 1)).map f0 from cons_chain_eq_map f0 (h - 2),
      List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    rw [List.mem_range] at hk
    have hp : pos (f0 k) = k + 1 := pt_pos 0 (k + 1) (by omega)
    have hl : lane (f0 k) = 0 := pt_lane 0 (k + 1)
    simp [tag, hp, hl, show k + 1 ≠ h by omega]
  have htag_R : tag R = 4 := by
    simp [tag, hR_pos, show h ≠ 0 by omega]
  have htag_b6 : ∀ v ∈ b6, tag v = 5 := by
    intro v hv
    rw [show b6 = (List.range (h - 3 + 1)).map f2 from cons_chain_eq_map f2 (h - 3),
      List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    rw [List.mem_range] at hk
    have hp : pos (f2 k) = h - 1 - k := pt_pos 2 (h - 1 - k) (by omega)
    have hl : lane (f2 k) = 2 := pt_lane 2 (h - 1 - k)
    simp [tag, hp, hl, show h - 1 - k ≠ 0 by omega,
      show h - 1 - k ≠ h by omega, show h - 1 - k ≠ 1 by omega]
  have htag_b7 : ∀ v ∈ b7, tag v = 6 := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp [tag, hR1_pos, hR1_ne, show h ≠ 0 by omega]
    · simp [tag, hRtail_pos v hv', hRtail_ne_R v hv', show h ≠ 0 by omega]
  have htag_b8 : ∀ v ∈ b8, tag v = 7 := by
    intro v hv
    rw [show b8 = (List.range (h - 2 + 1)).map f1 from cons_chain_eq_map f1 (h - 2),
      List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    rw [List.mem_range] at hk
    have hp : pos (f1 k) = h - 1 - k := pt_pos 1 (h - 1 - k) (by omega)
    have hl : lane (f1 k) = 1 := pt_lane 1 (h - 1 - k)
    simp [tag, hp, hl, show h - 1 - k ≠ 0 by omega, show h - 1 - k ≠ h by omega]
  have hs7_nd : s7.Nodup :=
    nodup_append_of_tag tag hb7_nd hb8_nd htag_b7 (fun v hv => by rw [htag_b8 v hv])
  have htag_s7 : ∀ v ∈ s7, 6 ≤ tag v := by
    intro v hv
    rcases List.mem_append.mp (show v ∈ b7 ++ b8 from hv) with hv' | hv'
    · rw [htag_b7 v hv']
    · rw [htag_b8 v hv']; omega
  have hs6_nd : s6.Nodup :=
    nodup_append_of_tag tag hb6_nd hs7_nd htag_b6 htag_s7
  have htag_s6 : ∀ v ∈ s6, 5 ≤ tag v := by
    intro v hv
    rcases List.mem_append.mp (show v ∈ b6 ++ s7 from hv) with hv' | hv'
    · rw [htag_b6 v hv']
    · have := htag_s7 v hv'; omega
  have hs5_nd : s5.Nodup := by
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, hs6_nd⟩
    have := htag_s6 R hmem
    omega
  have htag_s5 : ∀ v ∈ s5, 4 ≤ tag v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · rw [htag_R]
    · have := htag_s6 v hv'; omega
  have hs4_nd : s4.Nodup :=
    nodup_append_of_tag tag hb4_nd hs5_nd htag_b4 htag_s5
  have htag_s4 : ∀ v ∈ s4, 3 ≤ tag v := by
    intro v hv
    rcases List.mem_append.mp (show v ∈ b4 ++ s5 from hv) with hv' | hv'
    · rw [htag_b4 v hv']
    · have := htag_s5 v hv'; omega
  have hs3_nd : s3.Nodup :=
    nodup_append_of_tag tag hb3_nd hs4_nd htag_b3 htag_s4
  have htag_s3 : ∀ v ∈ s3, 2 ≤ tag v := by
    intro v hv
    rcases List.mem_append.mp (show v ∈ b3 ++ s4 from hv) with hv' | hv'
    · rw [htag_b3 v hv']
    · have := htag_s4 v hv'; omega
  have hl_nd : l.Nodup := by
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, hs3_nd⟩
    have := htag_s3 (pt 2 1) hmem
    omega
  have htag_l : ∀ v ∈ l, 1 ≤ tag v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · rw [htag_p21]
    · have := htag_s3 v hv'; omega
  have hL_not : L ∉ l := by
    intro hmem
    have := htag_l L hmem
    omega
  have hmem_all : ∀ v : V, v = L ∨ v ∈ l := by
    intro v
    have hv_le : pos v ≤ h := hpos v
    by_cases h0 : pos v = 0
    · by_cases hvL : v = L
      · exact Or.inl hvL
      · right
        have hv_b3 : v ∈ b3 := by
          by_cases hvL1 : v = L1
          · exact List.mem_cons.mpr (Or.inl hvL1)
          · refine List.mem_cons.mpr (Or.inr (Finset.mem_toList.mpr ?_))
            simp [leftSet, hvL1, hvL, h0]
        exact List.mem_cons_of_mem _ (List.mem_append_left s4 hv_b3)
    · by_cases hh_eq : pos v = h
      · right
        by_cases hvR : v = R
        · subst hvR
          exact List.mem_cons_of_mem _ (List.mem_append_right b3
            (List.mem_append_right b4 (List.mem_cons_self)))
        · have hv_b7 : v ∈ b7 := by
            by_cases hvR1 : v = R1
            · exact List.mem_cons.mpr (Or.inl hvR1)
            · refine List.mem_cons.mpr (Or.inr (Finset.mem_toList.mpr ?_))
              simp [rightSet, hvR1, hvR, hh_eq]
          exact List.mem_cons_of_mem _ (List.mem_append_right b3
            (List.mem_append_right b4 (List.mem_cons_of_mem _
              (List.mem_append_right b6 (List.mem_append_left b8 hv_b7)))))
      · right
        have hpos_gt : 0 < pos v := by omega
        have hpos_lt : pos v < h := by omega
        have hlane_cases : lane v = 0 ∨ lane v = 1 ∨ lane v = 2 := by
          generalize lane v = x
          fin_cases x <;> simp
        rcases hlane_cases with hlv | hlv | hlv
        · have hv_b4 : v ∈ b4 := by
            rw [show b4 = (List.range (h - 2 + 1)).map f0 from cons_chain_eq_map f0 (h - 2),
              List.mem_map]
            refine ⟨pos v - 1, List.mem_range.mpr (by omega), ?_⟩
            apply huni
            · rw [pt_pos 0 (pos v - 1 + 1) (by omega)]; omega
            · rw [pt_pos 0 (pos v - 1 + 1) (by omega)]; omega
            · rw [pt_lane, hlv]
            · rw [pt_pos 0 (pos v - 1 + 1) (by omega)]; omega
          exact List.mem_cons_of_mem _ (List.mem_append_right b3 (List.mem_append_left s5 hv_b4))
        · have hv_b8 : v ∈ b8 := by
            rw [show b8 = (List.range (h - 2 + 1)).map f1 from cons_chain_eq_map f1 (h - 2),
              List.mem_map]
            refine ⟨h - 1 - pos v, List.mem_range.mpr (by omega), ?_⟩
            apply huni
            · rw [pt_pos 1 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
            · rw [pt_pos 1 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
            · rw [pt_lane, hlv]
            · rw [pt_pos 1 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
          exact List.mem_cons_of_mem _ (List.mem_append_right b3
            (List.mem_append_right b4 (List.mem_cons_of_mem _
              (List.mem_append_right b6 (List.mem_append_right b7 hv_b8)))))
        · by_cases h1 : pos v = 1
          · have hv_eq : v = pt 2 1 := by
              apply huni v (pt 2 1) hpos_gt hpos_lt
              · rw [hlv, pt_lane]
              · rw [h1, pt_pos 2 1 (by omega)]
            rw [hv_eq]
            exact List.mem_cons_self
          · have hv_b6 : v ∈ b6 := by
              rw [show b6 = (List.range (h - 3 + 1)).map f2 from cons_chain_eq_map f2 (h - 3),
                List.mem_map]
              refine ⟨h - 1 - pos v, List.mem_range.mpr (by omega), ?_⟩
              apply huni
              · rw [pt_pos 2 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
              · rw [pt_pos 2 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
              · rw [pt_lane, hlv]
              · rw [pt_pos 2 (h - 1 - (h - 1 - pos v)) (by omega)]; omega
            exact List.mem_cons_of_mem _ (List.mem_append_right b3
              (List.mem_append_right b4 (List.mem_cons_of_mem _
                (List.mem_append_left s7 hv_b6))))
  have htour : TSPRealTours.IsTour L l := ⟨hl_nd, hL_not, hmem_all⟩
  have hcard_eq : (L :: l).length = Fintype.card V := by
    have hnd_all : (L :: l).Nodup := List.nodup_cons.mpr ⟨hL_not, hl_nd⟩
    rw [← List.toFinset_card_of_nodup hnd_all]
    have huniv : (L :: l).toFinset = Finset.univ := by
      ext v
      simp [hmem_all v]
    rw [huniv, Finset.card_univ]
  have hlen_nat : (L :: l).length = 3 * h + 1 + Ltail.length + Rtail.length := by
    simp only [l, s3, s4, s5, s6, s7, b8, chain,
      List.length_cons, List.length_append, List.length_map, List.length_range]
    omega
  have hc_L_p21 : c L (pt 2 1) = 1 :=
    graphCost_zero_one h (by omega) lane pos hL_pos (pt_pos 2 1 (by omega))
  have hc_p21_L1 : c (pt 2 1) L1 = 1 := by
    dsimp only [c]
    rw [graphCost_symm]
    exact graphCost_zero_one h (by omega) lane pos hL1_pos (pt_pos 2 1 (by omega))
  have hc_Ltail : TSPRealTours.pathCost c L1 Ltail (f0 0) = (Ltail.length : ℝ) + 1 := by
    refine pathCost_const_pos c pos 0
      (fun x y hx hy hne => graphCost_zero_zero h lane pos hx hy hne)
      (f0 0) (fun x hx => graphCost_zero_one h (by omega) lane pos hx (pt_pos 0 1 (by omega)))
      Ltail L1 hL1_pos hLtail_pos hb3_nd
  have hc_f0 : TSPRealTours.pathCost c (f0 0) (chain f0 (h - 2)) R =
      ((h - 2 : ℕ) : ℝ) + 1 := by
    rw [pathCost_chain c f0 (h - 2) R]
    · have hlast : c (f0 (h - 2)) R = 1 := by
        dsimp only [c]
        rw [graphCost_symm]
        exact graphCost_h_pred h (by omega) lane pos hR_pos
          (by rw [pt_pos 0 (h - 2 + 1) (by omega)]; omega)
      rw [hlast]
    · intro k hk
      refine graphCost_same_step h lane pos (by simp [f0, pt_lane]) ?_
      rw [pt_pos 0 (k + 1) (by omega), pt_pos 0 (k + 1 + 1) (by omega), Nat.dist]
      omega
  have hc_R_f20 : c R (f2 0) = 1 :=
    graphCost_h_pred h (by omega) lane pos hR_pos
      (by rw [pt_pos 2 (h - 1 - 0) (by omega)]; omega)
  have hc_f2 : TSPRealTours.pathCost c (f2 0) (chain f2 (h - 3)) R1 =
      ((h - 3 : ℕ) : ℝ) + ((h : ℝ) - 2) := by
    rw [pathCost_chain c f2 (h - 3) R1]
    · have hlast : c (f2 (h - 3)) R1 = (h : ℝ) - 2 :=
        graphCost_two_h h hh lane pos
          (by rw [pt_pos 2 (h - 1 - (h - 3)) (by omega)]; omega) hR1_pos
      rw [hlast]
    · intro k hk
      refine graphCost_same_step h lane pos (by simp [f2, pt_lane]) ?_
      rw [pt_pos 2 (h - 1 - k) (by omega), pt_pos 2 (h - 1 - (k + 1)) (by omega), Nat.dist]
      omega
  have hc_Rtail : TSPRealTours.pathCost c R1 Rtail (f1 0) = (Rtail.length : ℝ) + 1 := by
    refine pathCost_const_pos c pos h
      (fun x y hx hy hne => graphCost_h_h h lane pos hx hy hne)
      (f1 0) (fun x hx => graphCost_h_pred h (by omega) lane pos hx
        (by rw [pt_pos 1 (h - 1 - 0) (by omega)]; omega))
      Rtail R1 hR1_pos hRtail_pos hb7_nd
  have hc_f1 : TSPRealTours.pathCost c (f1 0) (chain f1 (h - 2)) L =
      ((h - 2 : ℕ) : ℝ) + 1 := by
    rw [pathCost_chain c f1 (h - 2) L]
    · have hlast : c (f1 (h - 2)) L = 1 := by
        dsimp only [c]
        rw [graphCost_symm]
        exact graphCost_zero_one h (by omega) lane pos hL_pos
          (by rw [pt_pos 1 (h - 1 - (h - 2)) (by omega)]; omega)
      rw [hlast]
    · intro k hk
      refine graphCost_same_step h lane pos (by simp [f1, pt_lane]) ?_
      rw [pt_pos 1 (h - 1 - k) (by omega), pt_pos 1 (h - 1 - (k + 1)) (by omega), Nat.dist]
      omega
  have hcost : TSPRealTours.pathCost c L l L = (Fintype.card V : ℝ) + (h : ℝ) - 3 := by
    have hsplit : TSPRealTours.pathCost c L l L =
        c L (pt 2 1) +
        c (pt 2 1) L1 +
        TSPRealTours.pathCost c L1 Ltail (f0 0) +
        TSPRealTours.pathCost c (f0 0) (chain f0 (h - 2)) R +
        c R (f2 0) +
        TSPRealTours.pathCost c (f2 0) (chain f2 (h - 3)) R1 +
        TSPRealTours.pathCost c R1 Rtail (f1 0) +
        TSPRealTours.pathCost c (f1 0) (chain f1 (h - 2)) L := by
      simp only [l, s3, s4, s5, s6, s7, b8, TSPRealTours.pathCost,
        RobustTwoOptWitness.pathCost_split]
      ring
    rw [hsplit, hc_L_p21, hc_p21_L1, hc_Ltail, hc_f0, hc_R_f20, hc_f2, hc_Rtail, hc_f1]
    have hcard_r : (Fintype.card V : ℝ) =
        3 * (h : ℝ) + 1 + (Ltail.length : ℝ) + (Rtail.length : ℝ) := by
      have : Fintype.card V = 3 * h + 1 + Ltail.length + Rtail.length := by omega
      exact_mod_cast this
    rw [hcard_r, Nat.cast_sub (by omega : 2 ≤ h), Nat.cast_sub (by omega : 3 ≤ h)]
    push_cast
    ring
  exact ⟨L, l, htour, hcost⟩

#print axioms exists_tour_cost

end ThetaUpper
