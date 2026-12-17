import ThetaMetric
import SelectedCutTours

/-!
# Three-rail tour bound

The interval counts give one shortest path for each tour arc.
-/

namespace ThetaTour

open TSPRealTours SelectedCutTours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of times that one canonical arc path uses an interval. -/
def intervalUse (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (i : Fin 3) (x : Fin h) (u v : V) : ℕ :=
  if _huv : lane u = lane v then
    if lane u = i then
      if (pos u ≤ x.val ∧ x.val < pos v) ∨ (pos v ≤ x.val ∧ x.val < pos u)
      then 1 else 0
    else 0
  else if pos u + pos v ≤ h then
    (if lane u = i then if x.val < pos u then 1 else 0 else 0) +
      if lane v = i then if x.val < pos v then 1 else 0 else 0
  else
    (if lane u = i then if pos u ≤ x.val then 1 else 0 else 0) +
      if lane v = i then if pos v ≤ x.val then 1 else 0 else 0

/-- The interval count of a closed path. -/
def usage (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (i : Fin 3) (x : Fin h) (a : V) : List V → V → ℕ
  | [], z => intervalUse h lane pos i x a z
  | b :: l, z => intervalUse h lane pos i x a b + usage h lane pos i x b l z

private theorem sum_range_lt (a h : ℕ) (ha : a ≤ h) :
    (∑ i ∈ Finset.range h, if i < a then (1 : ℕ) else 0) = a := by
  induction h with
  | zero => simp_all
  | succ h ih =>
    rw [Finset.sum_range_succ]
    by_cases hah : a ≤ h
    · rw [if_neg (Nat.not_lt_of_ge hah), Nat.add_zero, ih hah]
    · have haeq : a = h + 1 := by omega
      subst a
      have hall : ∀ i ∈ Finset.range h, i < h + 1 := by
        intro i hi
        simp only [Finset.mem_range] at hi
        omega
      rw [Finset.sum_congr rfl (fun i hi => if_pos (hall i hi))]
      simp

private theorem sum_fin_lt (a h : ℕ) (ha : a ≤ h) :
    (∑ x : Fin h, if x.val < a then (1 : ℕ) else 0) = a := by
  exact (Fin.sum_univ_eq_sum_range (fun i => if i < a then 1 else 0) h).trans
    (sum_range_lt a h ha)

private theorem sum_range_ge (a h : ℕ) (ha : a ≤ h) :
    (∑ i ∈ Finset.range h, if a ≤ i then (1 : ℕ) else 0) = h - a := by
  induction h with
  | zero => simp_all
  | succ h ih =>
    rw [Finset.sum_range_succ]
    by_cases hah : a ≤ h
    · rw [if_pos hah, ih hah]
      omega
    · have haeq : a = h + 1 := by omega
      subst a
      have hall : ∀ i ∈ Finset.range h, ¬h + 1 ≤ i := by
        intro i hi
        simp only [Finset.mem_range] at hi
        omega
      rw [Finset.sum_congr rfl (fun i hi => if_neg (hall i hi))]
      simp

private theorem sum_fin_ge (a h : ℕ) (ha : a ≤ h) :
    (∑ x : Fin h, if a ≤ x.val then (1 : ℕ) else 0) = h - a := by
  exact (Fin.sum_univ_eq_sum_range (fun i => if a ≤ i then 1 else 0) h).trans
    (sum_range_ge a h ha)

private theorem sum_fin_between (a b h : ℕ) (ha : a ≤ h) (hb : b ≤ h) :
    (∑ x : Fin h,
      if (a ≤ x.val ∧ x.val < b) ∨ (b ≤ x.val ∧ x.val < a) then (1 : ℕ) else 0) =
      Nat.dist a b := by
  by_cases hab : a ≤ b
  · have hpoint (x : Fin h) :
        (if x.val < b then (1 : ℕ) else 0) =
          (if x.val < a then 1 else 0) +
            if (a ≤ x.val ∧ x.val < b) ∨ (b ≤ x.val ∧ x.val < a) then 1 else 0 := by
      split_ifs <;> omega
    have hs := congrArg (fun f : Fin h → ℕ => ∑ x, f x) (funext hpoint)
    simp only [Finset.sum_add_distrib] at hs
    rw [sum_fin_lt b h hb, sum_fin_lt a h ha] at hs
    rw [Nat.dist_eq_sub_of_le hab]
    omega
  · have hba : b ≤ a := Nat.le_of_not_ge hab
    have hpoint (x : Fin h) :
        (if x.val < a then (1 : ℕ) else 0) =
          (if x.val < b then 1 else 0) +
            if (a ≤ x.val ∧ x.val < b) ∨ (b ≤ x.val ∧ x.val < a) then 1 else 0 := by
      split_ifs <;> omega
    have hs := congrArg (fun f : Fin h → ℕ => ∑ x, f x) (funext hpoint)
    simp only [Finset.sum_add_distrib] at hs
    rw [sum_fin_lt a h ha, sum_fin_lt b h hb] at hs
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    omega

omit [Fintype V] [DecidableEq V] in
private theorem arc_length (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h) (u v : V) :
    (∑ i : Fin 3, ∑ x : Fin h, intervalUse h lane pos i x u v : ℕ) =
      if lane u = lane v then Nat.dist (pos u) (pos v)
      else min (pos u + pos v) (2 * h - (pos u + pos v)) := by
  by_cases huv : lane u = lane v
  · rw [if_pos huv]
    rw [Finset.sum_comm]
    simp only [intervalUse, dif_pos huv]
    simp_rw [Fintype.sum_ite_eq]
    exact sum_fin_between (pos u) (pos v) h (hpos u) (hpos v)
  · rw [if_neg huv]
    by_cases hleft : pos u + pos v ≤ h
    · rw [min_eq_left]
      · rw [Finset.sum_comm]
        have hi (x : Fin h) :
            (∑ i : Fin 3, intervalUse h lane pos i x u v) =
              (if x.val < pos u then 1 else 0) + if x.val < pos v then 1 else 0 := by
          simp only [intervalUse, dif_neg huv, if_pos hleft]
          rw [Finset.sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq]
        calc
          (∑ x : Fin h, ∑ i : Fin 3, intervalUse h lane pos i x u v) =
              ∑ x : Fin h, ((if x.val < pos u then 1 else 0) +
                if x.val < pos v then 1 else 0) :=
            Finset.sum_congr rfl (fun x _ => hi x)
          _ = _ := by
            rw [Finset.sum_add_distrib, sum_fin_lt (pos u) h (hpos u),
              sum_fin_lt (pos v) h (hpos v)]
      · omega
    · rw [min_eq_right]
      · rw [Finset.sum_comm]
        have hi (x : Fin h) :
            (∑ i : Fin 3, intervalUse h lane pos i x u v) =
              (if pos u ≤ x.val then 1 else 0) + if pos v ≤ x.val then 1 else 0 := by
          simp only [intervalUse, dif_neg huv, if_neg hleft]
          rw [Finset.sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq]
        calc
          (∑ x : Fin h, ∑ i : Fin 3, intervalUse h lane pos i x u v) =
              ∑ x : Fin h, ((if pos u ≤ x.val then 1 else 0) +
                if pos v ≤ x.val then 1 else 0) :=
            Finset.sum_congr rfl (fun x _ => hi x)
          _ = _ := by
            rw [Finset.sum_add_distrib, sum_fin_ge (pos u) h (hpos u),
              sum_fin_ge (pos v) h (hpos v)]
            have huH := hpos u
            have hvH := hpos v
            omega
      · omega

omit [Fintype V] [DecidableEq V] in
/-- The tour cost is the sum of all canonical interval counts. -/
theorem pathCost_eq_usage (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h) (a : V) (l : List V) (z : V) :
    pathCost (ThetaMetric.dist h lane pos) a l z =
      ∑ i : Fin 3, ∑ x : Fin h, (usage h lane pos i x a l z : ℝ) := by
  induction l generalizing a with
  | nil =>
      rw [pathCost]
      simp only [usage]
      have ha := arc_length h lane pos hpos a z
      have har : ThetaMetric.dist h lane pos a z =
          ∑ i : Fin 3, ∑ x : Fin h, (intervalUse h lane pos i x a z : ℝ) := by
        by_cases haz : lane a = lane z
        · rw [if_pos haz] at ha
          rw [ThetaMetric.dist, if_pos haz]
          exact_mod_cast ha.symm
        · rw [if_neg haz] at ha
          rw [ThetaMetric.dist, if_neg haz]
          have haH := hpos a
          have hzH := hpos z
          have hsum : pos a + pos z ≤ 2 * h := by omega
          have hacast := congrArg (fun n : ℕ => (n : ℝ)) ha
          change ((∑ i : Fin 3, ∑ x : Fin h, intervalUse h lane pos i x a z : ℕ) : ℝ) =
            (min (pos a + pos z) (2 * h - (pos a + pos z)) : ℕ) at hacast
          rw [Nat.cast_min, Nat.cast_add, Nat.cast_sub hsum] at hacast
          push_cast at hacast
          convert hacast.symm using 1
          all_goals ring_nf
      exact har
  | cons b l ih =>
      rw [pathCost, ih]
      simp only [usage]
      have ha := arc_length h lane pos hpos a b
      have har : ThetaMetric.dist h lane pos a b =
          ∑ i : Fin 3, ∑ x : Fin h, (intervalUse h lane pos i x a b : ℝ) := by
        by_cases hab : lane a = lane b
        · rw [if_pos hab] at ha
          rw [ThetaMetric.dist, if_pos hab]
          exact_mod_cast ha.symm
        · rw [if_neg hab] at ha
          rw [ThetaMetric.dist, if_neg hab]
          have haH := hpos a
          have hbH := hpos b
          have hsum : pos a + pos b ≤ 2 * h := by omega
          have hacast := congrArg (fun n : ℕ => (n : ℝ)) ha
          change ((∑ i : Fin 3, ∑ x : Fin h, intervalUse h lane pos i x a b : ℕ) : ℝ) =
            (min (pos a + pos b) (2 * h - (pos a + pos b)) : ℕ) at hacast
          rw [Nat.cast_min, Nat.cast_add, Nat.cast_sub hsum] at hacast
          push_cast at hacast
          convert hacast.symm using 1
          all_goals ring_nf
      rw [har]
      push_cast
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib]

private def segment (lane : V → Fin 3) (pos : V → ℕ)
    (i : Fin 3) (x y : ℕ) (v : V) : Bool :=
  if lane v = i then if x < pos v ∧ pos v ≤ y then true else false else false

private def low (pos : V → ℕ) (x : ℕ) (v : V) : Bool :=
  if pos v ≤ x then true else false

private theorem left_boundary_mod {p x y : ℕ} (hxy : x < y) :
    ((if x < p then 1 else 0) + (if y < p then 1 else 0)) % 2 =
      if x < p ∧ p ≤ y then 1 else 0 := by
  split_ifs <;> omega

private theorem right_boundary_mod {p x y : ℕ} (hxy : x < y) :
    ((if p ≤ x then 1 else 0) + (if p ≤ y then 1 else 0)) % 2 =
      if x < p ∧ p ≤ y then 1 else 0 := by
  split_ifs <;> omega

private theorem left_boundary_le {p x y : ℕ} :
    (if x < p ∧ p ≤ y then 1 else 0) ≤
      (if x < p then 1 else 0) + (if y < p then 1 else 0) := by
  split_ifs <;> omega

private theorem right_boundary_le {p x y : ℕ} :
    (if x < p ∧ p ≤ y then 1 else 0) ≤
      (if p ≤ x then 1 else 0) + (if p ≤ y then 1 else 0) := by
  split_ifs <;> omega

private theorem direct_boundary_mod {a b x y : ℕ} (hxy : x < y) :
    ((if (a ≤ x ∧ x < b) ∨ (b ≤ x ∧ x < a) then 1 else 0) +
      (if (a ≤ y ∧ y < b) ∨ (b ≤ y ∧ y < a) then 1 else 0)) % 2 =
      if (x < a ∧ a ≤ y) ↔ (x < b ∧ b ≤ y) then 0 else 1 := by
  split_ifs <;> omega

private theorem direct_boundary_le {a b x y : ℕ} (hxy : x < y) :
    (if (x < a ∧ a ≤ y) ↔ (x < b ∧ b ≤ y) then 0 else 1) ≤
      (if (a ≤ x ∧ x < b) ∨ (b ≤ x ∧ x < a) then 1 else 0) +
        if (a ≤ y ∧ y < b) ∨ (b ≤ y ∧ y < a) then 1 else 0 := by
  split_ifs <;> omega

private theorem boolAnd_eq_iff (A B C D : Prop)
    [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    (decide A && decide B) = (decide C && decide D) ↔ ((A ∧ B) ↔ (C ∧ D)) := by
  constructor
  · intro h
    exact (by simpa using Bool.eq_iff_iff.mp h)
  · intro h
    exact Bool.eq_iff_iff.mpr (by simpa using h)

omit [Fintype V] [DecidableEq V] in
private theorem intervalUse_segment_mod (h : ℕ) (lane : V → Fin 3)
    (pos : V → ℕ)
    (i : Fin 3) {x y : Fin h} (hxy : x.val < y.val) (u v : V) :
    (intervalUse h lane pos i x u v + intervalUse h lane pos i y u v) % 2 =
      (if segment lane pos i x.val y.val u != segment lane pos i x.val y.val v
       then 1 else 0) := by
  unfold intervalUse segment
  by_cases huv : lane u = lane v
  · by_cases hui : lane u = i
    · simp only [dif_pos huv, if_pos hui]
      rw [show lane v = i from huv.symm.trans hui]
      simp only [if_pos]
      simpa [boolAnd_eq_iff] using
        direct_boundary_mod (a := pos u) (b := pos v) hxy
    · have hvi : lane v ≠ i := fun hvi => hui (huv.trans hvi)
      simp [huv, hui, hvi]
  · by_cases hleft : pos u + pos v ≤ h
    · by_cases hui : lane u = i
      · have hvi : lane v ≠ i := fun hvi => huv (hui.trans hvi.symm)
        simp only [dif_neg huv, if_pos hleft, if_pos hui, if_neg hvi, add_zero]
        simp only [hui, hvi, if_pos, if_neg, Bool.false_bne, Bool.bne_false]
        simpa using left_boundary_mod (p := pos u) hxy
      · by_cases hvi : lane v = i
        · simp only [dif_neg huv, if_pos hleft, if_neg hui, if_pos hvi, zero_add]
          simp only [hui, hvi, if_pos, if_neg, Bool.false_bne, Bool.bne_false]
          simpa using left_boundary_mod (p := pos v) hxy
        · simp [huv, hleft, hui, hvi]
    · by_cases hui : lane u = i
      · have hvi : lane v ≠ i := fun hvi => huv (hui.trans hvi.symm)
        simp only [dif_neg huv, if_neg hleft, if_pos hui, if_neg hvi, add_zero]
        simp only [hui, hvi, if_pos, if_neg, Bool.false_bne, Bool.bne_false]
        simpa using right_boundary_mod (p := pos u) hxy
      · by_cases hvi : lane v = i
        · simp only [dif_neg huv, if_neg hleft, if_neg hui, if_pos hvi, zero_add]
          simp only [hui, hvi, if_pos, if_neg, Bool.false_bne, Bool.bne_false]
          simpa using right_boundary_mod (p := pos v) hxy
        · simp [huv, hleft, hui, hvi]

omit [Fintype V] [DecidableEq V] in
private theorem intervalUse_segment_le (h : ℕ) (lane : V → Fin 3)
    (pos : V → ℕ)
    (i : Fin 3) {x y : Fin h} (hxy : x.val < y.val) (u v : V) :
    (if segment lane pos i x.val y.val u != segment lane pos i x.val y.val v
     then 1 else 0) ≤
      intervalUse h lane pos i x u v + intervalUse h lane pos i y u v := by
  unfold intervalUse segment
  by_cases huv : lane u = lane v
  · by_cases hui : lane u = i
    · simp only [dif_pos huv, if_pos hui]
      rw [show lane v = i from huv.symm.trans hui]
      simp only [if_pos]
      simpa [boolAnd_eq_iff] using
        direct_boundary_le (a := pos u) (b := pos v) hxy
    · have hvi : lane v ≠ i := fun hvi => hui (huv.trans hvi)
      simp [huv, hui, hvi]
  · by_cases hleft : pos u + pos v ≤ h
    · by_cases hui : lane u = i
      · have hvi : lane v ≠ i := fun hvi => huv (hui.trans hvi.symm)
        simp only [dif_neg huv, if_pos hleft, if_pos hui, if_neg hvi, add_zero]
        simp only [hui, hvi, if_pos, if_neg, Bool.false_bne, Bool.bne_false]
        simpa using left_boundary_le (p := pos u)
      · by_cases hvi : lane v = i
        · simp only [dif_neg huv, if_pos hleft, if_neg hui, if_pos hvi, zero_add]
          simp only [hui, hvi, if_pos, if_neg, Bool.false_bne, Bool.bne_false]
          simpa using left_boundary_le (p := pos v)
        · simp [huv, hleft, hui, hvi]
    · by_cases hui : lane u = i
      · have hvi : lane v ≠ i := fun hvi => huv (hui.trans hvi.symm)
        simp only [dif_neg huv, if_neg hleft, if_pos hui, if_neg hvi, add_zero]
        simp only [hui, hvi, if_pos, if_neg, Bool.false_bne, Bool.bne_false]
        simpa using right_boundary_le (p := pos u)
      · by_cases hvi : lane v = i
        · simp only [dif_neg huv, if_neg hleft, if_neg hui, if_pos hvi, zero_add]
          simp only [hui, hvi, if_pos, if_neg, Bool.false_bne, Bool.bne_false]
          simpa using right_boundary_le (p := pos v)
        · simp [huv, hleft, hui, hvi]

omit [Fintype V] [DecidableEq V] in
private theorem intervalUse_low_mod (h : ℕ) (lane : V → Fin 3)
    (pos : V → ℕ) (hpos : ∀ v, pos v ≤ h) (x : Fin h) (u v : V) :
    (∑ i : Fin 3, intervalUse h lane pos i x u v) % 2 =
      (if low pos x.val u != low pos x.val v then 1 else 0) := by
  generalize hu : lane u = iu
  generalize hv : lane v = iv
  have hpu := hpos u
  have hpv := hpos v
  have hx := x.isLt
  fin_cases iu <;> fin_cases iv <;>
    simp [Fin.sum_univ_succ, intervalUse, low, hu, hv] <;>
    split_ifs <;> simp_all <;> omega

omit [Fintype V] [DecidableEq V] in
private theorem usage_segment_mod (h : ℕ) (lane : V → Fin 3)
    (pos : V → ℕ)
    (i : Fin 3) {x y : Fin h} (hxy : x.val < y.val)
    (a : V) (l : List V) (z : V) :
    (usage h lane pos i x a l z + usage h lane pos i y a l z) % 2 =
      crossing (segment lane pos i x.val y.val) a l z % 2 := by
  induction l generalizing a with
  | nil =>
      simp only [usage, crossing]
      have hs := intervalUse_segment_mod h lane pos i hxy a z
      split_ifs at hs ⊢ <;> norm_num at hs ⊢ <;> exact hs
  | cons b l ih =>
      simp only [usage, crossing]
      have hs := intervalUse_segment_mod h lane pos i hxy a b
      have ht := ih b
      omega

omit [Fintype V] [DecidableEq V] in
private theorem usage_segment_crossing_le (h : ℕ) (lane : V → Fin 3)
    (pos : V → ℕ)
    (i : Fin 3) {x y : Fin h} (hxy : x.val < y.val)
    (a : V) (l : List V) (z : V) :
    crossing (segment lane pos i x.val y.val) a l z ≤
      usage h lane pos i x a l z + usage h lane pos i y a l z := by
  induction l generalizing a with
  | nil =>
      simp only [usage, crossing]
      exact intervalUse_segment_le h lane pos i hxy a z
  | cons b l ih =>
      simp only [usage, crossing]
      have hs := intervalUse_segment_le h lane pos i hxy a b
      have ht := ih b
      omega

omit [Fintype V] [DecidableEq V] in
private theorem usage_low_mod (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h)
    (x : Fin h) (a : V) (l : List V) (z : V) :
    (∑ i : Fin 3, usage h lane pos i x a l z) % 2 =
      crossing (low pos x.val) a l z % 2 := by
  induction l generalizing a with
  | nil =>
      simp only [usage, crossing]
      have hs := intervalUse_low_mod h lane pos hpos x a z
      split_ifs at hs ⊢ <;> norm_num at hs ⊢ <;> exact hs
  | cons b l ih =>
      simp only [usage, crossing, Finset.sum_add_distrib]
      have hs := intervalUse_low_mod h lane pos hpos x a b
      have ht := ih b
      omega

omit [Fintype V] [DecidableEq V] in
private theorem up_ge_one (s : V → Bool) (a z : V) (l : List V)
    (ha : s a = false) (ht : ∃ b ∈ l, s b = true) : 1 ≤ up s a l z := by
  induction l generalizing a with
  | nil => simp at ht
  | cons b l ih =>
      cases hb : s b
      · obtain ⟨v, hv, hvt⟩ := ht
        rcases List.mem_cons.mp hv with rfl | hv
        · simp [hb] at hvt
        · simpa [up, ha, hb] using ih b hb ⟨v, hv, hvt⟩
      · simp [up, ha, hb]

omit [Fintype V] [DecidableEq V] in
private theorem crossing_ge_two (s : V → Bool) {r : V} {l : List V}
    (ht : IsTour r l) (hdiff : ∃ u v, s u ≠ s v) : 2 ≤ crossing s r l r := by
  obtain ⟨u, v, huv⟩ := hdiff
  have hf : ∃ w, s w = false := by
    by_cases hu : s u = false
    · exact ⟨u, hu⟩
    · have hv : s v = false := by cases hsu : s u <;> cases hsv : s v <;> simp_all
      exact ⟨v, hv⟩
  have htrue : ∃ w, s w = true := by
    by_cases hu : s u = true
    · exact ⟨u, hu⟩
    · have hv : s v = true := by cases hsu : s u <;> cases hsv : s v <;> simp_all
      exact ⟨v, hv⟩
  cases hr : s r
  · obtain ⟨v, hv⟩ := htrue
    have hvr : v ≠ r := by intro h; subst v; simp [hr] at hv
    have hu := up_ge_one s r r l hr ⟨v, (ht.2.2 v).resolve_left hvr, hv⟩
    rw [closed_crossing]
    omega
  · rw [← crossing_compl s r r l]
    obtain ⟨u, hu⟩ := hf
    have hur : u ≠ r := by intro h; subst u; simp [hr] at hu
    have hrc : sᶜ r = false := by simp [Bool.compl_eq_bnot, hr]
    have huc : sᶜ u = true := by simp [Bool.compl_eq_bnot, hu]
    have hu1 := up_ge_one sᶜ r r l hrc ⟨u, (ht.2.2 u).resolve_left hur, huc⟩
    rw [closed_crossing]
    omega

omit [Fintype V] [DecidableEq V] in
/-- Counts on two intervals of one rail have the same parity. -/
theorem rail_even (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {r : V} {l : List V} (i : Fin 3) {x y : Fin h} (hxy : x.val < y.val) :
    Even (usage h lane pos i x r l r + usage h lane pos i y r l r) := by
  rw [Nat.even_iff]
  have hm := usage_segment_mod h lane pos i hxy r l r
  rw [closed_crossing] at hm
  omega

omit [Fintype V] [DecidableEq V] in
/-- Two divides the sum of the three counts at one height. -/
theorem height_even (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) {r : V} {l : List V} (x : Fin h) :
    Even (∑ i : Fin 3, usage h lane pos i x r l r) := by
  rw [Nat.even_iff]
  have hm := usage_low_mod h lane pos hpos x r l r
  rw [closed_crossing] at hm
  omega

omit [Fintype V] [DecidableEq V] in
/-- Two witnesses prevent zero counts on two boundary intervals. -/
theorem not_two_zero_of_witness (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {r : V} {l : List V} (ht : IsTour r l) (i : Fin 3) {x y : Fin h}
    (hxy : x.val < y.val) (vin vout : V)
    (hin : lane vin = i ∧ x.val < pos vin ∧ pos vin ≤ y.val)
    (hout : ¬(lane vout = i ∧ x.val < pos vout ∧ pos vout ≤ y.val)) :
    ¬(usage h lane pos i x r l r = 0 ∧ usage h lane pos i y r l r = 0) := by
  intro hz
  have hsin : segment lane pos i x.val y.val vin = true := by simp [segment, hin]
  have hsout : segment lane pos i x.val y.val vout = false := by
    unfold segment
    split_ifs <;> simp_all
  have hc := crossing_ge_two (segment lane pos i x.val y.val) ht
    ⟨vin, vout, by simp [hsin, hsout]⟩
  have hle := usage_segment_crossing_le h lane pos i hxy r l r
  omega

omit [Fintype V] [DecidableEq V] in
/-- The counts of two different intervals cannot be zero at the same time. -/
theorem not_two_zero (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hcover : ∀ i : Fin 3, ∀ x, x ≤ h → ∃ u, lane u = i ∧ pos u = x)
    {r : V} {l : List V} (ht : IsTour r l) (i : Fin 3) {x y : Fin h}
    (hxy : x.val < y.val) :
    ¬(usage h lane pos i x r l r = 0 ∧ usage h lane pos i y r l r = 0) := by
  obtain ⟨vin, hlin, hpin⟩ := hcover i (x.val + 1) (by omega)
  obtain ⟨vout, hlout, hpout⟩ := hcover i 0 (by omega)
  have hsin : segment lane pos i x.val y.val vin = true := by
    simp [segment, hlin, hpin]
    omega
  have hsout : segment lane pos i x.val y.val vout = false := by
    simp [segment, hlout, hpout]
  apply not_two_zero_of_witness h lane pos ht i hxy vin vout
  · exact ⟨hlin, by omega⟩
  · simp [hlout, hpout]

private theorem sum_except (h : ℕ) (z : Fin h) :
    (∑ x : Fin h, if x = z then 0 else 2) = 2 * (h - 1) := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have heq : Finset.univ.filter (fun x : Fin h => ¬x = z) = Finset.univ.erase z := by
    ext x
    simp [ne_eq]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  simp [Nat.mul_comm]

private theorem rail_lower_even {h : ℕ} (hh : 2 ≤ h) (c : Fin h → ℕ)
    (base : Fin h) (hbase : Even (c base))
    (hpar : ∀ x, Even (c base + c x))
    (hzero : ∀ {x y}, x ≠ y → ¬(c x = 0 ∧ c y = 0)) :
    2 * (h - 1) ≤ ∑ x, c x := by
  by_cases hz : ∃ z, c z = 0
  · obtain ⟨z, hz⟩ := hz
    rw [← sum_except h z]
    apply Finset.sum_le_sum
    intro x _
    split_ifs with hx
    · omega
    · have hcx0 : c x ≠ 0 := by
        intro hcx
        exact hzero hx ⟨hcx, hz⟩
      have hcxEven : Even (c x) := (Nat.even_add.mp (hpar x)).mp hbase
      rcases hcxEven with ⟨q, hq⟩
      omega
  · have hpos : ∀ x, 2 ≤ c x := by
      intro x
      have hcx0 : c x ≠ 0 := fun hcx => hz ⟨x, hcx⟩
      have hcxEven : Even (c x) := (Nat.even_add.mp (hpar x)).mp hbase
      rcases hcxEven with ⟨q, hq⟩
      omega
    calc
      2 * (h - 1) ≤ 2 * h := by omega
      _ = ∑ _x : Fin h, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ x, c x := Finset.sum_le_sum fun x _ => hpos x

private theorem rail_lower_odd {h : ℕ} (c : Fin h → ℕ) (base : Fin h)
    (hbase : Odd (c base)) (hpar : ∀ x, Even (c base + c x)) :
    h ≤ ∑ x, c x := by
  have hpos : ∀ x, 1 ≤ c x := by
    intro x
    have hiff := Nat.even_add.mp (hpar x)
    have hnot : ¬Even (c x) := by
      intro hx
      exact Nat.not_even_iff_odd.mpr hbase (hiff.mpr hx)
    have hne : c x ≠ 0 := by
      intro hx
      apply hnot
      simp [hx]
    omega
  calc
    h = ∑ _x : Fin h, 1 := by simp
    _ ≤ ∑ x, c x := Finset.sum_le_sum fun x _ => hpos x

private theorem rail_lower {h : ℕ} (hh : 2 ≤ h) (c : Fin h → ℕ)
    (base : Fin h) (hpar : ∀ x, Even (c base + c x))
    (hzero : ∀ {x y}, x ≠ y → ¬(c x = 0 ∧ c y = 0)) :
    h ≤ ∑ x, c x := by
  rcases Nat.even_or_odd (c base) with heven | hodd
  · have he := rail_lower_even hh c base heven hpar hzero
    omega
  · exact rail_lower_odd c base hodd hpar

private theorem rail_lower_even_two {h : ℕ} (c : Fin h → ℕ)
    (base : Fin h) (hbase : Even (c base))
    (hpar : ∀ x, Even (c base + c x))
    (hfar : ∀ {x y}, x.val + 2 ≤ y.val → ¬(c x = 0 ∧ c y = 0)) :
    2 * (h - 2) ≤ ∑ x, c x := by
  let Z := Finset.univ.filter fun x : Fin h => c x = 0
  have hZ : Z.card ≤ 2 := by
    by_contra hn
    have hthree : 2 < Z.card := by omega
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp hthree
    have ha0 : c a = 0 := (Finset.mem_filter.mp ha).2
    have hb0 : c b = 0 := (Finset.mem_filter.mp hb).2
    have hd0 : c d = 0 := (Finset.mem_filter.mp hd).2
    have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hadv : a.val ≠ d.val := fun h => had (Fin.ext h)
    have hbdv : b.val ≠ d.val := fun h => hbd (Fin.ext h)
    have hsep : a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val ∨
        a.val + 2 ≤ d.val ∨ d.val + 2 ≤ a.val ∨
        b.val + 2 ≤ d.val ∨ d.val + 2 ≤ b.val := by omega
    rcases hsep with h | h | h | h | h | h
    · exact hfar h ⟨ha0, hb0⟩
    · exact hfar h ⟨hb0, ha0⟩
    · exact hfar h ⟨ha0, hd0⟩
    · exact hfar h ⟨hd0, ha0⟩
    · exact hfar h ⟨hb0, hd0⟩
    · exact hfar h ⟨hd0, hb0⟩
  let NZ := Finset.univ.filter fun x : Fin h => c x ≠ 0
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin h))) (fun x => c x = 0)
  have hNZeq : Finset.univ.filter (fun x : Fin h => ¬c x = 0) = NZ := by
    ext x
    simp [NZ]
  rw [hNZeq] at hpart
  have hNZ : h - 2 ≤ NZ.card := by
    change Z.card + NZ.card = Fintype.card (Fin h) at hpart
    rw [Fintype.card_fin] at hpart
    omega
  have hsum : 2 * NZ.card ≤ ∑ x, c x := by
    calc
      2 * NZ.card = ∑ _x ∈ NZ, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ NZ, c x := by
        apply Finset.sum_le_sum
        intro x hx
        have hne : c x ≠ 0 := (Finset.mem_filter.mp hx).2
        have heven : Even (c x) := (Nat.even_add.mp (hpar x)).mp hbase
        rcases heven with ⟨q, hq⟩
        omega
      _ ≤ ∑ x, c x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

private theorem rail_lower_two {h : ℕ} (hh : 4 ≤ h) (c : Fin h → ℕ)
    (base : Fin h) (hpar : ∀ x, Even (c base + c x))
    (hfar : ∀ {x y}, x.val + 2 ≤ y.val → ¬(c x = 0 ∧ c y = 0)) :
    h ≤ ∑ x, c x := by
  rcases Nat.even_or_odd (c base) with heven | hodd
  · have he := rail_lower_even_two c base heven hpar hfar
    omega
  · exact rail_lower_odd c base hodd hpar

omit [Fintype V] [DecidableEq V] in
/-- Sparse rail coverage gives the reduced three-rail bound. -/
theorem tour_lower_sparse (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h)
    (hzero : ∀ i : Fin 3, ∃ u, lane u = i ∧ pos u = 0)
    (hbetween : ∀ i : Fin 3, ∀ {x y : Fin h}, x.val + 2 ≤ y.val →
      ∃ u, lane u = i ∧ x.val < pos u ∧ pos u ≤ y.val)
    (hh : 4 ≤ h) {r : V} {l : List V} (ht : IsTour r l) :
    (4 * h - 4 : ℕ) ≤ pathCost (ThetaMetric.dist h lane pos) r l r := by
  let base : Fin h := ⟨0, by omega⟩
  let c : Fin 3 → Fin h → ℕ := fun i x => usage h lane pos i x r l r
  have hpar (i : Fin 3) (x : Fin h) : Even (c i base + c i x) := by
    by_cases hx : x = base
    · subst x
      exact ⟨c i base, by omega⟩
    · apply rail_even h lane pos i
      dsimp [base]
      have hxne : x.val ≠ 0 := by
        intro hv
        apply hx
        apply Fin.ext
        simpa [base] using hv
      omega
  have hfar (i : Fin 3) {x y : Fin h} (hxy : x.val + 2 ≤ y.val) :
      ¬(c i x = 0 ∧ c i y = 0) := by
    obtain ⟨vin, hlin, hxin, hyin⟩ := hbetween i hxy
    obtain ⟨vout, hlout, hpout⟩ := hzero i
    apply not_two_zero_of_witness h lane pos ht i (by omega) vin vout
    · exact ⟨hlin, hxin, hyin⟩
    · simp [hlout, hpout]
  have hrail (i : Fin 3) : h ≤ ∑ x, c i x :=
    rail_lower_two hh (c i) base (hpar i) (hfar i)
  have hheight : Even (∑ i : Fin 3, c i base) :=
    height_even h lane pos hpos base
  have heven : ∃ i : Fin 3, Even (c i base) := by
    by_cases h0 : Even (c 0 base)
    · exact ⟨0, h0⟩
    by_cases h1 : Even (c 1 base)
    · exact ⟨1, h1⟩
    refine ⟨2, ?_⟩
    rcases Nat.not_even_iff_odd.mp h0 with ⟨a, ha⟩
    rcases Nat.not_even_iff_odd.mp h1 with ⟨b, hb⟩
    rcases hheight with ⟨q, hq⟩
    have hsum : (∑ i : Fin 3, c i base) = c 0 base + c 1 base + c 2 base := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp
      omega
    rw [hsum] at hq
    exact ⟨q - (a + b + 1), by omega⟩
  obtain ⟨i, hi⟩ := heven
  have hirail : 2 * (h - 2) ≤ ∑ x, c i x :=
    rail_lower_even_two (c i) base hi (hpar i) (hfar i)
  have hsum : (∑ i : Fin 3, ∑ x : Fin h, c i x) ≥ 4 * h - 4 := by
    have h0 := hrail 0
    have h1 := hrail 1
    have h2 := hrail 2
    have hs : (∑ i : Fin 3, ∑ x : Fin h, c i x) =
        (∑ x, c 0 x) + (∑ x, c 1 x) + ∑ x, c 2 x := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp
      omega
    rw [hs]
    fin_cases i <;> simp at hirail <;> omega
  rw [pathCost_eq_usage h lane pos hpos]
  exact_mod_cast hsum

omit [Fintype V] [DecidableEq V] in
/-- All Hamiltonian tours have a minimum cost of `4 * h - 2`. -/
theorem tour_lower (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h)
    (hcover : ∀ i : Fin 3, ∀ x, x ≤ h → ∃ u, lane u = i ∧ pos u = x)
    (hh : 2 ≤ h) {r : V} {l : List V} (ht : IsTour r l) :
    (4 * h - 2 : ℕ) ≤ pathCost (ThetaMetric.dist h lane pos) r l r := by
  let base : Fin h := ⟨0, by omega⟩
  let c : Fin 3 → Fin h → ℕ := fun i x => usage h lane pos i x r l r
  have hpar (i : Fin 3) (x : Fin h) : Even (c i base + c i x) := by
    by_cases hx : x = base
    · subst x
      exact ⟨c i base, by omega⟩
    · apply rail_even h lane pos i
      dsimp [base]
      have hxne : x.val ≠ 0 := by
        intro hv
        apply hx
        apply Fin.ext
        simpa [base] using hv
      omega
  have hzero (i : Fin 3) {x y : Fin h} (hxy : x ≠ y) : ¬(c i x = 0 ∧ c i y = 0) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact not_two_zero h lane pos hcover ht i hlt
    · intro hz
      exact not_two_zero h lane pos hcover ht i hgt ⟨hz.2, hz.1⟩
  have hrail (i : Fin 3) : h ≤ ∑ x, c i x :=
    rail_lower hh (c i) base (hpar i) (hzero i)
  have hheight : Even (∑ i : Fin 3, c i base) :=
    height_even h lane pos hpos base
  have heven : ∃ i : Fin 3, Even (c i base) := by
    by_cases h0 : Even (c 0 base)
    · exact ⟨0, h0⟩
    by_cases h1 : Even (c 1 base)
    · exact ⟨1, h1⟩
    refine ⟨2, ?_⟩
    rcases Nat.not_even_iff_odd.mp h0 with ⟨a, ha⟩
    rcases Nat.not_even_iff_odd.mp h1 with ⟨b, hb⟩
    rcases hheight with ⟨q, hq⟩
    have hsum : (∑ i : Fin 3, c i base) = c 0 base + c 1 base + c 2 base := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp
      omega
    rw [hsum] at hq
    exact ⟨q - (a + b + 1), by omega⟩
  obtain ⟨i, hi⟩ := heven
  have hirail : 2 * (h - 1) ≤ ∑ x, c i x :=
    rail_lower_even hh (c i) base hi (hpar i) (hzero i)
  have hsum : (∑ i : Fin 3, ∑ x : Fin h, c i x) ≥ 4 * h - 2 := by
    have h0 := hrail 0
    have h1 := hrail 1
    have h2 := hrail 2
    have hs : (∑ i : Fin 3, ∑ x : Fin h, c i x) =
        (∑ x, c 0 x) + (∑ x, c 1 x) + ∑ x, c 2 x := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp
      omega
    rw [hs]
    fin_cases i <;> simp at hirail <;> omega
  rw [pathCost_eq_usage h lane pos hpos]
  exact_mod_cast hsum

#print axioms pathCost_eq_usage
#print axioms rail_even
#print axioms height_even
#print axioms not_two_zero
#print axioms tour_lower

end ThetaTour
