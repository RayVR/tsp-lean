import Prescribed.SmallCuts
import AverageRepair

/-!
# Even states with rational rates at most two thirds

Odd-cut inequalities give one finite law with the prescribed edge rates.
-/

namespace RailBridge.Paired
open Finset FractionalCuts
open scoped symmDiff Classical
noncomputable section

variable {V E : Type} [vfin : Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [DecidableEq E] in
include vfin in
private theorem weighted_parities (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e)
    (hcut : ∀ U : Finset V, Odd (U ∩ S).card →
      1 ≤ ∑ e, y e * jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U))) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (J : I → Type)
      (_ : ∀ i, Fintype (J i)) (d : ∀ i, J i → V × V),
      (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i j, ∃ e, d i j = g e ∨ d i j = (g e).swap) ∧
      (∀ i, ∀ f : V → ZMod 2,
        (∑ j, (f (d i j).1 + f (d i j).2)) = ∑ v ∈ S, f v) ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) → (∀ a, c a a = 0) →
        (∑ i, p i * ∑ j, c (d i j).1 (d i j).2) =
          ∑ e, y e * c (g e).1 (g e).2 := by
  classical
  let z (u v : V) := ∑ e, (2 * y e) * edgeInd (g e).1 (g e).2 u v
  have zs (u v : V) : z u v = z v u := by
    unfold z
    exact sum_congr rfl fun e _ => by rw [edgeInd_symm]
  have zd (u : V) : z u u = 0 := by
    unfold z
    apply sum_eq_zero
    intro e _
    rw [edgeInd_diag_zero (hl e), mul_zero]
  have zn (u v : V) : 0 ≤ z u v := by
    unfold z
    exact sum_nonneg fun e _ => mul_nonneg (mul_nonneg (by norm_num) (hy e))
      (edgeInd_nonneg _ _ _ _)
  have zobj (c : V → V → ℝ) (cs : ∀ u v, c u v = c v u) :
      objective c z / 2 = ∑ e, y e * c (g e).1 (g e).2 := by
    rw [CutObjectives.objective_comm]
    unfold z
    rw [CutObjectives.objective_sum]
    simp_rw [CutObjectives.objective_mul, CutObjectives.objective_edge_value cs]
    apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    ring_nf
    change (∑ e ∈ (univ : Finset E), y e * c (g e).1 (g e).2 * 2) =
      (∑ e ∈ (univ : Finset E), y e * c (g e).1 (g e).2) * 2
    exact (sum_mul ..).symm
  have zcut (U : Finset V) :
      cutWeight z U =
        2 * ∑ e, y e * jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)) := by
    rw [← CutObjectives.objective_delta zs, CutObjectives.objective_comm]
    unfold z
    rw [CutObjectives.objective_sum]
    simp_rw [CutObjectives.objective_mul,
      CutObjectives.objective_edge_value (CutObjectives.delta_symm U)]
    unfold CutObjectives.delta
    simp only [jump, ne_eq, ite_not, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    ring_nf
    change (∑ e ∈ (univ : Finset E),
        (y e * if decide ((g e).1 ∈ U) = decide ((g e).2 ∈ U) then 0 else 1) * 2) =
      (∑ e ∈ (univ : Finset E),
        y e * if decide ((g e).1 ∈ U) = decide ((g e).2 ∈ U) then 0 else 1) * 2
    exact (sum_mul ..).symm
  have zmin (U : Finset V) (hu : Odd (U ∩ S).card) : 2 ≤ cutWeight z U := by
    rw [zcut]
    linarith [hcut U hu]
  obtain ⟨L, _, q, J, hJ, d, hq, ht, hloop, hpar, hprice⟩ :=
    terminal_join S z zs zd zn zmin
  let K := univ.filter fun i => 0 < q i
  have hsum (f : L → ℝ) :
      (∑ i : ↥K, q i.val * f i.val) = ∑ i, q i * f i := by
    rw [sum_coe_sort K (fun i => q i * f i)]
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hz : q i = 0 := le_antisymm
      (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)) (hq _)
    simp [hz]
  refine ⟨↥K, inferInstance, fun i => q i.val, fun i => J i.val,
    fun i => hJ i.val, fun i => d i.val, fun i => (mem_filter.mp i.property).2, ?_, ?_, ?_⟩
  · simpa using (hsum (fun _ => 1)).trans (by simpa using ht)
  · let bad (u v : V) : ℝ := if u = v ∨
        (∃ e, (u, v) = g e ∨ (v, u) = g e) then 0 else 1
    have bads (u v) : bad u v = bad v u := by
      simp only [bad, eq_comm (a := u) (b := v), or_comm]
    have badz := hprice bad bads (by simp [bad])
    have hedge (e : E) : bad (g e).1 (g e).2 = 0 :=
      if_pos (Or.inr ⟨e, Or.inl rfl⟩)
    have hrhs : (∑ e : E, y e * bad (g e).1 (g e).2) = 0 :=
      sum_eq_zero fun e _ => by rw [hedge e, mul_zero]
    rw [zobj bad bads, hrhs] at badz
    have badn (u v) : 0 ≤ bad u v := by unfold bad; split <;> norm_num
    intro i j
    have hp := (mem_filter.mp i.property).2
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hq a) (sum_nonneg fun t _ => badn _ _))).mp
      (by simpa using badz) i.val (mem_univ _)
    have hz := (sum_eq_zero_iff_of_nonneg (fun t _ => badn _ _)).mp
      ((mul_eq_zero.mp hi).resolve_left hp.ne') j (mem_univ _)
    unfold bad at hz
    split at hz
    next h =>
      obtain ⟨e, h | h⟩ := h.resolve_left (hloop i.val j)
      · exact ⟨e, Or.inl (by simpa using h)⟩
      · exact ⟨e, Or.inr (by simpa using congrArg Prod.swap h)⟩
    norm_num at hz
  · constructor
    · exact fun i => hpar i.val
    intro c cs cz
    rw [hsum (fun i => ∑ j, c (d i j).1 (d i j).2), hprice c cs cz, zobj c cs]

private theorem signed_even_set (hl : ∀ e, (g e).1 ≠ (g e).2)
    (k : ℕ) (hk : 0 < k) (b : E → ℕ) (hb : ∀ e, 3 * b e ≤ 2 * k)
    (hc : ∀ (f : V → Bool) (e : E), f (g e).1 ≠ f (g e).2 →
      2 * b e ≤ ∑ a, b a * jump (f (g a).1) (f (g a).2))
    (w : E → ℝ) :
    ∃ D : Finset E, EvenState g D ∧
      (∑ e ∈ D, w e) ≤ ∑ e, (b e : ℝ) / k * w e := by
  let F := univ.filter fun e => w e < 0
  let y (e : E) : ℝ := if e ∈ F then 1 - (b e : ℝ) / k else (b e : ℝ) / k
  have hbk (e : E) : b e ≤ k := by
    have h := hb e
    omega
  have hy (e : E) : 0 ≤ y e := by
    unfold y
    split
    · apply sub_nonneg.mpr
      apply (div_le_one (by exact_mod_cast hk)).2
      exact_mod_cast hbk e
    exact div_nonneg (by positivity) (by positivity)
  obtain ⟨T, _, hF, hodd⟩ := odd_endpoint_set (fun e : F => g e.val)
  have hycut (U : Finset V) (hu : Odd (U ∩ T).card) :
      1 ≤ ∑ e, y e * jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)) := by
    let f : V → Bool := fun v => decide (v ∈ U)
    let t := boundary (fun e : F => g e.val) f
    have htodd : Odd t := by
      have h := (hodd U).mp hu
      simpa only [t, boundary, jump, ne_eq, ite_not, card_filter] using h
    by_cases ht : t = 1
    · have htpos : 0 < t := by omega
      obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero
        (show (∑ a : F, jump (f (g a.val).1) (f (g a.val).2)) ≠ 0 by
          rw [← boundary, show boundary (fun a : F => g a.val) f = t by rfl, ht]
          omega)
      have hejump : jump (f (g e.val).1) (f (g e.val).2) = 1 := by
        have hne : f (g e.val).1 ≠ f (g e.val).2 := by
          intro h
          exact he (by simp [jump, h])
        simp [jump, hne]
      have hother (a : F) (ha : a ≠ e) : jump (f (g a.val).1) (f (g a.val).2) = 0 := by
        have hle : jump (f (g a.val).1) (f (g a.val).2) +
            jump (f (g e.val).1) (f (g e.val).2) ≤ t := by
          rw [show t = ∑ z : F, jump (f (g z.val).1) (f (g z.val).2) by rfl]
          exact add_le_sum (s := univ) (f := fun z : F =>
            jump (f (g z.val).1) (f (g z.val).2)) (fun _ _ => Nat.zero_le _)
              (mem_univ a) (mem_univ e) ha
        omega
      have hFsum : (∑ a : F, (b a.val : ℝ) *
          jump (f (g a.val).1) (f (g a.val).2)) = b e.val := by
        rw [sum_eq_single e]
        · rw [hejump]
          norm_num
        · intro a _ ha
          rw [hother a ha, Nat.cast_zero, mul_zero]
        simp
      have hysum : (∑ a : F, y a.val *
          jump (f (g a.val).1) (f (g a.val).2)) = 1 - (b e.val : ℝ) / k := by
        rw [sum_eq_single e]
        · simp [y, e.property, hejump]
        · intro a _ ha
          rw [hother a ha, Nat.cast_zero, mul_zero]
        simp
      have hB := hc f e.val (by
        intro h
        simp [jump, h] at hejump)
      have hsplit : (∑ a, y a * jump (f (g a).1) (f (g a).2)) =
          (∑ a, (b a : ℝ) / k * jump (f (g a).1) (f (g a).2)) +
            1 - 2 * (b e.val : ℝ) / k := by
        have hpoint (a : E) : y a * jump (f (g a).1) (f (g a).2) =
            (b a : ℝ) / k * jump (f (g a).1) (f (g a).2) +
              if a ∈ F then (1 - 2 * (b a : ℝ) / k) *
                jump (f (g a).1) (f (g a).2) else 0 := by
          by_cases ha : a ∈ F
          · simp [y, ha]
            ring
          · simp [y, ha]
        have hsecond : (∑ a, if a ∈ F then (1 - 2 * (b a : ℝ) / k) *
              jump (f (g a).1) (f (g a).2) else 0) =
            1 - 2 * (b e.val : ℝ) / k := by
          rw [show (∑ a, if a ∈ F then (1 - 2 * (b a : ℝ) / k) *
              jump (f (g a).1) (f (g a).2) else 0) =
              ∑ a ∈ F, (1 - 2 * (b a : ℝ) / k) *
                jump (f (g a).1) (f (g a).2) by
                  rw [sum_filter]
                  apply sum_congr rfl
                  intro a _
                  simp only [F, mem_filter, mem_univ, true_and]]
          calc
            (∑ a ∈ F, (1 - 2 * (b a : ℝ) / k) *
                jump (f (g a).1) (f (g a).2)) =
                (∑ a : F, y a.val * jump (f (g a.val).1) (f (g a.val).2)) -
                  ∑ a : F, (b a.val : ℝ) / k *
                    jump (f (g a.val).1) (f (g a.val).2) := by
              rw [← sum_coe_sort F]
              rw [← sum_sub_distrib]
              exact sum_congr rfl fun a _ => by simp [y, a.property]; ring
            _ = _ := by
              rw [hysum]
              have hbase : (∑ a : F, (b a.val : ℝ) / k *
                  jump (f (g a.val).1) (f (g a.val).2)) = (b e.val : ℝ) / k := by
                calc
                  _ = (∑ a : F, (b a.val : ℝ) *
                      jump (f (g a.val).1) (f (g a.val).2)) / k := by
                    rw [sum_div]
                    exact sum_congr rfl fun a _ => by ring
                  _ = _ := by rw [hFsum]
              rw [hbase]
              ring
        calc
          _ = ∑ a, ((b a : ℝ) / k * jump (f (g a).1) (f (g a).2) +
              if a ∈ F then (1 - 2 * (b a : ℝ) / k) *
                jump (f (g a).1) (f (g a).2) else 0) :=
            sum_congr rfl fun a _ => hpoint a
          _ = (∑ a, (b a : ℝ) / k * jump (f (g a).1) (f (g a).2)) +
              ∑ a, if a ∈ F then (1 - 2 * (b a : ℝ) / k) *
                jump (f (g a).1) (f (g a).2) else 0 := sum_add_distrib
          _ = _ := by rw [hsecond]; ring
      change 1 ≤ ∑ e, y e * jump (f (g e).1) (f (g e).2)
      rw [hsplit]
      have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
      have hBreal : 2 * (b e.val : ℝ) ≤
          ∑ a, (b a : ℝ) * jump (f (g a).1) (f (g a).2) := by exact_mod_cast hB
      have hdiv : (∑ a, (b a : ℝ) / k * jump (f (g a).1) (f (g a).2)) =
          (∑ a, (b a : ℝ) * jump (f (g a).1) (f (g a).2)) / k := by
        rw [sum_div]
        exact sum_congr rfl fun a _ => by ring
      rw [hdiv]
      have := (div_le_div_iff_of_pos_right hkreal).2 hBreal
      linarith
    · have ht3 : 3 ≤ t := by
        obtain ⟨m, hm⟩ := htodd
        rw [hm] at ht ⊢
        omega
      have hterm (e : F) : (1 / 3 : ℝ) * jump (f (g e.val).1) (f (g e.val).2) ≤
          y e.val * jump (f (g e.val).1) (f (g e.val).2) := by
        have hb' : (b e.val : ℝ) / k ≤ 2 / 3 := by
          have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
          have hbreal : (3 : ℝ) * b e.val ≤ 2 * k := by exact_mod_cast hb e.val
          apply (div_le_iff₀ hkreal).2
          linarith
        have heF : e.val ∈ F := e.property
        unfold y
        rw [if_pos heF]
        have hj : 0 ≤ (jump (f (g e.val).1) (f (g e.val).2) : ℝ) := by positivity
        nlinarith
      calc
        1 ≤ (1 / 3 : ℝ) * t := by
          have ht3' : (3 : ℝ) ≤ t := by exact_mod_cast ht3
          linarith
        _ = ∑ e : F, (1 / 3 : ℝ) * jump (f (g e.val).1) (f (g e.val).2) := by
          rw [← mul_sum]
          congr 1
          exact_mod_cast (show t = ∑ e : F, jump (f (g e.val).1) (f (g e.val).2) by rfl)
        _ ≤ ∑ e : F, y e.val * jump (f (g e.val).1) (f (g e.val).2) :=
          sum_le_sum fun e _ => hterm e
        _ ≤ ∑ e, y e * jump (f (g e).1) (f (g e).2) := by
          rw [sum_coe_sort F (fun e => y e * jump (f (g e).1) (f (g e).2))]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun e _ _ => mul_nonneg (hy e) (by positivity))
  obtain ⟨I, _, p, J, hJ, d, hp, hpone, hd, hpar, hmean⟩ :=
    weighted_parities hl T y hy hycut
  have hprice : ∃ c : V → V → ℝ, (∀ u v, c u v = c v u) ∧ (∀ u, c u u = 0) ∧
      (∀ e, c (g e).1 (g e).2 ≤ |w e|) ∧
      ∀ a : V × V, (∃ e, a = g e ∨ a = (g e).swap) →
        ∃ e, (a = g e ∨ a = (g e).swap) ∧ c a.1 a.2 = |w e| := by
    exact _root_.id (by
      let P (u v : V) := univ.filter fun e => (u, v) = g e ∨ (v, u) = g e
      let c (u v : V) := if h : ((P u v).image fun e => |w e|).Nonempty then
        ((P u v).image fun e => |w e|).min' h else 0
      have hmem (u v : V) (h : (P u v).Nonempty) : c u v ∈ (P u v).image fun e => |w e| := by
        simp only [c, dif_pos (h.image fun e => |w e|)]
        exact min'_mem _ _
      refine ⟨c, fun u v => ?_, fun u => ?_, fun e => ?_, ?_⟩
      · have h : P u v = P v u := by ext; simp [P, or_comm]
        unfold c
        simp only [h]
      · have h : P u u = ∅ := by
          ext e
          simp [P]
          intro he
          exact hl e (by rw [← he])
        simp [c, h]
      · have he : e ∈ P (g e).1 (g e).2 := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
        simp only [c, dif_pos ((show (P (g e).1 (g e).2).Nonempty from ⟨_, he⟩).image fun e => |w e|)]
        exact min'_le _ _ (mem_image_of_mem (fun e => |w e|) he)
      · rintro ⟨a, z⟩ ⟨e, he⟩
        have hn : (P a z).Nonempty := by
          refine ⟨e, mem_filter.mpr ⟨mem_univ _, he.imp_right fun h => ?_⟩⟩
          exact (congrArg Prod.swap h).trans (Prod.swap_swap _)
        obtain ⟨i, hi, hw⟩ := mem_image.mp (hmem a z hn)
        exact ⟨i, (mem_filter.mp hi).2.imp_right (fun h => congrArg Prod.swap h), hw.symm⟩)
  obtain ⟨c, cs, cz, cle, cmin⟩ := hprice
  have hmean' := hmean c cs cz
  have hbound : (∑ i, p i * ∑ j, c (d i j).1 (d i j).2) ≤ ∑ e, y e * |w e| := by
    rw [hmean']
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (cle e) (hy e)
  obtain ⟨i, hi⟩ := AverageRepair.exists_le_weighted_average
    (fun i => (hp i).le) hpone (f := fun i => ∑ j, c (d i j).1 (d i j).2)
  have hi' := hi.trans hbound
  have ha (j : J i) : ∃ e, (d i j = g e ∨ d i j = (g e).swap) ∧ c (d i j).1 (d i j).2 = |w e| :=
    cmin (d i j) (hd i j)
  choose a haends hacost using ha
  obtain ⟨C, hCcost, hC⟩ := keep_odd a (fun e => |w e|) (fun e => abs_nonneg _)
  have hCpar (f : V → ZMod 2) :
      (∑ e ∈ C, (f (g e).1 + f (g e).2)) = ∑ v ∈ T, f v := by
    rw [hC (fun e => f (g e).1 + f (g e).2), ← hpar i f]
    exact sum_congr rfl fun j _ => by rcases haends j with h | h <;> rw [h]; exact add_comm _ _
  have hF' (f : V → ZMod 2) :
      (∑ e ∈ F, (f (g e).1 + f (g e).2)) = ∑ v ∈ T, f v := by
    rw [← hF f]
    exact (sum_coe_sort F (fun e => f (g e).1 + f (g e).2)).symm
  refine ⟨F ∆ C, ?_, ?_⟩
  · intro f
    rw [sum_symmDiff, hCpar f, ← hF' f]
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  · have hcorr : (∑ e ∈ C, |w e|) ≤ ∑ e, y e * |w e| := by
      calc
        _ ≤ ∑ j, |w (a j)| := hCcost
        _ = ∑ j, c (d i j).1 (d i j).2 := sum_congr rfl fun j _ => (hacost j).symm
        _ ≤ _ := hi'
    have hfull (P : Finset E) (z : E → ℝ) :
        (∑ e ∈ P, z e) = ∑ e, if e ∈ P then z e else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have hid : (∑ e ∈ F ∆ C, w e) = (∑ e ∈ F, w e) + ∑ e ∈ C, |w e| := by
      rw [hfull (F ∆ C) w, hfull F w, hfull C fun e => |w e|]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      by_cases hn : w e < 0
      · have heF : e ∈ F := by simp [F, hn]
        by_cases heC : e ∈ C <;> simp [mem_symmDiff, heF, heC, abs_of_neg hn]
      · have heF : e ∉ F := by simp [F, hn]
        by_cases heC : e ∈ C <;>
          simp [mem_symmDiff, heF, heC, abs_of_nonneg (le_of_not_gt hn)]
    rw [hid]
    calc
      _ ≤ (∑ e ∈ F, w e) + ∑ e, y e * |w e| := add_le_add_left hcorr _
      _ = _ := by
        rw [hfull F w]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        by_cases hn : w e < 0
        · have heF : e ∈ F := by simp [F, hn]
          simp [y, heF, abs_of_neg hn]
          ring
        · have heF : e ∉ F := by simp [F, hn]
          simp [y, heF, abs_of_nonneg (le_of_not_gt hn)]

/-- Prescribe rational edge rates up to two thirds under the cut inequalities. -/
theorem parity_rates (hl : ∀ e, (g e).1 ≠ (g e).2)
    (k : ℕ) (hk : 0 < k) (b : E → ℕ) (hb : ∀ e, 3 * b e ≤ 2 * k)
    (hc : ∀ (f : V → Bool) (e : E), f (g e).1 ≠ f (g e).2 →
      2 * b e ≤ ∑ a, b a * jump (f (g a).1) (f (g a).2)) :
    ∃ q : ℕ, 0 < q ∧ ∃ D : Fin (k * q) → Finset E,
      (∀ i, EvenState g (D i)) ∧
      ∀ e, (∑ i, if e ∈ D i then 1 else 0) = q * b e := by
  let J := {D : Finset E // EvenState g D}
  let L (j : J) (e : E) : ℕ := if e ∈ j.val then 1 else 0
  have h (w : E → ℝ) :
      ∃ j : J, (∑ e, (L j e : ℝ) * w e) ≤ ∑ e, (b e : ℝ) / k * w e := by
    obtain ⟨D, hD, hp⟩ := signed_even_set hl k hk b hb hc w
    refine ⟨⟨D, hD⟩, ?_⟩
    simpa only [L, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter] using hp
  obtain ⟨q, hq, d, hd⟩ := signed_load k hk L b h
  exact ⟨q, hq, fun i => (d i).val, fun i => (d i).property, hd⟩

#print axioms parity_rates

end
end RailBridge.Paired
