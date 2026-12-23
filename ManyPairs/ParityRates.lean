import JoinBits
import Prescribed.SmallCuts
import AverageRepair

/-!
# Even states with prescribed rational edge rates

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

/-- Select an edge set with the prescribed terminal parity and the fractional price bound. -/
theorem weighted_parity_set (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e)
    (hcut : ∀ U : Finset V, Odd (U ∩ S).card →
      1 ≤ ∑ e, y e * jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ C : Finset E, (∀ f : V → ZMod 2,
      (∑ e ∈ C, (f (g e).1 + f (g e).2)) = ∑ v ∈ S, f v) ∧
      (∑ e ∈ C, w e) ≤ ∑ e, y e * w e := by
  obtain ⟨I, _, p, J, hJ, d, hp, hpone, hd, hpar, hmean⟩ :=
    weighted_parities hl S y hy hcut
  obtain ⟨c,cs,cz,cle,cmin⟩ := price_on_pairs g hl w
  have hmean' := hmean c cs cz
  have hbound : (∑ i, p i * ∑ j, c (d i j).1 (d i j).2) ≤ ∑ e, y e * w e := by
    rw [hmean']
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (cle e) (hy e)
  obtain ⟨i, hi⟩ := AverageRepair.exists_le_weighted_average
    (fun i => (hp i).le) hpone (f := fun i => ∑ j, c (d i j).1 (d i j).2)
  have hi' := hi.trans hbound
  have ha (j : J i) : ∃ e, (d i j = g e ∨ d i j = (g e).swap) ∧
      c (d i j).1 (d i j).2 = w e := by
    exact cmin (d i j) (hd i j)
  choose a haends hacost using ha
  obtain ⟨C, hCcost, hC⟩ := keep_odd a w hw
  refine ⟨C, fun f => ?_, ?_⟩
  · rw [hC (fun e => f (g e).1 + f (g e).2), ← hpar i f]
    apply sum_congr rfl
    intro j _
    rcases haends j with h | h
    · rw [h]
    · rw [h]
      exact add_comm _ _
  · calc
      _ ≤ ∑ j, w (a j) := hCcost
      _ = ∑ j, c (d i j).1 (d i j).2 :=
        sum_congr rfl fun j _ => (hacost j).symm
      _ ≤ _ := hi'

private theorem signed_even_set (hl : ∀ e, (g e).1 ≠ (g e).2)
    (k : ℕ) (hk : 0 < k) (b : E → ℕ) (hb : ∀ e, b e ≤ k)
    (hc : ∀ (f : V → Bool) (F : Finset E),
      Odd (∑ e ∈ F, jump (f (g e).1) (f (g e).2)) →
      k ≤ ∑ e, (if e ∈ F then k - b e else b e) *
        jump (f (g e).1) (f (g e).2))
    (w : E → ℝ) :
    ∃ D : Finset E, EvenState g D ∧
      (∑ e ∈ D, w e) ≤ ∑ e, (b e : ℝ) / k * w e := by
  let F := univ.filter fun e => w e < 0
  let y (e : E) : ℝ := if e ∈ F then 1 - (b e : ℝ) / k else (b e : ℝ) / k
  have hy (e : E) : 0 ≤ y e := by
    unfold y
    split
    · apply sub_nonneg.mpr
      apply (div_le_one (by exact_mod_cast hk)).2
      exact_mod_cast hb e
    exact div_nonneg (by positivity) (by positivity)
  obtain ⟨T, _, hF, hodd⟩ := odd_endpoint_set (fun e : F => g e.val)
  have hycut (U : Finset V) (hu : Odd (U ∩ T).card) :
      1 ≤ ∑ e, y e * jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)) := by
    let f : V → Bool := fun v => decide (v ∈ U)
    let t := boundary (fun e : F => g e.val) f
    have htodd' : Odd t := by
      have h := (hodd U).mp hu
      simpa only [t, boundary, jump, ne_eq, ite_not, card_filter] using h
    have htodd : Odd (∑ e ∈ F, jump (f (g e).1) (f (g e).2)) := by
      rw [← sum_coe_sort]
      exact htodd'
    have hcut := hc f F htodd
    have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
    have hcutreal : (k : ℝ) ≤
        ∑ e, (((if e ∈ F then k - b e else b e) : ℕ) : ℝ) *
          jump (f (g e).1) (f (g e).2) := by
      exact_mod_cast hcut
    have hdiv :
        (∑ e, y e * jump (f (g e).1) (f (g e).2)) =
          (∑ e, (((if e ∈ F then k - b e else b e) : ℕ) : ℝ) *
            jump (f (g e).1) (f (g e).2)) / k := by
      rw [sum_div]
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ F
      · rw [if_pos he, Nat.cast_sub (hb e)]
        simp [y, he]
        field_simp
      · simp [y, he]
        ring
    change 1 ≤ ∑ e, y e * jump (f (g e).1) (f (g e).2)
    rw [hdiv]
    have hle := (div_le_div_iff_of_pos_right hkreal).2 hcutreal
    rwa [div_self hkreal.ne'] at hle
  obtain ⟨C, hCpar, hcorr⟩ :=
    weighted_parity_set hl T y hy hycut (fun e => |w e|) (fun e => abs_nonneg _)
  have hF' (f : V → ZMod 2) :
      (∑ e ∈ F, (f (g e).1 + f (g e).2)) = ∑ v ∈ T, f v := by
    rw [← hF f]
    exact (sum_coe_sort F (fun e => f (g e).1 + f (g e).2)).symm
  refine ⟨F ∆ C, ?_, ?_⟩
  · intro f
    rw [sum_symmDiff, hCpar f, ← hF' f]
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  · have hfull (P : Finset E) (z : E → ℝ) :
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

/-- Prescribe rational edge rates under all signed odd-cut inequalities. -/
theorem parity_cut_rates (hl : ∀ e, (g e).1 ≠ (g e).2)
    (k : ℕ) (hk : 0 < k) (b : E → ℕ) (hb : ∀ e, b e ≤ k)
    (hc : ∀ (f : V → Bool) (F : Finset E),
      Odd (∑ e ∈ F, jump (f (g e).1) (f (g e).2)) →
      k ≤ ∑ e, (if e ∈ F then k - b e else b e) *
        jump (f (g e).1) (f (g e).2)) :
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

#print axioms parity_cut_rates

/-- Prescribe rational edge rates up to two thirds under the cut inequalities. -/
theorem parity_rates (hl : ∀ e, (g e).1 ≠ (g e).2)
    (k : ℕ) (hk : 0 < k) (b : E → ℕ) (hb : ∀ e, 3 * b e ≤ 2 * k)
    (hc : ∀ (f : V → Bool) (e : E), f (g e).1 ≠ f (g e).2 →
      2 * b e ≤ ∑ a, b a * jump (f (g a).1) (f (g a).2)) :
    ∃ q : ℕ, 0 < q ∧ ∃ D : Fin (k * q) → Finset E,
      (∀ i, EvenState g (D i)) ∧
      ∀ e, (∑ i, if e ∈ D i then 1 else 0) = q * b e := by
  have hbk (e : E) : b e ≤ k := by
    have he := hb e
    omega
  apply parity_cut_rates hl k hk b hbk
  intro f F hodd
  let j (e : E) := jump (f (g e).1) (f (g e).2)
  let t := ∑ e ∈ F, j e
  have htodd : Odd t := hodd
  change k ≤ ∑ e, (if e ∈ F then k - b e else b e) * j e
  by_cases ht : t = 1
  · have htpos : 0 < t := by omega
    obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ a : F, j a.val) ≠ 0 by
        rw [show (∑ a : F, j a.val) = t by
          exact sum_coe_sort F j]
        omega)
    have hejump : j e.val = 1 := by
      unfold j at he ⊢
      by_cases hne : f (g e.val).1 = f (g e.val).2
      · simp [jump,hne] at he
      · simp [jump,hne]
    have hcross : f (g e.val).1 ≠ f (g e.val).2 := by
      intro heq
      simp [j,jump,heq] at hejump
    have hother (a : F) (ha : a ≠ e) : j a.val = 0 := by
      have hle : j a.val + j e.val ≤ t := by
        rw [show t = ∑ z : F, j z.val by exact (sum_coe_sort F j).symm]
        exact add_le_sum (s := univ) (f := fun z : F => j z.val)
          (fun _ _ => Nat.zero_le _) (mem_univ a) (mem_univ e) ha
      omega
    have hFbase : (∑ a ∈ F, b a * j a) = b e.val := by
      rw [← sum_coe_sort F]
      rw [sum_eq_single e]
      · rw [hejump,mul_one]
      · intro a _ ha
        rw [hother a ha,mul_zero]
      simp
    have hFmod : (∑ a ∈ F, (k - b a) * j a) = k - b e.val := by
      rw [← sum_coe_sort F]
      rw [sum_eq_single e]
      · rw [hejump,mul_one]
      · intro a _ ha
        rw [hother a ha,mul_zero]
      simp
    have hout : (∑ a ∈ univ \ F,
        (if a ∈ F then k - b a else b a) * j a) =
        ∑ a ∈ univ \ F, b a * j a := by
      apply sum_congr rfl
      intro a ha
      simp [(mem_sdiff.mp ha).2]
    have hmodparts := sum_sdiff (subset_univ F)
      (f := fun a => (if a ∈ F then k - b a else b a) * j a)
    have hbaseparts := sum_sdiff (subset_univ F) (f := fun a => b a * j a)
    have hbase := hc f e.val hcross
    change 2 * b e.val ≤ ∑ a, b a * j a at hbase
    rw [hout] at hmodparts
    have hFmod' : (∑ a ∈ F, (if a ∈ F then k - b a else b a) * j a) =
        k - b e.val := by
      calc
        _ = ∑ a ∈ F, (k - b a) * j a := by
          apply sum_congr rfl
          intro a ha
          simp [ha]
        _ = _ := hFmod
    rw [hFmod'] at hmodparts
    rw [hFbase] at hbaseparts
    rw [← hbaseparts] at hbase
    have houtLower : b e.val ≤ ∑ a ∈ univ \ F, b a * j a := by
      have hadd : b e.val + b e.val ≤
          b e.val + ∑ a ∈ univ \ F, b a * j a := by
        simpa [two_mul,add_comm,add_left_comm] using hbase
      exact Nat.le_of_add_le_add_left hadd
    calc
      k ≤ (∑ a ∈ univ \ F, b a * j a) + (k - b e.val) := by omega
      _ = _ := hmodparts
  · have ht3 : 3 ≤ t := by
      obtain ⟨m,hm⟩ := htodd
      rw [hm] at ht ⊢
      omega
    have hterm (e : F) : k * j e.val ≤ 3 * ((k - b e.val) * j e.val) := by
      have he := hb e.val
      have hek := hbk e.val
      unfold j
      by_cases hne : f (g e.val).1 = f (g e.val).2
      · simp [jump,hne]
      · simp [jump,hne]
        omega
    have hsum : k * t ≤ 3 * ∑ e : F, (k - b e.val) * j e.val := by
      calc
        k * t = ∑ e : F, k * j e.val := by
          rw [← mul_sum]
          congr 1
          exact (sum_coe_sort F j).symm
        _ ≤ ∑ e : F, 3 * ((k - b e.val) * j e.val) :=
          sum_le_sum fun e _ => hterm e
        _ = 3 * ∑ e : F, (k - b e.val) * j e.val := by rw [mul_sum]
    have hsub : (∑ e : F, (k - b e.val) * j e.val) ≤
        ∑ e, (if e ∈ F then k - b e else b e) * j e := by
      calc
        _ = ∑ e ∈ F, (k - b e) * j e := sum_coe_sort F _
        _ = ∑ e ∈ F, (if e ∈ F then k - b e else b e) * j e := by
          apply sum_congr rfl
          intro e he
          simp [he]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
    have hkt : 3 * k ≤ k * t := by
      simpa [mul_comm] using Nat.mul_le_mul_left k ht3
    omega

#print axioms parity_rates

end
end RailBridge.Paired
