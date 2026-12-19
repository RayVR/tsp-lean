import LongCuts

/-!
# Outlet bounds for a partner child

A partner child has constant port parity that is the same as the root pattern.
All other children have positive weight in `corner 0`.
If the constant parity is `true`, each nonconstant cut has a minimum of twelve outlet edges.
If the constant parity is `false`, a cut has a minimum of twelve outlet edges or has only the partner on one side.
A cut that isolates the partner has three or more internal edges.
-/

namespace CutParityLaw

open Finset

noncomputable section

variable {I B : Type} [Fintype I] [Fintype B]

private theorem corner0_bit_count (q : Pattern) (hq : 0 < corner 0 q.1 q.2) (b : Bool) :
    (∑ j : Fin 4, if parity q j = b then 1 else 0) = 2 := by
  rw [Fin.sum_univ_four]
  rcases q with ⟨s, c⟩
  fin_cases s <;> cases c <;> cases b <;>
    simp_all [corner, parity, stateBit, baseBit]

omit [Fintype I] in
private theorem crossing_not (g : B → I × I) (w : I → Bool) :
    crossing g (fun _ => 1) (fun i => !w i) = crossing g (fun _ => 1) w := by
  apply sum_congr rfl
  intro b _
  dsimp only
  cases w (g b).1 <;> cases w (g b).2 <;> rfl

omit [Fintype I] [Fintype B] in
private theorem nonconstant_not {w : I → Bool} (hn : PathSubtour.Nonconstant w) :
    PathSubtour.Nonconstant (fun i => !w i) := by
  obtain ⟨a, b, hab⟩ := hn
  exact ⟨a, b, by simpa using hab⟩

omit [Fintype I] [Fintype B] in
private theorem root_sum_compl (a : Fin 4 → I) (w : I → Bool) :
    (∑ j : Fin 4, (!w (a j)).toNat) + (∑ j : Fin 4, (w (a j)).toNat) = 4 := by
  rw [← sum_add_distrib]
  calc
    (∑ j : Fin 4, ((!w (a j)).toNat + (w (a j)).toNat)) = ∑ _ : Fin 4, 1 :=
      sum_congr rfl fun j _ => by cases w (a j) <;> rfl
    _ = 4 := by simp

omit [Fintype B] in
private theorem filter_card_add_compl (w : I → Bool) :
    (univ.filter fun i => w i = true).card + (univ.filter fun i => w i = false).card =
      Fintype.card I := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset I)) (p := fun i => w i = true)
  simpa [Bool.not_eq_true, card_univ] using h

private theorem true_crossing_le [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    {v : I} {p : Pattern} (hp : ∀ j, parity p j = true)
    {t : I → Pattern} (htv : ∀ j, parity (t v) j = true)
    (ht : ∀ i, i ≠ v → 0 < corner 0 (t i).1 (t i).2)
    {S : Finset B}
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (w : I → Bool) (hw : ∀ b ∈ S, w (lower e b).1 = w (lower e b).2) :
    crossing (lower e) (fun _ => 1) w ≤
      2 * ((univ.filter fun i => w i = true).erase v).card := by
  let d (q : I × Fin 4) : ℕ :=
    if w q.1 = true ∧ parity (t q.1) q.2 = false then 1 else 0
  have htot := pin_total hu d
  have hlhs : (∑ i, ∑ j, d (i, j)) =
      2 * ((univ.filter fun i => w i = true).erase v).card := by
    have hinner (i : I) : (∑ j, d (i, j)) = if i ∈ (univ.filter fun k => w k = true).erase v then 2 else 0 := by
      by_cases hiv : i = v
      · subst hiv
        simp [d, htv]
      · cases hwi : w i
        · simp [d, hwi, hiv]
        · simp [d, hwi, hiv, corner0_bit_count (t i) (ht i hiv) false]
    calc
      (∑ i, ∑ j, d (i, j)) =
          ∑ i, if i ∈ (univ.filter fun k => w k = true).erase v then 2 else 0 :=
        sum_congr rfl fun i _ => hinner i
      _ = 2 * ((univ.filter fun i => w i = true).erase v).card := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]
  have hroot : (∑ j, d (u j)) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    simp [d, hr j, hp j]
  have hedge : crossing (lower e) (fun _ => 1) w ≤ ∑ b, (d (e b).2 + d (e b).1) := by
    refine sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ S
    · simp [hw b hb]
    · have h1 : parity (t (e b).1.1) (e b).1.2 = false :=
        Bool.eq_false_iff.mpr (mt (he b).1.mp hb)
      have h2 : parity (t (e b).2.1) (e b).2.2 = false :=
        Bool.eq_false_iff.mpr (mt (he b).2.mp hb)
      simp only [lower, d, h1, h2, and_true]
      cases w (e b).1.1 <;> cases w (e b).2.1 <;> decide
  omega

private theorem partner_outlet_true_side [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    {v : I} (hv0 : (u 0).1 = v)
    {p : Pattern} (hp : ∀ j, parity p j = true)
    {t : I → Pattern} (htv : ∀ j, parity (t v) j = true)
    (ht : ∀ i, i ≠ v → 0 < corner 0 (t i).1 (t i).2)
    {S : Finset B}
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (w : I → Bool) (hn : PathSubtour.Nonconstant w)
    (hw : ∀ b ∈ S, w (lower e b).1 = w (lower e b).2)
    (hwv : w v = true) :
    12 ≤ outlet (lower e) (Prod.fst ∘ u) w ∧
      12 ≤ outlet (lower e) (Prod.fst ∘ u) (fun i => !w i) := by
  let s : ℕ := ∑ j : Fin 4, (w (u j).1).toNat
  have hs_pos : 1 ≤ s := by
    have h0 : (w (u 0).1).toNat ≤ s :=
      single_le_sum (f := fun j : Fin 4 => (w (u j).1).toNat) (fun _ _ => Nat.zero_le _) (mem_univ 0)
    simpa [hv0, hwv] using h0
  have hs_le : s ≤ 4 := by
    calc
      s ≤ ∑ _ : Fin 4, 1 := sum_le_sum fun j _ => by cases w (u j).1 <;> decide
      _ = 4 := by simp
  have hs_even : Even s := by
    let m (b : B) : ℕ := if b ∈ S then 1 else 0
    have hm : ∀ b, (parity (t (e b).1.1) (e b).1.2).toNat = m b % 2 ∧
        (parity (t (e b).2.1) (e b).2.2).toNat = m b % 2 := by
      intro b
      by_cases hb : b ∈ S
      · simp [m, hb, (he b).1.mpr hb, (he b).2.mpr hb]
      · simp [m, hb, Bool.eq_false_iff.mpr (mt (he b).1.mp hb),
          Bool.eq_false_iff.mpr (mt (he b).2.mp hb)]
    have hbal := pin_balance hu p t m hr hm (fun q => w q.1)
    have hchild : Even (∑ i : I, pins (t i) (fun _ => w i)) :=
      even_sum _ fun i _ => pins_constant (t i) (w i)
    have hcross : crossing e m (fun q => w q.1) = 0 := by
      refine sum_eq_zero fun b _ => ?_
      by_cases hb : b ∈ S
      · have hwb := hw b hb
        simp [lower] at hwb
        simp [hwb]
      · simp [m, hb]
    have hpins : pins p ((fun q => w q.1) ∘ u) = s := by
      unfold pins
      refine sum_congr rfl fun j _ => ?_
      dsimp only [Function.comp_apply]
      cases hwj : w (u j).1 <;> simp [hp j, hwj]
    rw [hcross, zero_add, hpins] at hbal
    exact (Nat.even_add.mp hbal).mp hchild
  have hT_bound : crossing (lower e) (fun _ => 1) w + 2 ≤
      2 * (univ.filter fun i => w i = true).card := by
    have h1 := true_crossing_le hu hp htv ht hr he w hw
    have hvmem : v ∈ univ.filter fun i => w i = true := by simp [hwv]
    have hcard := card_erase_add_one hvmem
    omega
  have hF_bound : crossing (lower e) (fun _ => 1) w ≤
      2 * (univ.filter fun i => w i = false).card := by
    have h1 := true_crossing_le hu hp htv ht hr he (fun i => !w i) (fun b hb => by simp [hw b hb])
    rw [crossing_not] at h1
    dsimp only at h1
    have hsub : ((univ.filter fun i => (!w i) = true).erase v).card ≤
        (univ.filter fun i => w i = false).card := by
      have hfilt : (univ.filter fun i => (!w i) = true) = univ.filter fun i => w i = false := by
        ext i
        simp
      rw [hfilt]
      exact card_erase_le
    omega
  have hroot4 := root_sum_compl (Prod.fst ∘ u) w
  have hs_cases : s = 2 ∨ s = 4 := by
    obtain ⟨k, hk⟩ := hs_even
    omega
  rcases hs_cases with hs2 | hs4
  · have hout_w : outlet (lower e) (Prod.fst ∘ u) w = crossing (lower e) (fun _ => 1) w + 2 := by
      unfold outlet
      simpa [Function.comp_apply, s] using congrArg (crossing (lower e) (fun _ => 1) w + ·) hs2
    have h12 : 12 ≤ outlet (lower e) (Prod.fst ∘ u) w := by
      rcases hd w hn with h | hlt | hlt <;> omega
    refine ⟨h12, ?_⟩
    unfold outlet at h12 ⊢
    rw [crossing_not]
    simp only [Function.comp_apply] at h12 hroot4 ⊢
    omega
  · have hfn : PathSubtour.Nonconstant (fun i => !w i) := nonconstant_not hn
    have hroot_not : (∑ j : Fin 4, (!w (u j).1).toNat) = 0 := by
      simp only [Function.comp_apply] at hroot4
      dsimp only [s] at hs4
      omega
    have hout_not : outlet (lower e) (Prod.fst ∘ u) (fun i => !w i) =
        crossing (lower e) (fun _ => 1) w := by
      unfold outlet
      rw [crossing_not]
      simp only [Function.comp_apply, hroot_not, add_zero]
    have hfilt_t : (univ.filter fun i => (!w i) = true) = univ.filter fun i => w i = false := by
      ext i
      simp
    have hfilt_f : (univ.filter fun i => (!w i) = false) = univ.filter fun i => w i = true := by
      ext i
      simp
    have h12 : 12 ≤ outlet (lower e) (Prod.fst ∘ u) (fun i => !w i) := by
      rcases hd (fun i => !w i) hfn with h | hlt | hlt
      · exact h
      · rw [hfilt_t, hout_not] at hlt
        omega
      · rw [hfilt_f, hout_not] at hlt
        omega
    refine ⟨?_, h12⟩
    unfold outlet
    simp only [Function.comp_apply]
    omega

/-- If all partner and root bits equal `true`, each cut in the proof has twelve or more outlet edges. -/
theorem partner_outlet_true {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (v : I) (hv0 : (u 0).1 = v)
    (p : Pattern) (hp : ∀ j, parity p j = true)
    (t : I → Pattern) (htv : ∀ j, parity (t v) j = true)
    (ht : ∀ i, i ≠ v → 0 < corner 0 (t i).1 (t i).2)
    (S : Finset B)
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (z : I → Bool) (hn : PathSubtour.Nonconstant z)
    (hz : ∀ b ∈ S, z (lower e b).1 = z (lower e b).2) :
    12 ≤ outlet (lower e) (Prod.fst ∘ u) z := by
  cases hzv : z v
  · have h := (partner_outlet_true_side hu hd hv0 hp htv ht hr he (fun i => !z i)
      (nonconstant_not hn) (fun b hb => by simp [hz b hb]) (by simp [hzv])).2
    simpa only [Bool.not_not] using h
  · exact (partner_outlet_true_side hu hd hv0 hp htv ht hr he z hn hz hzv).1

private theorem singleton_crossing_ge_three [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (hinj : Function.Injective (Prod.fst ∘ u))
    {v : I} (hv0 : (u 0).1 = v)
    (w : I → Bool) (hn : PathSubtour.Nonconstant w)
    (hsingle : (univ.filter fun i => w i = true) = {v}) :
    3 ≤ crossing (lower e) (fun _ => 1) w := by
  have hw_iff (i : I) : w i = true ↔ i = v := by
    have hmem : i ∈ univ.filter (fun k => w k = true) ↔ i ∈ ({v} : Finset I) := by
      rw [hsingle]
    simpa using hmem
  have hwv : w v = true := (hw_iff v).mpr rfl
  have hroot_one : (∑ j : Fin 4, (w (u j).1).toNat) = 1 := by
    have hterm (j : Fin 4) : (w (u j).1).toNat = if j = 0 then 1 else 0 := by
      by_cases hj : j = 0
      · subst hj
        simp [hv0, hwv]
      · have hne : (u j).1 ≠ v := by
          rw [← hv0]
          exact hinj.ne hj
        have hfalse : w (u j).1 = false := Bool.eq_false_iff.mpr (mt (hw_iff _).mp hne)
        simp [hj, hfalse]
    simp [hterm]
  have hinc := pin_incidence_count hu ({v} : Finset I)
  have hroot_inc : (∑ j : Fin 4, if (u j).1 ∈ ({v} : Finset I) then 1 else 0) = 1 := by
    calc
      (∑ j : Fin 4, if (u j).1 ∈ ({v} : Finset I) then 1 else 0) =
          ∑ j : Fin 4, (w (u j).1).toNat := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : (u j).1 = v
        · simp [hj, hwv]
        · have hfalse : w (u j).1 = false := Bool.eq_false_iff.mpr (mt (hw_iff _).mp hj)
          simp [hj, hfalse]
      _ = 1 := hroot_one
  let loops : ℕ := ∑ b : B, if (e b).1.1 = v ∧ (e b).2.1 = v then 1 else 0
  have hedge_inc :
      (∑ b : B, ((if (e b).1.1 ∈ ({v} : Finset I) then 1 else 0) +
        if (e b).2.1 ∈ ({v} : Finset I) then 1 else 0)) =
        crossing (lower e) (fun _ => 1) w + 2 * loops := by
    unfold crossing
    simp only [loops, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases h1 : (e b).1.1 = v <;> by_cases h2 : (e b).2.1 = v
    · simp [lower, h1, h2, hwv]
    · have hf2 : w (e b).2.1 = false := Bool.eq_false_iff.mpr (mt (hw_iff _).mp h2)
      simp [lower, h1, h2, hwv, hf2]
    · have hf1 : w (e b).1.1 = false := Bool.eq_false_iff.mpr (mt (hw_iff _).mp h1)
      simp [lower, h1, h2, hf1, hwv]
    · have hf1 : w (e b).1.1 = false := Bool.eq_false_iff.mpr (mt (hw_iff _).mp h1)
      have hf2 : w (e b).2.1 = false := Bool.eq_false_iff.mpr (mt (hw_iff _).mp h2)
      simp [lower, h1, h2, hf1, hf2]
  rw [hroot_inc, hedge_inc, card_singleton] at hinc
  have hout_eq : outlet (lower e) (Prod.fst ∘ u) w = crossing (lower e) (fun _ => 1) w + 1 := by
    unfold outlet
    simp only [Function.comp_apply, hroot_one]
  have hfalse_pos : 1 ≤ (univ.filter fun i => w i = false).card := by
    obtain ⟨a, b, hab⟩ := hn
    have hex : ∃ i, w i = false := by
      cases ha : w a
      · exact ⟨a, ha⟩
      · cases hb : w b
        · exact ⟨b, hb⟩
        · exact (hab (ha.trans hb.symm)).elim
    obtain ⟨i, hi⟩ := hex
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have hgt2 : 2 < outlet (lower e) (Prod.fst ∘ u) w := by
    rcases hd w hn with h12 | hlt | hlt
    · omega
    · rw [hsingle, card_singleton] at hlt
      omega
    · omega
  omega

private theorem ordinary_subset_card_ge_six [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (h10 : 10 ≤ Fintype.card I)
    {v : I} {p : Pattern} (hp : ∀ j, parity p j = false)
    {t : I → Pattern} (ht : ∀ i, i ≠ v → 0 < corner 0 (t i).1 (t i).2)
    {S : Finset B}
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (W : Finset I) (hWne : W.Nonempty) (hvW : v ∉ W)
    (hWS : ∀ b ∈ S, (lower e b).1 ∈ W ↔ (lower e b).2 ∈ W) :
    6 ≤ W.card := by
  let f : I → Bool := fun i => decide (i ∈ W)
  have hfn : PathSubtour.Nonconstant f := by
    obtain ⟨a, ha⟩ := hWne
    exact ⟨a, v, by simp [f, ha, hvW]⟩
  have hft : (univ.filter fun i => f i = true) = W := by
    ext i
    simp [f]
  have hfS : ∀ b ∈ S, f (lower e b).1 = f (lower e b).2 := by
    intro b hb
    simp [f, hWS b hb]
  have hout_le : outlet (lower e) (Prod.fst ∘ u) f ≤ 2 * W.card := by
    let d (q : I × Fin 4) : ℕ :=
      if f q.1 = true ∧ parity (t q.1) q.2 = false then 1 else 0
    have htot := pin_total hu d
    have hlhs : (∑ i, ∑ j, d (i, j)) = 2 * W.card := by
      have hinner (i : I) : (∑ j, d (i, j)) = if i ∈ W then 2 else 0 := by
        by_cases hi : i ∈ W
        · have hiv : i ≠ v := fun h => hvW (h ▸ hi)
          simp [d, f, hi, corner0_bit_count (t i) (ht i hiv) false]
        · simp [d, f, hi]
      calc
        (∑ i, ∑ j, d (i, j)) = ∑ i, if i ∈ W then 2 else 0 :=
          sum_congr rfl fun i _ => hinner i
        _ = 2 * W.card := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]
    have hroot : (∑ j, d (u j)) = ∑ j : Fin 4, (f (u j).1).toNat := by
      refine sum_congr rfl fun j _ => ?_
      cases hfj : f (u j).1 <;> simp [d, hr j, hp j, hfj]
    have hedge : crossing (lower e) (fun _ => 1) f ≤ ∑ b, (d (e b).2 + d (e b).1) := by
      refine sum_le_sum fun b _ => ?_
      by_cases hb : b ∈ S
      · simp [hfS b hb]
      · have h1 : parity (t (e b).1.1) (e b).1.2 = false :=
          Bool.eq_false_iff.mpr (mt (he b).1.mp hb)
        have h2 : parity (t (e b).2.1) (e b).2.2 = false :=
          Bool.eq_false_iff.mpr (mt (he b).2.mp hb)
        simp only [lower, d, h1, h2, and_true]
        cases f (e b).1.1 <;> cases f (e b).2.1 <;> decide
    unfold outlet
    simp only [Function.comp_apply]
    omega
  have hsum := filter_card_add_compl f
  rw [hft] at hsum
  rcases hd f hfn with h12 | hlt | hlt
  · omega
  · rw [hft] at hlt
    omega
  · omega

/-- For zero partner and root bits, a smaller cut isolates the partner. -/
theorem partner_outlet_false {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (hinj : Function.Injective (Prod.fst ∘ u))
    (h10 : 10 ≤ Fintype.card I)
    (v : I) (hv0 : (u 0).1 = v)
    (p : Pattern) (hp : ∀ j, parity p j = false)
    (t : I → Pattern) (htv : ∀ j, parity (t v) j = false)
    (ht : ∀ i, i ≠ v → 0 < corner 0 (t i).1 (t i).2)
    (S : Finset B)
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (z : I → Bool) (hn : PathSubtour.Nonconstant z)
    (hz : ∀ b ∈ S, z (lower e b).1 = z (lower e b).2) :
    12 ≤ outlet (lower e) (Prod.fst ∘ u) z ∨
      ((univ.filter fun i => z i = true) = {v} ∧ 3 ≤ crossing (lower e) (fun _ => 1) z) ∨
      ((univ.filter fun i => z i = false) = {v} ∧ 3 ≤ crossing (lower e) (fun _ => 1) z) := by
  let T : Finset I := univ.filter fun i => z i = true
  let F : Finset I := univ.filter fun i => z i = false
  by_cases hT : T = {v}
  · exact Or.inr (Or.inl ⟨hT, singleton_crossing_ge_three hu hd hinj hv0 z hn hT⟩)
  · by_cases hF : F = {v}
    · have hF' : (univ.filter fun i => (!z i) = true) = {v} := by
        convert hF using 1
        ext i
        simp [F]
      have h3 := singleton_crossing_ge_three hu hd hinj hv0 (fun i => !z i) (nonconstant_not hn) hF'
      rw [crossing_not] at h3
      exact Or.inr (Or.inr ⟨hF, h3⟩)
    · left
      have hSne (b : B) (hb : b ∈ S) : (lower e b).1 ≠ v ∧ (lower e b).2 ≠ v := by
        constructor
        · intro h1
          have htr := (he b).1.mpr hb
          simp only [lower] at h1
          rw [h1, htv] at htr
          exact Bool.false_ne_true htr
        · intro h2
          have htr := (he b).2.mpr hb
          simp only [lower] at h2
          rw [h2, htv] at htr
          exact Bool.false_ne_true htr
      have hTne : T.Nonempty := by
        obtain ⟨a, b, hab⟩ := hn
        cases ha : z a
        · cases hb : z b
          · exact (hab (ha.trans hb.symm)).elim
          · exact ⟨b, by simp [T, hb]⟩
        · exact ⟨a, by simp [T, ha]⟩
      have hFne : F.Nonempty := by
        obtain ⟨a, b, hab⟩ := hn
        cases ha : z a
        · exact ⟨a, by simp [F, ha]⟩
        · cases hb : z b
          · exact ⟨b, by simp [F, hb]⟩
          · exact (hab (ha.trans hb.symm)).elim
      have herase_ne (A : Finset I) (hAne : A.Nonempty) (hA : A ≠ {v}) : (A.erase v).Nonempty := by
        by_contra hempty
        have hsub : A ⊆ {v} := by
          intro i hi
          rw [mem_singleton]
          by_contra hiv
          exact hempty ⟨i, mem_erase.mpr ⟨hiv, hi⟩⟩
        apply hA
        refine Subset.antisymm hsub ?_
        obtain ⟨a, ha⟩ := hAne
        have hav : a = v := mem_singleton.mp (hsub ha)
        intro i hi
        rw [mem_singleton.mp hi, ← hav]
        exact ha
      have hW1ne : (T.erase v).Nonempty := herase_ne T hTne hT
      have hW2ne : (F.erase v).Nonempty := herase_ne F hFne hF
      have hW1S : ∀ b ∈ S, (lower e b).1 ∈ T.erase v ↔ (lower e b).2 ∈ T.erase v := by
        intro b hb
        obtain ⟨h1, h2⟩ := hSne b hb
        simp [T, h1, h2, hz b hb]
      have hW2S : ∀ b ∈ S, (lower e b).1 ∈ F.erase v ↔ (lower e b).2 ∈ F.erase v := by
        intro b hb
        obtain ⟨h1, h2⟩ := hSne b hb
        simp [F, h1, h2, hz b hb]
      have hW1card := ordinary_subset_card_ge_six hu hd h10 hp ht hr he (T.erase v)
        hW1ne (not_mem_erase v T) hW1S
      have hW2card := ordinary_subset_card_ge_six hu hd h10 hp ht hr he (F.erase v)
        hW2ne (not_mem_erase v F) hW2S
      have hTcard : 6 ≤ T.card := le_trans hW1card card_erase_le
      have hFcard : 6 ≤ F.card := le_trans hW2card card_erase_le
      rcases hd z hn with h12 | hlt | hlt
      · exact h12
      · change 2 * T.card < outlet (lower e) (Prod.fst ∘ u) z at hlt
        omega
      · change 2 * (F.card + 1) < outlet (lower e) (Prod.fst ∘ u) z at hlt
        omega

#print axioms partner_outlet_true
#print axioms partner_outlet_false

end
end CutParityLaw
