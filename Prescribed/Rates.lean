import Prescribed.Rows

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y v : V} {M : V → Finset E}
    {D : Finset E} {L : Finset (SearchGroup V E)} {U : Finset V}
    {q : ℕ} {X : Fin (3 * q) → Finset E}

omit [Fintype V] [Fintype E] in
theorem sum_inter_counts (S : Finset E) :
    (∑ i, (X i ∩ S).card) =
      ∑ e ∈ S, ∑ i, if e ∈ X i then 1 else 0 := by
  calc
    (∑ i, (X i ∩ S).card) =
        ∑ i, ∑ e ∈ S, if e ∈ X i then 1 else 0 := by
          apply sum_congr rfl
          intro i _
          rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ S, ∑ i, if e ∈ X i then 1 else 0 := by
      rw [sum_comm]

private theorem marked_fee_bound {I : Type} [Fintype I] (d m : I → ℕ) (q : ℕ)
    (hcard : Fintype.card I = 3 * q)
    (hmark : (∑ i, if Odd (m i) then 1 else 0) = 2 * q)
    (hgood : ∀ i, Odd (m i) → d i = 2) :
    (∑ i, if d i = 2 then (0 : ℕ) else if d i = 4 then 2 else 3) ≤ 3 * q := by
  have hle : (∑ i, if d i = 2 then (0 : ℕ) else if d i = 4 then 2 else 3) ≤
      ∑ i, if Odd (m i) then 0 else 3 := by
    apply sum_le_sum
    intro i _
    by_cases hm : Odd (m i)
    · rw [if_pos hm, hgood i hm]
      simp
    by_cases h2 : d i = 2 <;> by_cases h4 : d i = 4 <;> simp [hm, h2, h4]
  have htotal : (∑ i, if Odd (m i) then 0 else 3) +
      3 * (∑ i, if Odd (m i) then 1 else 0) = 3 * (3 * q) := by
    calc
      _ = ∑ i, ((if Odd (m i) then 0 else 3) +
          3 * (if Odd (m i) then 1 else 0)) := by
            rw [mul_sum, sum_add_distrib]
      _ = ∑ _ : I, 3 := by
        apply sum_congr rfl
        intro i _
        by_cases hm : Odd (m i) <;> simp [hm]
      _ = 3 * (3 * q) := by simp [hcard, mul_comm, mul_left_comm]
  omega

private theorem odd_contact_fee_bound {I : Type} [Fintype I] (d : I → ℕ) (q : ℕ)
    (hcard : Fintype.card I = 3 * q) (hodd : ∀ i, d i = 1 ∨ d i = 3)
    (hmean : (∑ i, d i) ≤ 6 * q) :
    (∑ i, if d i + 1 = 2 then (0 : ℕ) else if d i + 1 = 4 then 2 else 3) ≤
      3 * q := by
  have hfee : (∑ i, if d i + 1 = 2 then (0 : ℕ) else if d i + 1 = 4 then 2 else 3) =
      2 * (∑ i, if d i = 3 then 1 else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rcases hodd i with hi | hi <;> simp [hi]
  have hdegrees : (∑ i, d i) = 3 * q +
      2 * (∑ i, if d i = 3 then 1 else 0) := by
    calc
      _ = ∑ i, (1 + 2 * (if d i = 3 then 1 else 0)) := by
        apply sum_congr rfl
        intro i _
        rcases hodd i with hi | hi <;> simp [hi]
      _ = 3 * q + 2 * (∑ i, if d i = 3 then 1 else 0) := by
        rw [sum_add_distrib, ← mul_sum]
        simp [hcard]
  omega

private theorem even_contact_fee_bound {I : Type} [Fintype I] (d : I → ℕ) (q : ℕ)
    (hcard : Fintype.card I = 3 * q) (heven : ∀ i, d i = 0 ∨ d i = 2)
    (hmean : 4 * q ≤ ∑ i, d i) :
    (∑ i, if d i = 2 then (0 : ℕ) else if d i = 4 then 2 else 3) ≤ 3 * q := by
  have hfee : (∑ i, if d i = 2 then (0 : ℕ) else if d i = 4 then 2 else 3) =
      3 * (∑ i, if d i = 0 then 1 else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rcases heven i with hi | hi <;> simp [hi]
  have hdegrees : (∑ i, d i) = 2 * (∑ i, if d i = 2 then 1 else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rcases heven i with hi | hi <;> simp [hi]
  have htotal : (∑ i, if d i = 0 then 1 else 0) +
      (∑ i, if d i = 2 then 1 else 0) = 3 * q := by
    calc
      _ = ∑ i, ((if d i = 0 then 1 else 0) +
          (if d i = 2 then 1 else 0)) := by rw [sum_add_distrib]
      _ = ∑ _ : I, 1 := by
        apply sum_congr rfl
        intro i _
        rcases heven i with hi | hi <;> simp [hi]
      _ = 3 * q := by simp [hcard]
  omega

theorem contact_fee_bound (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V) (S : Finset V)
    (hcontact : ∀ v ∈ S, Touch g r v)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hr : ∀ i, Disjoint (X i) (star g r))
    (hparity : ∀ i v, Odd (X i ∩ star g v).card ↔ v ∈ S)
    (hb : ∀ e ∉ star g r,
      (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2))
    (hs : ∀ v ≠ r, ¬ Touch g r v →
      (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * 2)
    (hhigh : ∀ v, Touch g r v → v ∉ S →
      ∃ e ∈ star g v \ star g r, e ∉ D) :
    ∀ v ≠ r,
      (∑ i, if (X i ∩ star g v).card + (if v ∈ S then 1 else 0) = 2
        then (0 : ℕ)
        else if (X i ∩ star g v).card + (if v ∈ S then 1 else 0) = 4
          then 2 else 3) ≤ 3 * q := by
  intro v hvr
  have hdegree4 (i) : (X i ∩ star g v).card ≤ 4 :=
    (card_le_card inter_subset_right).trans_eq (hg.degree v)
  have residual_eq (ht : Touch g r v) (i) :
      X i ∩ star g v = X i ∩ (star g v \ star g r) := by
    rw [← inter_sdiff_assoc]
    exact (sdiff_eq_self_of_disjoint ((hr i).mono_left inter_subset_left)).symm
  have residual_sum (ht : Touch g r v) :
      (∑ i, (X i ∩ star g v).card) =
        ∑ e ∈ star g v \ star g r, ∑ i, if e ∈ X i then 1 else 0 := by
    calc
      _ = ∑ i, (X i ∩ (star g v \ star g r)).card := by
        apply sum_congr rfl
        intro i _
        rw [residual_eq ht i]
      _ = _ := sum_inter_counts (X := X) (star g v \ star g r)
  by_cases hvS : v ∈ S
  · simp only [if_pos hvS]
    have ht := hcontact v hvS
    apply odd_contact_fee_bound (d := fun i => (X i ∩ star g v).card) q
    · simp
    · intro i
      have hodd := (hparity i v).mpr hvS
      have hle : (X i ∩ star g v).card ≤ 3 := by
        rw [residual_eq ht i]
        exact (card_le_card inter_subset_right).trans_eq (ht.residual_three hg h6 hn)
      obtain ⟨k, hk⟩ := hodd
      omega
    · rw [residual_sum ht]
      calc
        _ ≤ ∑ _e ∈ star g v \ star g r, 2 * q := by
          apply sum_le_sum
          intro e her
          rw [hb e (mem_sdiff.mp her).2]
          by_cases heD : e ∈ D <;> simp [heD] <;> omega
        _ = 6 * q := by
          rw [sum_const, ht.residual_three hg h6 hn, smul_eq_mul]
          omega
  simp only [if_neg hvS]
  by_cases ht : Touch g r v
  · apply even_contact_fee_bound (d := fun i => (X i ∩ star g v).card) q
    · simp
    · intro i
      have heven := Nat.not_odd_iff_even.mp (mt (hparity i v).mp hvS)
      have hle : (X i ∩ star g v).card ≤ 3 := by
        rw [residual_eq ht i]
        exact (card_le_card inter_subset_right).trans_eq (ht.residual_three hg h6 hn)
      obtain ⟨k, hk⟩ := heven
      omega
    · obtain ⟨e, heResidual, heHigh⟩ := hhigh v ht hvS
      have heCount : (∑ i, if e ∈ X i then 1 else 0) = 2 * q := by
        rw [hb e (mem_sdiff.mp heResidual).2, if_neg heHigh]
        omega
      have hrest : 2 * q ≤
          ∑ a ∈ (star g v \ star g r).erase e,
            ∑ i, if a ∈ X i then 1 else 0 := by
        calc
          2 * q = ∑ _a ∈ (star g v \ star g r).erase e, q := by
            rw [sum_const, card_erase_of_mem heResidual,
              ht.residual_three hg h6 hn, smul_eq_mul]
          _ ≤ _ := by
            apply sum_le_sum
            intro a ha
            have ha' := mem_of_mem_erase ha
            rw [hb a (mem_sdiff.mp ha').2]
            by_cases haD : a ∈ D
            · simp [haD]
            · simp [haD]
              omega
      rw [residual_sum ht]
      have hsplit :
          (∑ a ∈ (star g v \ star g r).erase e,
              ∑ i, if a ∈ X i then 1 else 0) +
            (∑ i, if e ∈ X i then 1 else 0) =
          ∑ a ∈ star g v \ star g r, ∑ i, if a ∈ X i then 1 else 0 :=
        sum_erase_add (star g v \ star g r)
          (fun a => ∑ i, if a ∈ X i then 1 else 0) heResidual
      calc
        4 * q = 2 * q + 2 * q := by omega
        _ ≤ (∑ a ∈ (star g v \ star g r).erase e,
              ∑ i, if a ∈ X i then 1 else 0) +
            (∑ i, if e ∈ X i then 1 else 0) :=
          add_le_add hrest heCount.symm.le
        _ = _ := hsplit
  · apply marked_fee_bound
      (d := fun i => (X i ∩ star g v).card)
      (m := fun i => (X i ∩ M v).card) q
    · simp
    · simpa [mul_comm] using hs v hvr ht
    · intro i hmark
      have hmarkLe : (X i ∩ M v).card ≤ 2 :=
        (card_le_card inter_subset_right).trans_eq (hm v).2
      obtain ⟨a, ha⟩ := hmark
      have hmarkOne : (X i ∩ M v).card = 1 := by omega
      have hsub : X i ∩ M v ⊆ X i ∩ star g v := by
        intro e heM
        exact mem_inter.mpr ⟨(mem_inter.mp heM).1, (hm v).1 (mem_inter.mp heM).2⟩
      have hpositive : 1 ≤ (X i ∩ star g v).card := by
        rw [← hmarkOne]
        exact card_le_card hsub
      have heven := Nat.not_odd_iff_even.mp (mt (hparity i v).mp hvS)
      have hne4 : (X i ∩ star g v).card ≠ 4 := by
        intro hfour
        have heq : X i ∩ star g v = star g v :=
          eq_of_subset_of_card_le inter_subset_right (by rw [hg.degree v, hfour])
        have hMX : M v ⊆ X i := by
          intro e heM
          exact (mem_inter.mp (heq.symm ▸ (hm v).1 heM)).1
        have : (X i ∩ M v).card = 2 := by
          rw [inter_eq_right.mpr hMX, (hm v).2]
        omega
      obtain ⟨k, hk⟩ := heven
      have hle := hdegree4 i
      omega

theorem SearchGroups.terminal_fee_bound (h : SearchGroups g y U L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hu : insert y U = (univ.erase r).erase x)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (hd : LowEdges L D) (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hr : ∀ i, Disjoint (X i) (star g r))
    (he : ∀ i, ∀ z : V → ZMod 2,
      (∑ e ∈ X i, (z (g e).1 + z (g e).2)) = z x + z y)
    (hb : ∀ e ∉ star g r,
      (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2))
    (hs : ∀ v ≠ r, ¬ Touch g r v →
      (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * 2) :
    ∀ v ≠ r,
      (∑ i, if (X i ∩ star g v).card + (if v = x ∨ v = y then 1 else 0) = 2
        then (0 : ℕ)
        else if (X i ∩ star g v).card + (if v = x ∨ v = y then 1 else 0) = 4
          then 2 else 3) ≤ 3 * q := by
  let S : Finset V := {x, y}
  have hcontact : ∀ v ∈ S, Touch g r v := by
    intro v hv
    rcases mem_insert.mp hv with hvx | hvy
    · subst v
      exact hx
    · have hvyeq := mem_singleton.mp hvy
      subst v
      exact hy
  have hparity : ∀ i v, Odd (X i ∩ star g v).card ↔ v ∈ S := by
    intro i v
    by_cases hvx : v = x
    · subst v
      have heSwap (z : V → ZMod 2) :
          (∑ e ∈ X i, (z (g e).1 + z (g e).2)) = z y + z x := by
        rw [he i z, add_comm]
      simpa [S] using
        (terminal_degree (x := y) (y := x) (v := x) heSwap hxy)
    · simpa [S, hvx] using
        (terminal_degree (x := x) (y := y) (v := v) (he i) hvx)
  have hhigh : ∀ v, Touch g r v → v ∉ S →
      ∃ e ∈ star g v \ star g r, e ∉ D := by
    intro v ht hvS
    have hvx : v ≠ x := fun hvx => hvS (by simp [S, hvx])
    have hvy : v ≠ y := fun hvy => hvS (by simp [S, hvy])
    have hvr : v ≠ r := ht.1.symm
    have hvdel : v ∈ (univ.erase r).erase x := by simp [hvr, hvx]
    rw [← hu] at hvdel
    have hvU : v ∈ U := (mem_insert.mp hvdel).resolve_left hvy
    obtain ⟨c, hc, _, hlink⟩ := h.parent v hvU
    have hlinkEdge := (h.incident c hc).1
    have hlinkData := (h.without_two hl hu hc).2.2.2 hlinkEdge
    have hlinkRoot : c.link ∉ star g r := fun her =>
      (mem_sdiff.mp hlinkData).2 (mem_union_left _ her)
    exact ⟨c.link, mem_sdiff.mpr ⟨hlink, hlinkRoot⟩, (hd c hc).1⟩
  simpa [S] using contact_fee_bound hg h6 hn S hcontact hm hr hparity hb hs hhigh

#print axioms contact_fee_bound
#print axioms SearchGroups.terminal_fee_bound

end
end RailBridge.Paired
