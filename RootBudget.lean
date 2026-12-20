import TwoPort

/-!
# Root cut budget for complementary colors

A cut of one color needs a repair edge.
If no repair touches the cut, the two colors must occur in each row of positive mass.
At a loopless vertex of degree four, parity then gives two red edges.
-/

namespace RailBridge.TwoPort
open Finset

variable {V E J : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq V]
    [Nontrivial V] {g : E → V × V}

omit [Fintype E] [Fintype J] [DecidableEq V] [Nontrivial V] in
private lemma cut_repair_nonempty {f : V → Bool} (hf : ∃ u v, f u ≠ f v)
    {K S H : Finset E} (hk : ∀ e, f (g e).1 ≠ f (g e).2 → e ∈ K)
    (hc : Connected g (S ∪ H)) (hS : ∀ e ∈ K, e ∉ S) :
    (H ∩ K).Nonempty := by
  by_contra hne
  obtain ⟨u, v, huv⟩ := hf
  apply huv
  apply hc f
  intro e he
  by_contra hdiff
  have heK := hk e hdiff
  rcases mem_union.mp he with heS | heH
  · exact hS e heK heS
  · exact hne ⟨e, mem_inter.mpr ⟨heH, heK⟩⟩

omit [DecidableEq V] [Nontrivial V] in
/-- A nontrivial cut with only one color must have a minimum of one repair edge in the cut. -/
theorem cut_reserve (f : V → Bool) (hf : ∃ u v, f u ≠ f v)
    (K : Finset E) (hk : ∀ e, f (g e).1 ≠ f (g e).2 → e ∈ K)
    {T H : J → Finset E} (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ha : ∀ j, Connected g (T j ∪ H j)) (hb : ∀ j, Connected g ((T j)ᶜ ∪ H j)) :
    (∑ j, if (∀ e ∈ K, e ∈ T j) ∨ (∀ e ∈ K, e ∉ T j) then p j else 0) ≤
      ∑ e ∈ K, Use p H e := by
  rw [use_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs with hm
  · have hne : (H j ∩ K).Nonempty := by
      rcases hm with hall | hnone
      · exact cut_repair_nonempty hf hk (hb j) fun e he h => mem_compl.mp h (hall e he)
      · exact cut_repair_nonempty hf hk (ha j) hnone
    have hcard : (1 : ℝ) ≤ ((H j ∩ K).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcard (hp j)
  · exact mul_nonneg (hp j) (Nat.cast_nonneg _)

/-- Apply `cut_reserve` to the cut around one root vertex `r`. -/
theorem root_reserve (r : V) (K : Finset E) (hk : ∀ e, (g e).1 = r ∨ (g e).2 = r → e ∈ K)
    {T H : J → Finset E} (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ha : ∀ j, Connected g (T j ∪ H j)) (hb : ∀ j, Connected g ((T j)ᶜ ∪ H j)) :
    (∑ j, if (∀ e ∈ K, e ∈ T j) ∨ (∀ e ∈ K, e ∉ T j) then p j else 0) ≤
      ∑ e ∈ K, Use p H e := by
  let f : V → Bool := fun v => decide (v = r)
  have hf : ∃ u v, f u ≠ f v := by
    obtain ⟨u, hu⟩ := exists_ne r
    exact ⟨u, r, by simp [f, hu]⟩
  have hk' : ∀ e, f (g e).1 ≠ f (g e).2 → e ∈ K := by
    intro e hdiff
    apply hk e
    by_contra h
    push_neg at h
    simp [f, h.1, h.2] at hdiff
  exact cut_reserve f hf K hk' p hp ha hb

private lemma both_colors_of_reserve_zero {K : Finset E} {T H : J → Finset E}
    {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hres : (∑ j, if (∀ e ∈ K, e ∈ T j) ∨ (∀ e ∈ K, e ∉ T j) then p j else 0) ≤
      ∑ e ∈ K, Use p H e)
    (hz : ∀ e ∈ K, Use p H e = 0) {j : J} (hj : 0 < p j) :
    (∃ e ∈ K, e ∈ T j) ∧ (∃ e ∈ K, e ∉ T j) := by
  have hsum : (∑ i, if (∀ e ∈ K, e ∈ T i) ∨ (∀ e ∈ K, e ∉ T i) then p i else 0) ≤ 0 := by
    simpa only [sum_eq_zero hz] using hres
  have hterm : (if (∀ e ∈ K, e ∈ T j) ∨ (∀ e ∈ K, e ∉ T j) then p j else 0) ≤ 0 := by
    refine le_trans (Finset.single_le_sum
      (f := fun i => if (∀ e ∈ K, e ∈ T i) ∨ (∀ e ∈ K, e ∉ T i) then p i else 0)
      (fun i _ => ?_) (mem_univ j)) hsum
    dsimp only
    split_ifs
    · exact hp i
    · exact le_rfl
  have hnot : ¬ ((∀ e ∈ K, e ∈ T j) ∨ (∀ e ∈ K, e ∉ T j)) := by
    intro hm
    rw [if_pos hm] at hterm
    exact not_lt_of_ge hterm hj
  push_neg at hnot
  exact ⟨hnot.2, hnot.1⟩

omit [DecidableEq V] [Nontrivial V] in
/-- Zero `Use` on a nontrivial cut gives edges of the two colors in each row with `0 < p j`. -/
theorem cut_both_colors (f : V → Bool) (hf : ∃ u v, f u ≠ f v)
    (K : Finset E) (hk : ∀ e, f (g e).1 ≠ f (g e).2 → e ∈ K)
    {T H : J → Finset E} (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ha : ∀ j, Connected g (T j ∪ H j)) (hb : ∀ j, Connected g ((T j)ᶜ ∪ H j))
    (hz : ∀ e ∈ K, Use p H e = 0) {j : J} (hj : 0 < p j) :
    (∃ e ∈ K, e ∈ T j) ∧ (∃ e ∈ K, e ∉ T j) :=
  both_colors_of_reserve_zero hp (cut_reserve f hf K hk p hp ha hb) hz hj

/-- Zero `Use` on the root cut gives edges of the two colors in each row with `0 < p j`. -/
theorem root_both_colors (r : V) (K : Finset E)
    (hk : ∀ e, (g e).1 = r ∨ (g e).2 = r → e ∈ K)
    {T H : J → Finset E} (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ha : ∀ j, Connected g (T j ∪ H j)) (hb : ∀ j, Connected g ((T j)ᶜ ∪ H j))
    (hz : ∀ e ∈ K, Use p H e = 0) {j : J} (hj : 0 < p j) :
    (∃ e ∈ K, e ∈ T j) ∧ (∃ e ∈ K, e ∉ T j) :=
  both_colors_of_reserve_zero hp (root_reserve r K hk p hp ha hb) hz hj

omit [Fintype E] [Fintype J] [Nontrivial V] in
private lemma even_root_degree {r : V} {K S : Finset E}
    (hk : ∀ e, e ∈ K ↔ (g e).1 = r ∨ (g e).2 = r)
    (hloop : ∀ e ∈ K, (g e).1 ≠ (g e).2) (heven : EvenState g S) :
    2 ∣ (S ∩ K).card := by
  let f : V → ZMod 2 := fun v => if v = r then 1 else 0
  have hsum : (∑ e ∈ S, (f (g e).1 + f (g e).2)) = 0 := heven f
  have hterm (e : E) : f (g e).1 + f (g e).2 = if e ∈ K then (1 : ZMod 2) else 0 := by
    by_cases he : e ∈ K
    · rw [if_pos he]
      have hne := hloop e he
      rcases (hk e).mp he with h1 | h2
      · have h2 : (g e).2 ≠ r := fun h => hne (h1.trans h.symm)
        simp [f, h1, h2]
      · have h1 : (g e).1 ≠ r := fun h => hne (h.trans h2.symm)
        simp [f, h1, h2]
    · rw [if_neg he]
      have hni : ¬ ((g e).1 = r ∨ (g e).2 = r) := fun h => he ((hk e).mpr h)
      push_neg at hni
      simp [f, hni.1, hni.2]
  have hcard : ((S ∩ K).card : ZMod 2) = 0 := by
    calc
      ((S ∩ K).card : ZMod 2) = ∑ _ ∈ S ∩ K, (1 : ZMod 2) := by simp
      _ = ∑ e ∈ S, if e ∈ K then (1 : ZMod 2) else 0 := by
        rw [← sum_filter, filter_mem_eq_inter]
      _ = ∑ e ∈ S, (f (g e).1 + f (g e).2) := sum_congr rfl fun e _ => (hterm e).symm
      _ = 0 := hsum
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd (S ∩ K).card 2).mp hcard

/-- At a loopless vertex of degree 4, zero `Use` and `EvenState g (T j)` give 2 red edges in `K`. -/
theorem root_quartic_two_red (r : V) (K : Finset E)
    (hk : ∀ e, e ∈ K ↔ (g e).1 = r ∨ (g e).2 = r)
    (hloop : ∀ e ∈ K, (g e).1 ≠ (g e).2) (hcard : K.card = 4)
    {T H : J → Finset E} (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ha : ∀ j, Connected g (T j ∪ H j)) (hb : ∀ j, Connected g ((T j)ᶜ ∪ H j))
    (hz : ∀ e ∈ K, Use p H e = 0) {j : J} (hj : 0 < p j)
    (heven : EvenState g (T j)) :
    (T j ∩ K).card = 2 := by
  obtain ⟨⟨e₁, he₁K, he₁T⟩, ⟨e₂, he₂K, he₂T⟩⟩ :=
    root_both_colors r K (fun e h => (hk e).mpr h) p hp ha hb hz hj
  have hpos : 0 < (T j ∩ K).card := card_pos.mpr ⟨e₁, mem_inter.mpr ⟨he₁T, he₁K⟩⟩
  have hlt : (T j ∩ K).card < 4 := by
    rw [← hcard]
    exact card_lt_card ((ssubset_iff_of_subset inter_subset_right).mpr
      ⟨e₂, he₂K, fun h => he₂T (mem_inter.mp h).1⟩)
  obtain ⟨m, hm⟩ := even_root_degree hk hloop heven
  omega

#print axioms cut_reserve
#print axioms root_reserve
#print axioms cut_both_colors
#print axioms root_both_colors
#print axioms root_quartic_two_red

end RailBridge.TwoPort
