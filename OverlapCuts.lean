import MarkedAtoms
import TwoTransfers
import BipartiteMarks
import FlowOverlap

/-!
# Small overlap cuts

In a bipartite atom, two unequal flat labels disagree at four or more vertices.
-/

namespace RailBridge.Binary
open Finset
open Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

omit [DecidableEq E] in
private lemma boundary_level_one (f : V → ZMod 2) :
    boundary g (fun v ↦ decide (v ∈ univ.filter fun q ↦ f q = 1)) =
      (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card := by
  rw [boundary, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro e _
  rcases zmod_two_cases (f (g e).1) with h₁ | h₁ <;>
    rcases zmod_two_cases (f (g e).2) with h₂ | h₂ <;> simp [jump, h₁, h₂]

omit [DecidableEq E] in
private lemma level_card_two {y : E → ZMod 2} {f : V → ZMod 2}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hy : ∀ v a, ((star g v).filter fun e ↦ y e = a).card = 2)
    {a c : ZMod 2} (hf : OnParts g y a f) {v : V} (hv : f v = c) :
    2 ≤ (univ.filter fun q ↦ f q = c).card := by
  have hpos : 0 < ((star g v).filter fun e ↦ y e = a).card := by rw [hy]; omega
  obtain ⟨e, he⟩ := card_pos.mp hpos
  have hes : e ∈ star g v := (mem_filter.mp he).1
  have hea : y e = a := (mem_filter.mp he).2
  have heq : f (g e).1 = f (g e).2 := sub_eq_zero.mp (hf e hea)
  have hend : (g e).1 = v ∨ (g e).2 = v := by
    have hxor : ¬ ((g e).1 = v ↔ (g e).2 = v) := by simpa [Paired.star] using hes
    by_cases h₁ : (g e).1 = v
    · exact .inl h₁
    · right
      by_contra h₂
      exact hxor (by simp [h₁, h₂])
  have h₁ : f (g e).1 = c := by rcases hend with h | h <;> simp_all
  have h₂ : f (g e).2 = c := heq.symm.trans h₁
  have hsub : ({(g e).1, (g e).2} : Finset V) ⊆ univ.filter fun q ↦ f q = c := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [h₁, h₂]
  calc
    2 = ({(g e).1, (g e).2} : Finset V).card := (card_pair (hl e)).symm
    _ ≤ (univ.filter fun q ↦ f q = c).card := card_le_card hsub

private lemma cut_subset_disagreement_stars_zero {y : E → ZMod 2} {u w : V → ZMod 2}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hu : OnParts g y 0 u) (hw : OnParts g y 1 w) :
    (univ.filter fun e ↦ u (g e).1 ≠ u (g e).2) ⊆
      (univ.filter fun v ↦ u v ≠ w v).biUnion
        (fun v ↦ (Paired.star g v).filter fun e ↦ y e = 1) := by
  intro e he
  have hue : u (g e).1 ≠ u (g e).2 := (mem_filter.mp he).2
  have hy1 : y e = 1 := by
    rcases zmod_two_cases (y e) with h0 | h1
    · exact (hue (sub_eq_zero.mp (hu e h0))).elim
    · exact h1
  have hwe : w (g e).1 = w (g e).2 := sub_eq_zero.mp (hw e hy1)
  have hd : u (g e).1 ≠ w (g e).1 ∨ u (g e).2 ≠ w (g e).2 := by
    by_cases h₁ : u (g e).1 ≠ w (g e).1
    · exact .inl h₁
    · right
      intro h₂
      exact hue ((not_ne_iff.mp h₁).trans (hwe.trans h₂.symm))
  rcases hd with hd | hd
  · apply mem_biUnion.mpr
    refine ⟨(g e).1, by simp [hd], ?_⟩
    simp [Paired.star, hl e, Ne.symm (hl e), hy1]
  · apply mem_biUnion.mpr
    refine ⟨(g e).2, by simp [hd], ?_⟩
    simp [Paired.star, hl e, hy1]

private lemma cut_subset_disagreement_stars_one {y : E → ZMod 2} {u w : V → ZMod 2}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hu : OnParts g y 0 u) (hw : OnParts g y 1 w) :
    (univ.filter fun e ↦ w (g e).1 ≠ w (g e).2) ⊆
      (univ.filter fun v ↦ u v ≠ w v).biUnion
        (fun v ↦ (Paired.star g v).filter fun e ↦ y e = 0) := by
  intro e he
  have hwe : w (g e).1 ≠ w (g e).2 := (mem_filter.mp he).2
  have hy0 : y e = 0 := by
    rcases zmod_two_cases (y e) with h0 | h1
    · exact h0
    · exact (hwe (sub_eq_zero.mp (hw e h1))).elim
  have hue : u (g e).1 = u (g e).2 := sub_eq_zero.mp (hu e hy0)
  have hd : u (g e).1 ≠ w (g e).1 ∨ u (g e).2 ≠ w (g e).2 := by
    by_cases h₁ : u (g e).1 ≠ w (g e).1
    · exact .inl h₁
    · right
      intro h₂
      exact hwe ((not_ne_iff.mp h₁).symm.trans (hue.trans h₂))
  rcases hd with hd | hd
  · apply mem_biUnion.mpr
    refine ⟨(g e).1, by simp [hd], ?_⟩
    simp [Paired.star, hl e, Ne.symm (hl e), hy0]
  · apply mem_biUnion.mpr
    refine ⟨(g e).2, by simp [hd], ?_⟩
    simp [Paired.star, hl e, hy0]

/-- Two labels that are flat on opposite factors agree or differ at three or more vertices. -/
theorem OnParts.disagreement_three
    (_hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V)
    (hb : ∃ p : V → Bool, ∀ e, p (g e).1 ≠ p (g e).2)
    {y : E → ZMod 2} (hy : ∀ v a, ((star g v).filter fun e ↦ y e = a).card = 2)
    {u w : V → ZMod 2} (hu : OnParts g y 0 u) (hw : OnParts g y 1 w) :
    (∀ v, u v = w v) ∨ 3 ≤ (univ.filter fun v ↦ u v ≠ w v).card := by
  classical
  have hl : ∀ e, (g e).1 ≠ (g e).2 := by
    obtain ⟨p, hp⟩ := hb
    intro e he
    exact hp e (by rw [he])
  let D := univ.filter fun v ↦ u v ≠ w v
  by_cases hD : D.card < 3
  · left
    by_contra hne
    push_neg at hne
    obtain ⟨v, hv⟩ := hne
    have hDpos : 0 < D.card := card_pos.mpr ⟨v, by simpa [D] using hv⟩
    by_cases huc : ∀ i j, u i = u j
    · by_cases hwc : ∀ i j, w i = w j
      · have hDU : D = univ := by
          rw [eq_univ_iff_forall]
          intro q
          simpa [D, huc q v, hwc q v] using hv
        rw [hDU, card_univ] at hD
        omega
      · push_neg at hwc
        obtain ⟨i, j, hij⟩ := hwc
        let W := univ.filter fun q ↦ w q = 1
        have hW : 2 ≤ W.card ∧ 2 ≤ Wᶜ.card := by
          rcases zmod_two_cases (w i) with hi | hi <;>
            rcases zmod_two_cases (w j) with hj | hj
          · exact (hij (hi.trans hj.symm)).elim
          · constructor
            · simpa [W] using level_card_two hl hy hw hj
            · have hh := level_card_two hl hy hw hi
              have hWc : Wᶜ = univ.filter fun q ↦ w q = 0 := by
                ext q
                rcases zmod_two_cases (w q) with hq | hq <;> simp [W, hq]
              rwa [hWc]
          · constructor
            · simpa [W] using level_card_two hl hy hw hi
            · have hh := level_card_two hl hy hw hj
              have hWc : Wᶜ = univ.filter fun q ↦ w q = 0 := by
                ext q
                rcases zmod_two_cases (w q) with hq | hq <;> simp [W, hq]
              rwa [hWc]
          · exact (hij (hi.trans hj.symm)).elim
        have hcut : 6 ≤ (univ.filter fun e ↦ w (g e).1 ≠ w (g e).2).card := by
          rw [← boundary_level_one w]
          exact h6 W hW.1 hW.2
        have hsub := cut_subset_disagreement_stars_one hl hu hw
        have hcard : (univ.filter fun e ↦ w (g e).1 ≠ w (g e).2).card ≤ 2 * D.card := by
          calc
            _ ≤ (D.biUnion (fun v ↦ (star g v).filter fun e ↦ y e = 0)).card :=
              card_le_card (by simpa [D] using hsub)
            _ ≤ ∑ v ∈ D, ((star g v).filter fun e ↦ y e = 0).card := card_biUnion_le
            _ = 2 * D.card := by simp [hy, mul_comm]
        omega
    · push_neg at huc
      obtain ⟨i, j, hij⟩ := huc
      let U := univ.filter fun q ↦ u q = 1
      have hU : 2 ≤ U.card ∧ 2 ≤ Uᶜ.card := by
        rcases zmod_two_cases (u i) with hi | hi <;>
          rcases zmod_two_cases (u j) with hj | hj
        · exact (hij (hi.trans hj.symm)).elim
        · constructor
          · simpa [U] using level_card_two hl hy hu hj
          · have hh := level_card_two hl hy hu hi
            have hUc : Uᶜ = univ.filter fun q ↦ u q = 0 := by
              ext q
              rcases zmod_two_cases (u q) with hq | hq <;> simp [U, hq]
            rwa [hUc]
        · constructor
          · simpa [U] using level_card_two hl hy hu hi
          · have hh := level_card_two hl hy hu hj
            have hUc : Uᶜ = univ.filter fun q ↦ u q = 0 := by
              ext q
              rcases zmod_two_cases (u q) with hq | hq <;> simp [U, hq]
            rwa [hUc]
        · exact (hij (hi.trans hj.symm)).elim
      have hcut : 6 ≤ (univ.filter fun e ↦ u (g e).1 ≠ u (g e).2).card := by
        rw [← boundary_level_one u]
        exact h6 U hU.1 hU.2
      have hsub := cut_subset_disagreement_stars_zero hl hu hw
      have hcard : (univ.filter fun e ↦ u (g e).1 ≠ u (g e).2).card ≤ 2 * D.card := by
        calc
          _ ≤ (D.biUnion (fun v ↦ (star g v).filter fun e ↦ y e = 1)).card :=
            card_le_card (by simpa [D] using hsub)
          _ ≤ ∑ v ∈ D, ((star g v).filter fun e ↦ y e = 1).card := card_biUnion_le
          _ = 2 * D.card := by simp [hy, mul_comm]
      omega
  · right
    simpa [D] using Nat.le_of_not_gt hD

/-- Two labels that are flat on opposite bipartite factors differ at four or more vertices. -/
theorem OnParts.disagreement_four
    (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V)
    (hb : ∃ p : V → Bool, ∀ e, p (g e).1 ≠ p (g e).2)
    {y : E → ZMod 2} (hy : ∀ v a, ((star g v).filter fun e ↦ y e = a).card = 2)
    {u w : V → ZMod 2} (hu : OnParts g y 0 u) (hw : OnParts g y 1 w) :
    (∀ v, u v = w v) ∨ 4 ≤ (univ.filter fun v ↦ u v ≠ w v).card := by
  classical
  rcases hu.disagreement_three hg h6 hn hb hy hw with heq | hthree
  · exact .inl heq
  · right
    obtain ⟨p, hp⟩ := hb
    let D := univ.filter fun v ↦ u v ≠ w v
    have hpairs : ∀ v, ∃ A B,
        (A ∈ star g v ∧ B ∈ star g v ∧ A ≠ B) ∧
          (star g v).filter (fun e ↦ y e = 1) = {A, B} := by
      intro v
      obtain ⟨A, B, hne, hset⟩ := card_eq_two.mp (hy v 1)
      have hA : A ∈ (star g v).filter (fun e ↦ y e = 1) := by rw [hset]; simp
      have hB : B ∈ (star g v).filter (fun e ↦ y e = 1) := by rw [hset]; simp
      exact ⟨A, B, ⟨(mem_filter.mp hA).1, (mem_filter.mp hB).1, hne⟩, hset⟩
    choose A B hm hset using hpairs
    obtain ⟨q, hq, hsep, _⟩ := Paired.bipartite_marks hg p hp A B hm
    have hr : RealizesMarks g y q (overlap g y q) := hq.realizes_overlap
    have hoverlap (v : V) : overlap g y q v = 1 := by
      rw [← hr.star 1 v, ← sum_filter, hset v, sum_pair (hm v).2.2]
      have hne := hsep v
      rcases zmod_two_cases (q (A v)) with hA | hA <;>
        rcases zmod_two_cases (q (B v)) with hB | hB <;> simp_all
    have hsum {a : ZMod 2} {f : V → ZMod 2} (hf : OnParts g y a f) :
        ∑ v, f v = 0 := by
      calc
        (∑ v, f v) = ∑ v, overlap g y q v * f v := by
          apply sum_congr rfl
          intro v _
          rw [hoverlap, one_mul]
        _ = ∑ e, if y e = a then q e * diff g f e else 0 := (hr a f).symm
        _ = 0 := sum_eq_zero fun e _ => by
          by_cases he : y e = a
          · simp [he, hf e he]
          · simp [he]
    have huSum : ∑ v, u v = 0 := hsum hu
    have hwSum : ∑ v, w v = 0 := hsum hw
    have htwo : (1 + 1 : ZMod 2) = 0 := by decide
    have hDzero : (D.card : ZMod 2) = 0 := by
      calc
        (D.card : ZMod 2) = ∑ v ∈ univ, if v ∈ D then (1 : ZMod 2) else 0 := by
          rw [sum_boole]
          simp
        _ = ∑ v ∈ univ, (u v + w v) := by
          apply sum_congr rfl
          intro v _
          rcases zmod_two_cases (u v) with huv | huv <;>
            rcases zmod_two_cases (w v) with hwv | hwv <;>
              simp [D, huv, hwv, htwo]
        _ = (∑ v, u v) + ∑ v, w v := by rw [sum_add_distrib]
        _ = 0 := by rw [huSum, hwSum, zero_add]
    have hDeven : Even D.card :=
      even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd D.card 2).mp hDzero)
    change 3 ≤ D.card at hthree
    change 4 ≤ D.card
    obtain ⟨k, hk⟩ := hDeven
    omega

#print axioms OnParts.disagreement_three
#print axioms OnParts.disagreement_four

end RailBridge.Binary
