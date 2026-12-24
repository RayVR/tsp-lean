import BranchRows.SixGraph
import BranchRows.SixRepair
import BranchRows.StarSix

namespace RailBridge.Branch

open Finset Paired Uniform
open scoped Classical
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Nontrivial B]
    [Fintype E] [DecidableEq E] {a : B × Hub ≃ E × Bool}

omit [Fintype B] [Nontrivial B] in
private theorem away_erase_star {g : E → B × B} {r : B} {Y : Finset E}
    (h : Away g r Y) : Away g r (Y \ star g r) := by
  intro f hf u v hu hv
  apply h f
  · intro e he h1 h2
    apply hf e
    · exact mem_sdiff.mpr ⟨he, fun hs => by
        simp only [Paired.star, mem_filter, mem_univ, true_and] at hs
        by_cases he1 : (g e).1 = r <;> by_cases he2 : (g e).2 = r <;>
          simp [he1, he2] at hs
        · exact h1 he1
        · exact h2 he2⟩
    · exact h1
    · exact h2
  · exact hu
  · exact hv

theorem graphSix_repair_cost
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (r : B) (w : (B × Cell) ⊕ E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (R : EvenColors (baseSix a) × Fin 3 → Finset ((B × Cell) ⊕ E))
    (hsupport : ∀ i, R i ⊆
      (univ.image (Sum.inl : B × Cell → (B × Cell) ⊕ E)) ∪
        ((star (baseSix a) r).image Sum.inr))
    (hfreq : ∀ e,
      (univ.filter fun i : EvenColors (baseSix a) × Fin 3 => e ∈ R i).card ≤
        Fintype.card (EvenColors (baseSix a) × Fin 3) / 6) :
    ∃ H : EvenColors (baseSix a) → Finset E,
      (∀ x c, Away (baseSix a) r (color x.val c ∪ H x)) ∧
      (∀ x, Disjoint (H x) (star (baseSix a) r)) ∧
      6 * (∑ i, ∑ e ∈ R i ∪ (H i.1).image Sum.inr, w e) ≤
        (Fintype.card (EvenColors (baseSix a) × Fin 3) : ℝ) *
            ((∑ z : B × Cell, w (.inl z)) +
              ∑ e ∈ star (baseSix a) r, w (.inr e)) +
          2 * (Fintype.card (EvenColors (baseSix a)) : ℝ) *
            ∑ e ∈ univ \ star (baseSix a) r, w (.inr e) ∧
      6 * (∑ i, ∑ e ∈ R i ∪ (H i.1).image Sum.inr, w e) ≤
        (Fintype.card (EvenColors (baseSix a) × Fin 3) : ℝ) * ∑ e, w e := by
  let n := Fintype.card (EvenColors (baseSix a))
  let m := Fintype.card (EvenColors (baseSix a) × Fin 3)
  let w₀ : E → ℝ := fun e => if e ∈ star (baseSix a) r then 0 else w (.inr e)
  have hw₀ (e : E) : 0 ≤ w₀ e := by
    by_cases he : e ∈ star (baseSix a) r <;> simp [w₀, he, hw]
  have hz (e : E) (he : e ∈ star (baseSix a) r) : w₀ e = 0 := by simp [w₀, he]
  have hdegree : (star (baseSix a) r).card = 6 := by
    rw [← baseSix_star hd r, card_image_of_injective _ (hd r)]
    decide
  obtain ⟨H₀, haway, hcost⟩ :=
    Paired.six_repair hc r hdegree w₀ hw₀ hz
  let H : EvenColors (baseSix a) → Finset E :=
    fun x => H₀ x \ star (baseSix a) r
  have hHaway (x : EvenColors (baseSix a)) (c : Bool) :
      Away (baseSix a) r (color x.val c ∪ H x) := by
    have hremove := away_erase_star (haway x c)
    intro f hf u v hu hv
    apply hremove f
    · intro e he h1 h2
      obtain ⟨heU, heS⟩ := mem_sdiff.mp he
      apply hf e
      · rcases mem_union.mp heU with heC | heH
        · exact mem_union_left _ heC
        · exact mem_union_right _ (mem_sdiff.mpr ⟨heH, heS⟩)
      · exact h1
      · exact h2
    · exact hu
    · exact hv
  have hHdisj (x : EvenColors (baseSix a)) :
      Disjoint (H x) (star (baseSix a) r) := by
    rw [disjoint_left]
    exact fun e he => (mem_sdiff.mp he).2
  have hm : m = 3 * n := by
    simp [m, n, Fintype.card_prod, mul_comm]
  have hrow (q : (B × Cell) ⊕ E) :
      6 * (∑ i : EvenColors (baseSix a) × Fin 3, if q ∈ R i then w q else 0) ≤
        if q ∈ (univ.image (Sum.inl : B × Cell → (B × Cell) ⊕ E)) ∪
            ((star (baseSix a) r).image Sum.inr) then (m : ℝ) * w q else 0 := by
    let C := univ.filter fun i : EvenColors (baseSix a) × Fin 3 => q ∈ R i
    have hsum : (∑ i : EvenColors (baseSix a) × Fin 3,
        if q ∈ R i then w q else 0) = w q * (C.card : ℝ) := by
      calc
        _ = ∑ i ∈ C, w q := by
          rw [sum_filter]
        _ = (C.card : ℝ) * w q := by rw [sum_const, nsmul_eq_mul]
        _ = _ := by ring
    by_cases hq : q ∈ (univ.image (Sum.inl : B × Cell → (B × Cell) ⊕ E)) ∪
        ((star (baseSix a) r).image Sum.inr)
    · rw [if_pos hq, hsum]
      have hcard : 6 * C.card ≤ m := by
        have hle := hfreq q
        change C.card ≤ m / 6 at hle
        omega
      have hcard' : (6 : ℝ) * C.card ≤ m := by exact_mod_cast hcard
      nlinarith [hw q]
    · rw [if_neg hq, hsum]
      have hC : C = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro i hi
        exact hq (hsupport i (mem_filter.mp hi).2)
      simp [hC]
  have hRcost :
      6 * (∑ i : EvenColors (baseSix a) × Fin 3, ∑ e ∈ R i, w e) ≤
        (m : ℝ) * ((∑ z : B × Cell, w (.inl z)) +
          ∑ e ∈ star (baseSix a) r, w (.inr e)) := by
    have hswap : (∑ i : EvenColors (baseSix a) × Fin 3, ∑ e ∈ R i, w e) =
        ∑ q, ∑ i : EvenColors (baseSix a) × Fin 3,
          if q ∈ R i then w q else 0 := by
      calc
        _ = ∑ i : EvenColors (baseSix a) × Fin 3,
            ∑ q, if q ∈ R i then w q else 0 := by
          apply sum_congr rfl
          intro i _
          simp
        _ = _ := sum_comm
    calc
      6 * (∑ i : EvenColors (baseSix a) × Fin 3, ∑ e ∈ R i, w e) =
          ∑ q, 6 * (∑ i : EvenColors (baseSix a) × Fin 3,
            if q ∈ R i then w q else 0) := by rw [hswap, mul_sum]
      _ ≤ ∑ q, if q ∈
          (univ.image (Sum.inl : B × Cell → (B × Cell) ⊕ E)) ∪
            ((star (baseSix a) r).image Sum.inr) then (m : ℝ) * w q else 0 :=
        sum_le_sum fun q _ => hrow q
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp [mul_sum]
        rw [← mul_sum, ← mul_sum]
        ring
  have hHcost :
      9 * (∑ x : EvenColors (baseSix a), ∑ e ∈ H x, w (.inr e)) ≤
        (n : ℝ) * ∑ e ∈ univ \ star (baseSix a) r, w (.inr e) := by
    have hleft : (∑ x : EvenColors (baseSix a), ∑ e ∈ H x, w (.inr e)) =
        ∑ x : EvenColors (baseSix a), ∑ e ∈ H₀ x, w₀ e := by
      apply sum_congr rfl
      intro x _
      rw [← sum_subset (s₁ := H₀ x \ star (baseSix a) r) (s₂ := H₀ x)]
      · apply sum_congr rfl
        intro e he
        simp [w₀, (mem_sdiff.mp he).2]
      · exact sdiff_subset
      · intro e he hnot
        by_cases hstar : e ∈ star (baseSix a) r
        · simp [w₀, hstar]
        · exact False.elim (hnot (mem_sdiff.mpr ⟨he, hstar⟩))
    have hright : (∑ e, w₀ e) =
        ∑ e ∈ univ \ star (baseSix a) r, w (.inr e) := by
      rw [← sum_subset (s₁ := univ \ star (baseSix a) r) (s₂ := univ)]
      · apply sum_congr rfl
        intro e he
        simp [w₀, (mem_sdiff.mp he).2]
      · exact sdiff_subset
      · intro e _ he
        by_cases hstar : e ∈ star (baseSix a) r
        · simp [w₀, hstar]
        · exact False.elim (he (mem_sdiff.mpr ⟨mem_univ _, hstar⟩))
    rw [hleft]
    calc
      _ ≤ (Fintype.card (EvenColors (baseSix a)) : ℝ) * ∑ e, w₀ e := hcost
      _ = _ := by rw [hright]
  have hUnion (i : EvenColors (baseSix a) × Fin 3) :
      (∑ e ∈ R i ∪ (H i.1).image Sum.inr, w e) ≤
        (∑ e ∈ R i, w e) + ∑ e ∈ H i.1, w (.inr e) := by
    have himage : (∑ e ∈ (H i.1).image Sum.inr, w e) =
        ∑ e ∈ H i.1, w (.inr e) := by
      rw [sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    calc
      _ ≤ (∑ e ∈ R i, w e) + ∑ e ∈ (H i.1).image Sum.inr, w e := by
        have hinter : 0 ≤
            ∑ e ∈ R i ∩ (H i.1).image Sum.inr, w e :=
          sum_nonneg fun e _ => hw e
        have hsplit := sum_union_inter (s₁ := R i)
          (s₂ := (H i.1).image Sum.inr) (f := w)
        linarith
      _ = _ := by rw [himage]
  have hsumUnion :
      (∑ i : EvenColors (baseSix a) × Fin 3,
        ∑ e ∈ R i ∪ (H i.1).image Sum.inr, w e) ≤
      (∑ i : EvenColors (baseSix a) × Fin 3, ∑ e ∈ R i, w e) +
        3 * ∑ x : EvenColors (baseSix a), ∑ e ∈ H x, w (.inr e) := by
    have hprod : (∑ i : EvenColors (baseSix a) × Fin 3,
        ∑ e ∈ H i.1, w (.inr e)) =
        3 * ∑ x : EvenColors (baseSix a), ∑ e ∈ H x, w (.inr e) := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three]
      calc
        _ = ∑ x : EvenColors (baseSix a),
            3 * ∑ e ∈ H x, w (.inr e) := by
          apply sum_congr rfl
          intro x _
          ring
        _ = _ := by rw [mul_sum]
    calc
      _ ≤ ∑ i : EvenColors (baseSix a) × Fin 3,
          ((∑ e ∈ R i, w e) + ∑ e ∈ H i.1, w (.inr e)) :=
        sum_le_sum fun i _ => hUnion i
      _ = _ := by
        rw [sum_add_distrib, hprod]
  have hstrong :
      6 * (∑ i : EvenColors (baseSix a) × Fin 3,
        ∑ e ∈ R i ∪ (H i.1).image Sum.inr, w e) ≤
        (m : ℝ) * ((∑ z : B × Cell, w (.inl z)) +
          ∑ e ∈ star (baseSix a) r, w (.inr e)) +
          2 * (n : ℝ) * ∑ e ∈ univ \ star (baseSix a) r, w (.inr e) := by
    nlinarith [hRcost, hHcost, hsumUnion]
  refine ⟨H, hHaway, hHdisj, ?_, ?_⟩
  · simpa only [m, n] using hstrong
  · have hsplit : (∑ e : E, w (.inr e)) =
        (∑ e ∈ star (baseSix a) r, w (.inr e)) +
          ∑ e ∈ univ \ star (baseSix a) r, w (.inr e) := by
      calc
        _ = (∑ e ∈ univ \ star (baseSix a) r, w (.inr e)) +
            ∑ e ∈ star (baseSix a) r, w (.inr e) :=
          (sum_sdiff (f := fun e => w (.inr e))
            (subset_univ (star (baseSix a) r))).symm
        _ = _ := add_comm _ _
    have hoff : 0 ≤ ∑ e ∈ univ \ star (baseSix a) r, w (.inr e) :=
      sum_nonneg fun e _ => hw (.inr e)
    have hmn : (2 : ℝ) * n ≤ m := by
      have hn0 : (0 : ℝ) ≤ n := by positivity
      rw [hm]
      norm_num
      linarith
    rw [Fintype.sum_sum_type, hsplit]
    nlinarith [hstrong]

#print axioms graphSix_repair_cost

end

end RailBridge.Branch
