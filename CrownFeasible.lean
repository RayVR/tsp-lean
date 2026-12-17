import CrownCycle
import CrownCuts
import CrownMetric
import PrismPoint

/-!
# Feasibility of the crown point
-/

namespace Crown

open Finset FractionalCuts CutObjectives SelectedCutTours

noncomputable section

variable {k : ℕ}

private def cyclePart (u v : Cell k) : ℝ :=
  (1 / 2 : ℝ) *
    ((if cycleNext u = v then 1 else 0) + (if cycleNext v = u then 1 else 0))

private theorem point_eq (hk : 2 ≤ k) (u v : Cell k) :
    point u v = diameter u v + cyclePart u v := by
  by_cases huv : u.1 = v.1
  · have hufirst := (next_span hk
      ((next_iff_cycleNext hk u (cycleNext u)).mpr rfl)).1
    have hvfirst := (next_span hk
      ((next_iff_cycleNext hk v (cycleNext v)).mpr rfl)).1
    have hune : cycleNext u ≠ v := by
      intro heq
      exact hufirst (heq ▸ huv)
    have hvne : cycleNext v ≠ u := by
      intro heq
      exact hvfirst (heq ▸ huv.symm)
    simp [point, diameter, cyclePart, huv, hune, hvne]
  · by_cases hs : span u v = 1
    · rcases (span_one_iff hk huv).mp hs with huv' | hvu'
      · have hvu : cycleNext v ≠ u := by
          intro h
          apply cycleNext_ne_reverse hk u
          rw [huv', h]
        simp [point, diameter, cyclePart, huv, hs, huv', hvu]
      · have huvne : cycleNext u ≠ v := by
          intro h
          apply cycleNext_ne_reverse hk v
          rw [hvu', h]
        simp [point, diameter, cyclePart, huv, hs, hvu', huvne]
    · have hadj : ¬(cycleNext u = v ∨ cycleNext v = u) :=
        mt (span_one_iff hk huv).mpr hs
      push_neg at hadj
      simp [point, diameter, cyclePart, huv, hs, hadj]

private theorem point_symm (u v : Cell k) : point u v = point v u := by
  simp [point, span_symm, eq_comm]

private theorem point_diag (u : Cell k) : point u u = 0 := by
  simp [point]

private theorem point_nonneg (u v : Cell k) : 0 ≤ point u v := by
  unfold point
  split_ifs <;> positivity

private theorem cycleNext_bijective (hk : 2 ≤ k) :
    Function.Bijective (cycleNext : Cell k → Cell k) := by
  have hinj : Function.Injective (cycleNext : Cell k → Cell k) := by
    intro u v huv
    have hu := (next_iff_cycleNext hk u (cycleNext u)).mpr rfl
    have hv := (next_iff_cycleNext hk v (cycleNext v)).mpr rfl
    rw [huv] at hu
    exact OrderedCycle.prev_unique cycleKey cycleKey_injective hu hv
  exact Fintype.bijective_iff_injective_and_card (cycleNext : Cell k → Cell k) |>.2
    ⟨hinj, rfl⟩

private theorem point_rows (hk : 2 ≤ k) (u : Cell k) :
    ∑ v, point u v = 2 := by
  simp_rw [point_eq hk]
  rw [sum_add_distrib]
  have hdiam : (∑ v : Cell k, diameter u v) = 1 := by
    let mate : Cell k := (u.1, !u.2)
    have hfun : diameter u = fun v => if mate = v then (1 : ℝ) else 0 := by
      funext v
      rcases u with ⟨i, b⟩
      rcases v with ⟨j, c⟩
      cases b <;> cases c <;> simp [diameter, mate, eq_comm]
    rw [hfun, Fintype.sum_ite_eq]
  have hforward :
      (∑ v : Cell k, if cycleNext u = v then (1 : ℝ) else 0) = 1 := by simp
  have hbackward :
      (∑ v : Cell k, if cycleNext v = u then (1 : ℝ) else 0) = 1 := by
    let e : Cell k ≃ Cell k := Equiv.ofBijective cycleNext (cycleNext_bijective hk)
    have hfun : (fun v : Cell k => if cycleNext v = u then (1 : ℝ) else 0) =
        fun v => if e.symm u = v then 1 else 0 := by
      funext v
      by_cases hv : cycleNext v = u
      · have he : e.symm u = v := by
          apply e.injective
          simpa [e] using hv.symm
        simp [hv, he]
      · have he : e.symm u ≠ v := by
          intro he
          apply hv
          rw [← he]
          exact e.apply_symm_apply u
        simp [hv, he]
    rw [hfun, Fintype.sum_ite_eq]
  unfold cyclePart
  simp_rw [mul_add]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hforward, hbackward, hdiam]
  norm_num

private theorem point_degree (hk : 2 ≤ k) (u : Cell k) :
    degree point u = 2 := by
  unfold degree cutWeight crossWeight
  rw [sum_singleton, ← point_rows hk u, ← add_sum_erase univ (point u) (mem_univ u),
    point_diag, zero_add]
  congr 1
  ext v
  simp [eq_comm]

private def splitDiameters (S : Finset (Cell k)) : Finset (Fin (2 * k)) :=
  univ.filter fun i => decide ((i, false) ∈ S) != decide ((i, true) ∈ S)

private def changes (S : Finset (Cell k)) : ℕ :=
  ∑ u, if decide (u ∈ S) != decide (cycleNext u ∈ S) then 1 else 0

private def rises (S : Finset (Cell k)) : ℕ :=
  ∑ u, if u ∉ S ∧ cycleNext u ∈ S then 1 else 0

private def falls (S : Finset (Cell k)) : ℕ :=
  ∑ u, if u ∈ S ∧ cycleNext u ∉ S then 1 else 0

private theorem changes_eq_rises_add_falls (S : Finset (Cell k)) :
    changes S = rises S + falls S := by
  unfold changes rises falls
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ S <;> by_cases hv : cycleNext u ∈ S <;> simp [hu, hv]

private theorem rises_eq_falls (hk : 2 ≤ k) (S : Finset (Cell k)) :
    rises S = falls S := by
  let val : Cell k → ℤ := fun u => if u ∈ S then 1 else 0
  have hsum : ∑ u, val (cycleNext u) = ∑ u, val u :=
    Fintype.sum_bijective cycleNext (cycleNext_bijective hk) _ _ fun _ => rfl
  have hpoint (u : Cell k) :
      ((if u ∉ S ∧ cycleNext u ∈ S then 1 else 0 : ℕ) : ℤ) -
          ((if u ∈ S ∧ cycleNext u ∉ S then 1 else 0 : ℕ) : ℤ) =
        val (cycleNext u) - val u := by
    by_cases hu : u ∈ S <;> by_cases hv : cycleNext u ∈ S <;>
      simp [hu, hv, val]
  have heq : (rises S : ℤ) - falls S = 0 := by
    calc
      (rises S : ℤ) - falls S = ∑ u : Cell k,
          (((if u ∉ S ∧ cycleNext u ∈ S then 1 else 0 : ℕ) : ℤ) -
            ((if u ∈ S ∧ cycleNext u ∉ S then 1 else 0 : ℕ) : ℤ)) := by
              unfold rises falls
              push_cast
              rw [Finset.sum_sub_distrib]
      _ = ∑ u, (val (cycleNext u) - val u) := by
        apply Finset.sum_congr rfl
        intro u _
        exact hpoint u
      _ = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  exact_mod_cast sub_eq_zero.mp heq

private theorem changes_eq_two_rises (hk : 2 ≤ k) (S : Finset (Cell k)) :
    changes S = 2 * rises S := by
  rw [changes_eq_rises_add_falls, ← rises_eq_falls hk]
  omega

private theorem changes_ge_two (hk : 2 ≤ k) (S : Finset (Cell k))
    (hS : S.Nonempty) (hne : S ≠ univ) : 2 ≤ changes S := by
  let r : Cell k := (⟨0, by omega⟩, false)
  let f : Unit → Cell k → ℕ := fun _ => cycleKey
  letI : LinearOrder (Cell k) := LinearOrder.lift' cycleKey cycleKey_injective
  have hcard : 2 ≤ Fintype.card (Cell k) := by simp [Cell]; omega
  obtain ⟨l, ht, harcs⟩ :=
    OrderedCycle.exists_tour (ω := ()) hcard f cycleKey_injective r
  let s : Cell k → Bool := fun u => decide (u ∈ S)
  have hnon : ∃ u v, s u ≠ s v := by
    obtain ⟨u, hu⟩ := hS
    have hout : ∃ v, v ∉ S := by
      by_contra hall
      push_neg at hall
      exact hne (eq_univ_of_forall hall)
    obtain ⟨v, hv⟩ := hout
    exact ⟨u, v, by simp [s, hu, hv]⟩
  have hcross := crossing_ge_two s ht hnon
  obtain ⟨σ, hσ, _, hcount⟩ := TourDecomposition.exists_perm_of_isTour r l ht
  have hσnext (u : Cell k) : σ u = cycleNext u := by
    have hn : OrderedCycle.next cycleKey u (σ u) := by
      apply (harcs u (σ u)).mp
      exact (hσ u (σ u)).mpr rfl
    exact (next_iff_cycleNext hk u (σ u)).mp hn
  have heq := hcount s
  simp_rw [hσnext] at heq
  have heqReal : (changes S : ℝ) = crossing s r l r := by
    unfold changes
    simpa [s] using heq
  have heq' : changes S = crossing s r l r := by exact_mod_cast heqReal
  rw [heq']
  exact hcross

private theorem cycleNext_flip (u : Cell k) :
    cycleNext (u.1, !u.2) = ((cycleNext u).1, !(cycleNext u).2) := by
  rcases u with ⟨i, b⟩
  by_cases hi : i.val + 1 < 2 * k <;> simp [cycleNext, hi]

private theorem rises_ge_two_of_no_split (S : Finset (Cell k))
    (hzero : (splitDiameters S).card = 0) (hrise : 1 ≤ rises S) :
    2 ≤ rises S := by
  have hpair (i : Fin (2 * k)) : ((i, false) ∈ S) = ((i, true) ∈ S) := by
    have hi : i ∉ splitDiameters S := by
      intro hi
      have := card_pos.mpr ⟨i, hi⟩
      omega
    simp [splitDiameters] at hi
    by_cases hf : (i, false) ∈ S <;> by_cases ht : (i, true) ∈ S <;> simp_all
  have hterm (i : Fin (2 * k)) :
      (if (i, false) ∉ S ∧ cycleNext (i, false) ∈ S then 1 else 0 : ℕ) =
        if (i, true) ∉ S ∧ cycleNext (i, true) ∈ S then 1 else 0 := by
    have hf : cycleNext (i, true) =
        ((cycleNext (i, false)).1, !(cycleNext (i, false)).2) := by
      simpa using cycleNext_flip (k := k) (i, false)
    have ha : (i, true) ∈ S ↔ (i, false) ∈ S := Iff.of_eq (hpair i).symm
    have hb : (((cycleNext (i, false)).1, !(cycleNext (i, false)).2) ∈ S) ↔
        cycleNext (i, false) ∈ S := by
      cases hbit : (cycleNext (i, false)).2
      · have hcell : cycleNext (i, false) =
            ((cycleNext (i, false)).1, false) := Prod.ext rfl hbit
        rw [hcell]
        exact Iff.of_eq (hpair (cycleNext (i, false)).1).symm
      · have hcell : cycleNext (i, false) =
            ((cycleNext (i, false)).1, true) := Prod.ext rfl hbit
        rw [hcell]
        exact Iff.of_eq (hpair (cycleNext (i, false)).1)
    simp [hf, ha, hb]
  have heq : rises S = 2 * ∑ i : Fin (2 * k),
      if (i, false) ∉ S ∧ cycleNext (i, false) ∈ S then 1 else 0 := by
    unfold rises
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    calc
      _ = ∑ i : Fin (2 * k),
          ((if (i, false) ∉ S ∧ cycleNext (i, false) ∈ S then 1 else 0) +
            if (i, false) ∉ S ∧ cycleNext (i, false) ∈ S then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hterm]
      _ = _ := by
        simp_rw [← two_mul]
        rw [← Finset.mul_sum]
  rw [heq] at hrise ⊢
  omega

private theorem edgeCut_membership (S : Finset (Cell k)) (u v : Cell k) :
    PrismPoint.edgeCut (decide (u ∈ S)) (decide (v ∈ S)) =
      ((if decide (u ∈ S) != decide (v ∈ S) then 1 else 0 : ℕ) : ℝ) := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [PrismPoint.edgeCut, hu, hv]

private theorem cutWeight_add (a b : Cell k → Cell k → ℝ) (S : Finset (Cell k)) :
    cutWeight (fun u v => a u v + b u v) S = cutWeight a S + cutWeight b S := by
  unfold cutWeight crossWeight
  simp_rw [Finset.sum_add_distrib]

private theorem cutWeight_mul (a : ℝ) (b : Cell k → Cell k → ℝ)
    (S : Finset (Cell k)) :
    cutWeight (fun u v => a * b u v) S = a * cutWeight b S := by
  unfold cutWeight crossWeight
  simp_rw [Finset.mul_sum]

private theorem cutWeight_sum {A : Type} [Fintype A]
    (a : A → Cell k → Cell k → ℝ) (S : Finset (Cell k)) :
    cutWeight (fun u v => ∑ q, a q u v) S = ∑ q, cutWeight (a q) S := by
  unfold cutWeight crossWeight
  calc
    ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ q, a q u v =
        ∑ u ∈ S, ∑ q, ∑ v ∈ Sᶜ, a q u v := by
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_comm
    _ = ∑ q, ∑ u ∈ S, ∑ v ∈ Sᶜ, a q u v := Finset.sum_comm

private theorem diameter_sum (u v : Cell k) :
    diameter u v = ∑ i : Fin (2 * k), edgeInd (i, false) (i, true) u v := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  by_cases hac : a = c
  · subst c
    cases b <;> cases d <;> simp [diameter, edgeInd]
  · have hdiam : diameter (a, b) (c, d) = 0 := by simp [diameter, hac]
    rw [hdiam]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have h₁ : ¬((a, b) = (i, false) ∧ (c, d) = (i, true)) := by
      rintro ⟨h₁, h₂⟩
      apply hac
      exact (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
    have h₂ : ¬((a, b) = (i, true) ∧ (c, d) = (i, false)) := by
      rintro ⟨h₁, h₂⟩
      apply hac
      exact (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
    have hc₁ : ¬((a = i ∧ b = false) ∧ c = i ∧ d = true) := by
      simpa [Prod.ext_iff] using h₁
    have hc₂ : ¬((a = i ∧ b = true) ∧ c = i ∧ d = false) := by
      simpa [Prod.ext_iff] using h₂
    simp [edgeInd, hc₁, hc₂]

private theorem cyclePart_sum (u v : Cell k) :
    cyclePart u v = (1 / 2 : ℝ) *
      ∑ a : Cell k, edgeInd a (cycleNext a) u v := by
  unfold cyclePart edgeInd
  congr 1
  simp only [Finset.sum_add_distrib]
  have hfirst :
      (∑ a : Cell k, if u = a ∧ v = cycleNext a then (1 : ℝ) else 0) =
        if cycleNext u = v then 1 else 0 := by
    calc
      _ = ∑ a : Cell k, if u = a then
          (if v = cycleNext a then (1 : ℝ) else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases h₁ : u = a <;> by_cases h₂ : v = cycleNext a <;> simp [h₁, h₂]
      _ = if v = cycleNext u then 1 else 0 := Fintype.sum_ite_eq _ _
      _ = _ := by simp [eq_comm]
  have hsecond :
      (∑ a : Cell k, if u = cycleNext a ∧ v = a then (1 : ℝ) else 0) =
        if cycleNext v = u then 1 else 0 := by
    calc
      _ = ∑ a : Cell k, if v = a then
          (if u = cycleNext a then (1 : ℝ) else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases h₁ : v = a <;> by_cases h₂ : u = cycleNext a <;> simp [h₁, h₂]
      _ = if u = cycleNext v then 1 else 0 := Fintype.sum_ite_eq _ _
      _ = _ := by simp [eq_comm]
  rw [hfirst, hsecond]

private theorem cutWeight_point (hk : 2 ≤ k) (S : Finset (Cell k)) :
    cutWeight point S = (splitDiameters S).card + (1 / 2 : ℝ) * changes S := by
  have hpoint : (point (k := k)) =
      fun u v : Cell k => diameter u v + cyclePart u v := by
    funext u v
    exact point_eq hk u v
  rw [hpoint, cutWeight_add]
  have hd : cutWeight diameter S = (splitDiameters S).card := by
    rw [show diameter = fun u v : Cell k =>
      ∑ i : Fin (2 * k), edgeInd (i, false) (i, true) u v by
        funext u v
        exact diameter_sum u v]
    rw [cutWeight_sum]
    simp_rw [PrismPoint.cutWeight_edgeInd, edgeCut_membership]
    rw [splitDiameters, card_filter]
    norm_cast
  have hc : cutWeight cyclePart S = (1 / 2 : ℝ) * changes S := by
    rw [show cyclePart = fun u v : Cell k => (1 / 2 : ℝ) *
      ∑ a : Cell k, edgeInd a (cycleNext a) u v by
        funext u v
        exact cyclePart_sum u v]
    rw [cutWeight_mul, cutWeight_sum]
    simp_rw [PrismPoint.cutWeight_edgeInd, edgeCut_membership]
    congr 1
    norm_cast
  rw [hd, hc]

/-- The crown point satisfies all symmetric subtour constraints. -/
theorem feasible {k : ℕ} (hk : 2 ≤ k) : SubtourFeasible (point (k := k)) := by
  refine ⟨point_symm, point_diag, point_nonneg, point_degree hk, ?_⟩
  intro S hS hproper
  rw [cutWeight_point hk]
  have hchanges := changes_ge_two hk S hS hproper
  by_cases htwo : 2 ≤ (splitDiameters S).card
  · have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * changes S := by positivity
    exact le_add_of_le_of_nonneg (by exact_mod_cast htwo) hnonneg
  by_cases hone : (splitDiameters S).card = 1
  · have hc : (2 : ℝ) ≤ changes S := by exact_mod_cast hchanges
    norm_num [hone]
    linarith
  · have hzero : (splitDiameters S).card = 0 := by omega
    have hrise : 1 ≤ rises S := by
      rw [changes_eq_two_rises hk] at hchanges
      omega
    have hrise2 := rises_ge_two_of_no_split S hzero hrise
    have hc : (4 : ℝ) ≤ changes S := by
      rw [changes_eq_two_rises hk]
      exact_mod_cast (show 4 ≤ 2 * rises S by omega)
    norm_num [hzero]
    linarith

#print axioms feasible

end

end Crown
