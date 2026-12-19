import PortReserve

/-!
# The contribution from each site to the matching cut

The port counts on each side determine the internal contribution.
Each rail across the cut contributes two thirds.
-/

namespace RailBridge

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem cutWeight_reservePoint
    (site : I × Bool → V)
    (hloop : ∀ i, site (i, false) ≠ site (i, true))
    (S : Finset ((I × Bool) ⊕ (V × Bool))) :
    cutWeight (reservePoint site) S =
      (2 / 3 : ℝ) *
        ((univ.filter fun i : I =>
          decide (Sum.inl (i, false) ∈ S) ≠ decide (Sum.inl (i, true) ∈ S)).card : ℝ) +
      ∑ v : V,
        let a : ℝ := ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ)
        let b : ℝ := ((univ.filter fun t : Bool => Sum.inr (v, t) ∈ S).card : ℝ)
        let d : ℝ := (reserveDegree site v : ℝ)
        a * (d - a) * (4 * (d - 3) / (3 * d * (d - 1))) +
          (2 - b) * a * (2 / d) + b * (d - a) * (2 / d) := by
  have hcut_ite :
      cutWeight (reservePoint site) S =
        ∑ u, ∑ w, if u ∈ S ∧ w ∉ S then reservePoint site u w else 0 := by
    have hmem : ∀ (A : Finset ((I × Bool) ⊕ (V × Bool)))
        (f : ((I × Bool) ⊕ (V × Bool)) → ℝ),
        ∑ u ∈ A, f u = ∑ u, if u ∈ A then f u else 0 := by
      intro A f
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    unfold cutWeight crossWeight
    rw [hmem S]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · rw [if_pos hu, hmem Sᶜ]
      refine sum_congr rfl fun w _ => by
        by_cases hw : w ∈ S <;> simp [hu, hw]
    · simp [hu]
  have ha_compl (v : V) :
      ((univ.filter fun q : I × Bool => site q = v ∧ Sum.inl q ∉ S).card : ℝ) =
        (reserveDegree site v : ℝ) -
          ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ) := by
    have hdisj : Disjoint
        (univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S)
        (univ.filter fun q : I × Bool => site q = v ∧ Sum.inl q ∉ S) := by
      rw [disjoint_left]
      intro p hp1 hp2
      exact (mem_filter.mp hp2).2.2 (mem_filter.mp hp1).2.2
    have hunion :
        (univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S) ∪
          (univ.filter fun q : I × Bool => site q = v ∧ Sum.inl q ∉ S) =
        univ.filter fun p : I × Bool => site p = v := by
      ext p
      by_cases hp : Sum.inl p ∈ S <;> simp [hp]
    have hnat :
        (univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card +
          (univ.filter fun q : I × Bool => site q = v ∧ Sum.inl q ∉ S).card =
        reserveDegree site v := by
      rw [← card_union_of_disjoint hdisj, hunion]
      rfl
    have hreal :
        ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ) +
          ((univ.filter fun q : I × Bool => site q = v ∧ Sum.inl q ∉ S).card : ℝ) =
        (reserveDegree site v : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hb_compl (v : V) :
      ((univ.filter fun t : Bool => Sum.inr (v, t) ∉ S).card : ℝ) =
        2 - ((univ.filter fun t : Bool => Sum.inr (v, t) ∈ S).card : ℝ) := by
    have hdisj : Disjoint
        (univ.filter fun t : Bool => Sum.inr (v, t) ∈ S)
        (univ.filter fun t : Bool => Sum.inr (v, t) ∉ S) := by
      rw [disjoint_left]
      intro t ht1 ht2
      exact (mem_filter.mp ht2).2 (mem_filter.mp ht1).2
    have hunion :
        (univ.filter fun t : Bool => Sum.inr (v, t) ∈ S) ∪
          (univ.filter fun t : Bool => Sum.inr (v, t) ∉ S) = univ := by
      ext t
      by_cases ht : Sum.inr (v, t) ∈ S <;> simp [ht]
    have hnat :
        (univ.filter fun t : Bool => Sum.inr (v, t) ∈ S).card +
          (univ.filter fun t : Bool => Sum.inr (v, t) ∉ S).card = 2 := by
      rw [← card_union_of_disjoint hdisj, hunion]
      decide
    have hreal :
        ((univ.filter fun t : Bool => Sum.inr (v, t) ∈ S).card : ℝ) +
          ((univ.filter fun t : Bool => Sum.inr (v, t) ∉ S).card : ℝ) = 2 := by
      exact_mod_cast hnat
    linarith
  have hrail :
      (∑ p : I × Bool, ∑ q : I × Bool,
        if Sum.inl p ∈ S ∧ Sum.inl q ∉ S then
          (if q = (p.1, !p.2) then (2 / 3 : ℝ) else 0)
        else 0) =
      (2 / 3 : ℝ) *
        ((univ.filter fun i : I =>
          decide (Sum.inl (i, false) ∈ S) ≠ decide (Sum.inl (i, true) ∈ S)).card : ℝ) := by
    have hinner (p : I × Bool) :
        (∑ q : I × Bool,
          if Sum.inl p ∈ S ∧ Sum.inl q ∉ S then
            (if q = (p.1, !p.2) then (2 / 3 : ℝ) else 0)
          else 0) =
        if Sum.inl p ∈ S ∧ Sum.inl (p.1, !p.2) ∉ S then (2 / 3 : ℝ) else 0 := by
      rw [sum_eq_single (p.1, !p.2)]
      · simp
      · intro q _ hq
        simp [hq]
      · simp
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
    have hpair (i : I) :
        (if Sum.inl (i, true) ∈ S ∧ Sum.inl (i, false) ∉ S then (2 / 3 : ℝ) else 0) +
          (if Sum.inl (i, false) ∈ S ∧ Sum.inl (i, true) ∉ S then (2 / 3 : ℝ) else 0) =
        if decide (Sum.inl (i, false) ∈ S) ≠ decide (Sum.inl (i, true) ∈ S) then
          (2 / 3 : ℝ)
        else 0 := by
      by_cases hf : Sum.inl (i, false) ∈ S <;> by_cases ht : Sum.inl (i, true) ∈ S <;>
        simp [hf, ht]
    simp_rw [hpair]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hport :
      (∑ p : I × Bool, ∑ q : I × Bool,
        if Sum.inl p ∈ S ∧ Sum.inl q ∉ S then
          (if site p = site q ∧ p ≠ q then
            4 * ((reserveDegree site (site p) : ℝ) - 3) /
              (3 * (reserveDegree site (site p) : ℝ) *
                ((reserveDegree site (site p) : ℝ) - 1))
           else 0)
        else 0) =
      ∑ v : V,
        ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ) *
          ((reserveDegree site v : ℝ) -
            ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ)) *
          (4 * ((reserveDegree site v : ℝ) - 3) /
            (3 * (reserveDegree site v : ℝ) *
              ((reserveDegree site v : ℝ) - 1))) := by
    have hgroup (p : I × Bool) :
        (∑ q : I × Bool,
          if Sum.inl p ∈ S ∧ Sum.inl q ∉ S then
            (if site p = site q ∧ p ≠ q then
              4 * ((reserveDegree site (site p) : ℝ) - 3) /
                (3 * (reserveDegree site (site p) : ℝ) *
                  ((reserveDegree site (site p) : ℝ) - 1))
             else 0)
          else 0) =
        ∑ v : V,
          if site p = v ∧ Sum.inl p ∈ S then
            ∑ q : I × Bool,
              if site q = v ∧ Sum.inl q ∉ S then
                4 * ((reserveDegree site v : ℝ) - 3) /
                  (3 * (reserveDegree site v : ℝ) *
                    ((reserveDegree site v : ℝ) - 1))
              else 0
          else 0 := by
      rw [sum_eq_single (site p)]
      · by_cases hp : Sum.inl p ∈ S
        · simp only [hp, true_and, and_true, ↓reduceIte]
          refine sum_congr rfl fun q _ => ?_
          by_cases hq : Sum.inl q ∈ S
          · simp [hq]
          · have hpq : p ≠ q := fun h => hq (h ▸ hp)
            simp only [hq, not_false_eq_true, ↓reduceIte, and_true]
            by_cases hs : site p = site q
            · rw [if_pos ⟨hs, hpq⟩, if_pos hs.symm]
            · rw [if_neg (fun h => hs h.1), if_neg (Ne.symm hs)]
        · simp [hp]
      · intro v _ hv
        have : site p ≠ v := Ne.symm hv
        simp [this]
      · simp
    simp_rw [hgroup]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have hinner :
        (∑ q : I × Bool,
          if site q = v ∧ Sum.inl q ∉ S then
            4 * ((reserveDegree site v : ℝ) - 3) /
              (3 * (reserveDegree site v : ℝ) *
                ((reserveDegree site v : ℝ) - 1))
          else 0) =
        ((reserveDegree site v : ℝ) -
          ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ)) *
          (4 * ((reserveDegree site v : ℝ) - 3) /
            (3 * (reserveDegree site v : ℝ) *
              ((reserveDegree site v : ℝ) - 1))) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, ha_compl v]
    simp_rw [hinner]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have hinl_inr :
      (∑ p : I × Bool, ∑ d : V × Bool,
        if Sum.inl p ∈ S ∧ Sum.inr d ∉ S then
          reservePoint site (.inl p) (.inr d)
        else 0) =
      ∑ v : V,
        (2 - ((univ.filter fun t : Bool => Sum.inr (v, t) ∈ S).card : ℝ)) *
          ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ) *
          (2 / (reserveDegree site v : ℝ)) := by
    rw [sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    have hterm (t : Bool) :
        (∑ p : I × Bool,
          if Sum.inl p ∈ S ∧ Sum.inr (v, t) ∉ S then
            reservePoint site (.inl p) (.inr (v, t))
          else 0) =
        if Sum.inr (v, t) ∉ S then
          ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ) *
            (2 / (reserveDegree site v : ℝ))
        else 0 := by
      by_cases ht : Sum.inr (v, t) ∈ S
      · simp [ht]
      · simp only [ht, not_false_eq_true, and_true, ↓reduceIte, reservePoint]
        have hrew (p : I × Bool) :
            (if Sum.inl p ∈ S then
              if site p = v then 2 / (reserveDegree site v : ℝ) else 0
             else 0) =
            if site p = v ∧ Sum.inl p ∈ S then 2 / (reserveDegree site v : ℝ) else 0 := by
          by_cases hp : Sum.inl p ∈ S <;> by_cases hs : site p = v <;> simp [hp, hs]
        simp_rw [hrew]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp_rw [hterm]
    rw [← sum_filter, sum_const, nsmul_eq_mul, hb_compl v, mul_assoc]
  have hinr_inl :
      (∑ d : V × Bool, ∑ p : I × Bool,
        if Sum.inr d ∈ S ∧ Sum.inl p ∉ S then
          reservePoint site (.inr d) (.inl p)
        else 0) =
      ∑ v : V,
        ((univ.filter fun t : Bool => Sum.inr (v, t) ∈ S).card : ℝ) *
          ((reserveDegree site v : ℝ) -
            ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ)) *
          (2 / (reserveDegree site v : ℝ)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    have hterm (t : Bool) :
        (∑ p : I × Bool,
          if Sum.inr (v, t) ∈ S ∧ Sum.inl p ∉ S then
            reservePoint site (.inr (v, t)) (.inl p)
          else 0) =
        if Sum.inr (v, t) ∈ S then
          ((reserveDegree site v : ℝ) -
            ((univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card : ℝ)) *
            (2 / (reserveDegree site v : ℝ))
        else 0 := by
      by_cases ht : Sum.inr (v, t) ∈ S
      · simp only [ht, true_and, ↓reduceIte, reservePoint]
        have hrew (p : I × Bool) :
            (if Sum.inl p ∉ S then
              if site p = v then 2 / (reserveDegree site v : ℝ) else 0
             else 0) =
            if site p = v ∧ Sum.inl p ∉ S then 2 / (reserveDegree site v : ℝ) else 0 := by
          by_cases hp : Sum.inl p ∈ S <;> by_cases hs : site p = v <;> simp [hp, hs]
        simp_rw [hrew]
        rw [← sum_filter, sum_const, nsmul_eq_mul, ha_compl v]
      · simp [ht]
    simp_rw [hterm]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
  rw [hcut_ite, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  rw [sum_add_distrib, sum_add_distrib]
  have hinr_inr :
      (∑ d : V × Bool, ∑ e : V × Bool,
        if Sum.inr d ∈ S ∧ Sum.inr e ∉ S then reservePoint site (.inr d) (.inr e) else 0) = 0 := by
    simp [reservePoint]
  have hinl_inl :
      (∑ p : I × Bool, ∑ q : I × Bool,
        if Sum.inl p ∈ S ∧ Sum.inl q ∉ S then reservePoint site (.inl p) (.inl q) else 0) =
      (∑ p : I × Bool, ∑ q : I × Bool,
        if Sum.inl p ∈ S ∧ Sum.inl q ∉ S then
          (if q = (p.1, !p.2) then (2 / 3 : ℝ) else 0)
        else 0) +
      (∑ p : I × Bool, ∑ q : I × Bool,
        if Sum.inl p ∈ S ∧ Sum.inl q ∉ S then
          (if site p = site q ∧ p ≠ q then
            4 * ((reserveDegree site (site p) : ℝ) - 3) /
              (3 * (reserveDegree site (site p) : ℝ) *
                ((reserveDegree site (site p) : ℝ) - 1))
           else 0)
        else 0) := by
    simp_rw [reservePoint_inl_inl site hloop, ite_add_zero]
    simp_rw [sum_add_distrib]
  rw [hinr_inr, add_zero, hinl_inl, hrail, hport, hinl_inr, hinr_inl]
  simp_rw [sum_add_distrib]
  ring

end

end RailBridge
