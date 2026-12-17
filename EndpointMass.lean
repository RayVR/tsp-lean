import ForestMoments
import PathSubtour

/-!
# Endpoint Residual Mass and Component Cuts

Two disjoint finite sets `D` and `M` contain free path endpoints.
The set `D` contains `2 * p` endpoints from monochrome components.
The set `M` contains `r` endpoints from mixed components.
The symmetric weight `w` gives unit row sums.
Its cut mass on a component cut is equal to `ForestMoments.red`.
-/

namespace EndpointMass

section WeightBasics

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- Residual edge weight on the endpoint sets `D` and `M`. -/
noncomputable def w (D M : Finset V) (comp : V → C) (p r : ℕ) (u v : V) : ℝ :=
  if comp u = comp v ∨ u ∉ D ∪ M ∨ v ∉ D ∪ M then 0
  else if u ∈ M ∧ v ∈ M then ForestMoments.b p r
  else ForestMoments.a p r

/-- The weight `w` is symmetric. -/
theorem w_symm (D M : Finset V) (comp : V → C) (p r : ℕ) (u v : V) :
    w D M comp p r u v = w D M comp p r v u := by
  unfold w
  have h1 : (comp u = comp v ∨ u ∉ D ∪ M ∨ v ∉ D ∪ M) ↔
      (comp v = comp u ∨ v ∉ D ∪ M ∨ u ∉ D ∪ M) := by
    constructor <;> rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have h2 : (u ∈ M ∧ v ∈ M) ↔ (v ∈ M ∧ u ∈ M) := and_comm
  simp only [h1, h2]

/-- The weight `w` is nonnegative when `3 ≤ r`. -/
theorem w_nonneg (D M : Finset V) (comp : V → C) (p r : ℕ) (hr : 3 ≤ r) (u v : V) :
    0 ≤ w D M comp p r u v := by
  unfold w
  split_ifs
  · exact le_rfl
  · exact le_of_lt (ForestMoments.b_pos p r hr)
  · exact le_of_lt (ForestMoments.a_pos p r hr)

/-- The weight `w` is zero when the first vertex is not in `D ∪ M`. -/
theorem w_eq_zero_of_not_mem_left (D M : Finset V) (comp : V → C) (p r : ℕ)
    {u v : V} (hu : u ∉ D ∪ M) :
    w D M comp p r u v = 0 := by
  unfold w
  exact if_pos (Or.inr (Or.inl hu))

/-- The weight `w` is zero when the second vertex is not in `D ∪ M`. -/
theorem w_eq_zero_of_not_mem_right (D M : Finset V) (comp : V → C) (p r : ℕ)
    {u v : V} (hv : v ∉ D ∪ M) :
    w D M comp p r u v = 0 := by
  unfold w
  exact if_pos (Or.inr (Or.inr hv))

/-- The weight `w` is zero when two vertices are in the same component. -/
theorem w_eq_zero_of_comp_eq (D M : Finset V) (comp : V → C) (p r : ℕ)
    {u v : V} (hcomp : comp u = comp v) :
    w D M comp p r u v = 0 := by
  unfold w
  exact if_pos (Or.inl hcomp)

/-- The weight `w` is zero on the diagonal. -/
theorem w_diag (D M : Finset V) (comp : V → C) (p r : ℕ) (u : V) :
    w D M comp p r u u = 0 :=
  w_eq_zero_of_comp_eq D M comp p r rfl

end WeightBasics

section RowSums

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

private theorem rowSum_eq_sum_D_add_sum_M
    {D M : Finset V} {comp : V → C} {p r : ℕ} (hdisj : Disjoint D M) (u : V) :
    (∑ v : V, w D M comp p r u v) =
      (∑ v ∈ D, w D M comp p r u v) + ∑ v ∈ M, w D M comp p r u v := by
  rw [← Finset.sum_union hdisj]
  symm
  refine Finset.sum_subset (Finset.subset_univ (D ∪ M)) fun v _ hv => ?_
  exact w_eq_zero_of_not_mem_right D M comp p r hv

/-- Each endpoint in `D` has row sum `1`. -/
theorem rowSum_of_mem_D {D M : Finset V} {comp : V → C} {p r : ℕ}
    (hr : 3 ≤ r) (hdisj : Disjoint D M)
    (hDcard : D.card = 2 * p) (hMcard : M.card = r)
    {u : V} (hu : u ∈ D)
    (hDD : (D.filter fun v => comp v = comp u).card = 2)
    (hDM : (M.filter fun v => comp v = comp u).card = 0) :
    ∑ v : V, w D M comp p r u v = 1 := by
  rw [rowSum_eq_sum_D_add_sum_M hdisj u]
  have huU : u ∈ D ∪ M := Finset.mem_union_left M hu
  have huM : u ∉ M := Finset.disjoint_left.mp hdisj hu
  have hsumD :
      ∑ v ∈ D, w D M comp p r u v =
        ((D.filter fun v => comp v ≠ comp u).card : ℝ) * ForestMoments.a p r := by
    have hpt :
        ∀ v ∈ D,
          w D M comp p r u v = if comp v ≠ comp u then ForestMoments.a p r else 0 := by
      intro v hv
      have hvU : v ∈ D ∪ M := Finset.mem_union_left M hv
      unfold w
      by_cases hcomp : comp v = comp u
      · rw [if_pos (Or.inl hcomp.symm), if_neg (not_not.mpr hcomp)]
      · rw [if_neg, if_neg, if_pos hcomp]
        · exact fun h => huM h.1
        · rintro (h | h | h)
          · exact hcomp h.symm
          · exact h huU
          · exact h hvU
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsumM : ∑ v ∈ M, w D M comp p r u v = (r : ℝ) * ForestMoments.a p r := by
    have hpt : ∀ v ∈ M, w D M comp p r u v = ForestMoments.a p r := by
      intro v hv
      have hvU : v ∈ D ∪ M := Finset.mem_union_right D hv
      have hcomp : comp v ≠ comp u := by
        intro heq
        have hmem : v ∈ M.filter fun x => comp x = comp u := Finset.mem_filter.mpr ⟨hv, heq⟩
        have hpos : 0 < (M.filter fun x => comp x = comp u).card := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      unfold w
      rw [if_neg, if_neg]
      · exact fun h => huM h.1
      · rintro (h | h | h)
        · exact hcomp h.symm
        · exact h huU
        · exact h hvU
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hMcard, nsmul_eq_mul]
  have hcardD :
      (D.filter fun v => comp v = comp u).card +
        (D.filter fun v => comp v ≠ comp u).card = 2 * p := by
    simpa [hDcard] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := D) (p := fun v => comp v = comp u)
  have hDne : ((D.filter fun v => comp v ≠ comp u).card : ℝ) = 2 * (p : ℝ) - 2 := by
    have hnat : (D.filter fun v => comp v ≠ comp u).card + 2 = 2 * p := by omega
    have hcast : ((D.filter fun v => comp v ≠ comp u).card : ℝ) + 2 = 2 * (p : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hsumD, hsumM, hDne]
  have hdeg := ForestMoments.red_double_degree p r hr
  linarith

/-- Each endpoint in `M` has row sum `1`. -/
theorem rowSum_of_mem_M {D M : Finset V} {comp : V → C} {p r : ℕ}
    (hr : 3 ≤ r) (hdisj : Disjoint D M)
    (hDcard : D.card = 2 * p) (hMcard : M.card = r)
    {u : V} (hu : u ∈ M)
    (hMM : (M.filter fun v => comp v = comp u).card = 1)
    (hMD : (D.filter fun v => comp v = comp u).card = 0) :
    ∑ v : V, w D M comp p r u v = 1 := by
  rw [rowSum_eq_sum_D_add_sum_M hdisj u]
  have huU : u ∈ D ∪ M := Finset.mem_union_right D hu
  have hsumD : ∑ v ∈ D, w D M comp p r u v = 2 * (p : ℝ) * ForestMoments.a p r := by
    have hpt : ∀ v ∈ D, w D M comp p r u v = ForestMoments.a p r := by
      intro v hv
      have hvU : v ∈ D ∪ M := Finset.mem_union_left M hv
      have hvM : v ∉ M := Finset.disjoint_left.mp hdisj hv
      have hcomp : comp v ≠ comp u := by
        intro heq
        have hmem : v ∈ D.filter fun x => comp x = comp u := Finset.mem_filter.mpr ⟨hv, heq⟩
        have hpos : 0 < (D.filter fun x => comp x = comp u).card := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      unfold w
      rw [if_neg, if_neg]
      · exact fun h => hvM h.2
      · rintro (h | h | h)
        · exact hcomp h.symm
        · exact h huU
        · exact h hvU
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hDcard, nsmul_eq_mul]
    push_cast
    ring
  have hsumM :
      ∑ v ∈ M, w D M comp p r u v =
        ((M.filter fun v => comp v ≠ comp u).card : ℝ) * ForestMoments.b p r := by
    have hpt :
        ∀ v ∈ M,
          w D M comp p r u v = if comp v ≠ comp u then ForestMoments.b p r else 0 := by
      intro v hv
      have hvU : v ∈ D ∪ M := Finset.mem_union_right D hv
      unfold w
      by_cases hcomp : comp v = comp u
      · rw [if_pos (Or.inl hcomp.symm), if_neg (not_not.mpr hcomp)]
      · rw [if_neg, if_pos ⟨hu, hv⟩, if_pos hcomp]
        rintro (h | h | h)
        · exact hcomp h.symm
        · exact h huU
        · exact h hvU
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcardM :
      (M.filter fun v => comp v = comp u).card +
        (M.filter fun v => comp v ≠ comp u).card = r := by
    simpa [hMcard] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := M) (p := fun v => comp v = comp u)
  have hMne : ((M.filter fun v => comp v ≠ comp u).card : ℝ) = (r : ℝ) - 1 := by
    have hnat : (M.filter fun v => comp v ≠ comp u).card + 1 = r := by omega
    have hcast : ((M.filter fun v => comp v ≠ comp u).card : ℝ) + 1 = (r : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hsumD, hsumM, hMne]
  exact ForestMoments.red_mixed_degree p r hr

/-- Each endpoint in `D ∪ M` has row sum `1`. -/
theorem rowSum_eq_one {D M : Finset V} {comp : V → C} {p r : ℕ}
    (hr : 3 ≤ r) (hdisj : Disjoint D M)
    (hDcard : D.card = 2 * p) (hMcard : M.card = r)
    (hDD : ∀ u ∈ D, (D.filter fun v => comp v = comp u).card = 2)
    (hDM : ∀ u ∈ D, (M.filter fun v => comp v = comp u).card = 0)
    (hMM : ∀ u ∈ M, (M.filter fun v => comp v = comp u).card = 1)
    (hMD : ∀ u ∈ M, (D.filter fun v => comp v = comp u).card = 0)
    {u : V} (hu : u ∈ D ∪ M) :
    ∑ v : V, w D M comp p r u v = 1 := by
  rcases Finset.mem_union.mp hu with huD | huM
  · exact rowSum_of_mem_D hr hdisj hDcard hMcard huD (hDD u huD) (hDM u huD)
  · exact rowSum_of_mem_M hr hdisj hDcard hMcard huM (hMM u huM) (hMD u huM)

end RowSums

section ComponentCut

private theorem sum_cross_const {V C : Type*}
    (A B : Finset V) (comp : V → C) (f : C → Bool) (g : V → V → ℝ) (c : ℝ)
    (hconst : ∀ u ∈ A, ∀ v ∈ B, f (comp u) = true → f (comp v) = false → g u v = c) :
    (∑ u ∈ A, ∑ v ∈ B, if f (comp u) = true ∧ f (comp v) = false then g u v else 0) =
      ((A.filter fun u => f (comp u) = true).card : ℝ) *
        ((B.filter fun v => f (comp v) = false).card : ℝ) * c := by
  have hinner :
      ∀ u ∈ A,
        (∑ v ∈ B, if f (comp u) = true ∧ f (comp v) = false then g u v else 0) =
          if f (comp u) = true then ((B.filter fun v => f (comp v) = false).card : ℝ) * c else 0 := by
    intro u hu
    by_cases hfu : f (comp u) = true
    · rw [if_pos hfu]
      have hpt :
          ∀ v ∈ B,
            (if f (comp u) = true ∧ f (comp v) = false then g u v else 0) =
              if f (comp v) = false then c else 0 := by
        intro v hv
        by_cases hfv : f (comp v) = false
        · rw [if_pos ⟨hfu, hfv⟩, if_pos hfv, hconst u hu v hv hfu hfv]
        · rw [if_neg (fun h => hfv h.2), if_neg hfv]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · rw [if_neg hfu]
      refine Finset.sum_eq_zero fun v _ => ?_
      exact if_neg fun h => hfu h.1
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem card_filter_false_eq {V C : Type*}
    (A : Finset V) (comp : V → C) (f : C → Bool) {n k : ℕ}
    (hA : A.card = n) (hT : (A.filter fun u => f (comp u)).card = k) :
    ((A.filter fun u => f (comp u) = false).card : ℝ) = (n : ℝ) - (k : ℝ) := by
  have hneg :
      (A.filter fun u => f (comp u) = false) = A.filter fun u => ¬(f (comp u) = true) := by
    refine Finset.filter_congr fun u _ => ?_
    exact Bool.eq_false_iff
  have hsplit :
      (A.filter fun u => f (comp u) = true).card +
        (A.filter fun u => f (comp u) = false).card = n := by
    rw [hneg, ← hA]
    exact Finset.filter_card_add_filter_neg_card_eq_card (s := A) (p := fun u => f (comp u) = true)
  have hT' : (A.filter fun u => f (comp u) = true).card = k := hT
  have hnat : k + (A.filter fun u => f (comp u) = false).card = n := by omega
  have hcast : (k : ℝ) + ((A.filter fun u => f (comp u) = false).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hnat
  linarith

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The cut mass of `w` on `f ∘ comp` is equal to `ForestMoments.red`. -/
theorem cut_eq_red {D M : Finset V} {comp : V → C} {p r i s : ℕ}
    (hdisj : Disjoint D M)
    (hDcard : D.card = 2 * p) (hMcard : M.card = r)
    (f : C → Bool)
    (hDf : (D.filter fun u => f (comp u)).card = 2 * i)
    (hMf : (M.filter fun u => f (comp u)).card = s) :
    PathSubtour.cut (w D M comp p r) (f ∘ comp) = ForestMoments.red p r i s := by
  have hsplit_ind :
      ∀ u v : V,
        (if (f ∘ comp) u ≠ (f ∘ comp) v then w D M comp p r u v else 0) =
          (if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) +
          (if f (comp u) = false ∧ f (comp v) = true then w D M comp p r u v else 0) := by
    intro u v
    simp only [Function.comp_apply]
    rcases Bool.eq_false_or_eq_true (f (comp u)) with hfu | hfu <;>
      rcases Bool.eq_false_or_eq_true (f (comp v)) with hfv | hfv <;>
      simp [hfu, hfv]
  have hsym :
      (∑ u : V, ∑ v : V,
          if f (comp u) = false ∧ f (comp v) = true then w D M comp p r u v else 0) =
      (∑ u : V, ∑ v : V,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [and_comm, w_symm]
  have hcut_one_dir :
      PathSubtour.cut (w D M comp p r) (f ∘ comp) =
        ∑ u : V, ∑ v : V,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0 := by
    unfold PathSubtour.cut
    simp_rw [hsplit_ind, Finset.sum_add_distrib]
    rw [hsym]
    ring
  have hrestrict :
      (∑ u : V, ∑ v : V,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) =
      ∑ u ∈ D ∪ M, ∑ v ∈ D ∪ M,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0 := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ (D ∪ M)) ?_ ?_
    · intro u hu
      have hu' : u ∉ D ∪ M := (Finset.mem_sdiff.mp hu).2
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [w_eq_zero_of_not_mem_left D M comp p r hu', ite_self]
    · intro u _
      refine Finset.sum_subset (Finset.subset_univ (D ∪ M)) fun v _ hv => ?_
      rw [w_eq_zero_of_not_mem_right D M comp p r hv, ite_self]
  have hfour :
      (∑ u ∈ D ∪ M, ∑ v ∈ D ∪ M,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) =
      (∑ u ∈ D, ∑ v ∈ D,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) +
      (∑ u ∈ D, ∑ v ∈ M,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) +
      (∑ u ∈ M, ∑ v ∈ D,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) +
      (∑ u ∈ M, ∑ v ∈ M,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) := by
    rw [Finset.sum_union hdisj]
    have hinner :
        ∀ u : V,
          (∑ v ∈ D ∪ M,
              if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) =
          (∑ v ∈ D,
              if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) +
          (∑ v ∈ M,
              if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) :=
      fun u => Finset.sum_union hdisj
    simp_rw [hinner, Finset.sum_add_distrib]
    ring
  have hcomp_ne : ∀ u v : V, f (comp u) = true → f (comp v) = false → comp u ≠ comp v := by
    intro u v hfu hfv hcomp
    rw [hcomp] at hfu
    simp [hfv] at hfu
  have hDD :
      (∑ u ∈ D, ∑ v ∈ D,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) =
        ((D.filter fun u => f (comp u) = true).card : ℝ) *
          ((D.filter fun v => f (comp v) = false).card : ℝ) * ForestMoments.a p r := by
    refine sum_cross_const D D comp f (w D M comp p r) (ForestMoments.a p r) ?_
    intro u hu v hv hfu hfv
    have huU : u ∈ D ∪ M := Finset.mem_union_left M hu
    have hvU : v ∈ D ∪ M := Finset.mem_union_left M hv
    have huM : u ∉ M := Finset.disjoint_left.mp hdisj hu
    unfold w
    rw [if_neg, if_neg]
    · exact fun h => huM h.1
    · rintro (h | h | h)
      · exact hcomp_ne u v hfu hfv h
      · exact h huU
      · exact h hvU
  have hDM :
      (∑ u ∈ D, ∑ v ∈ M,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) =
        ((D.filter fun u => f (comp u) = true).card : ℝ) *
          ((M.filter fun v => f (comp v) = false).card : ℝ) * ForestMoments.a p r := by
    refine sum_cross_const D M comp f (w D M comp p r) (ForestMoments.a p r) ?_
    intro u hu v hv hfu hfv
    have huU : u ∈ D ∪ M := Finset.mem_union_left M hu
    have hvU : v ∈ D ∪ M := Finset.mem_union_right D hv
    have huM : u ∉ M := Finset.disjoint_left.mp hdisj hu
    unfold w
    rw [if_neg, if_neg]
    · exact fun h => huM h.1
    · rintro (h | h | h)
      · exact hcomp_ne u v hfu hfv h
      · exact h huU
      · exact h hvU
  have hMD :
      (∑ u ∈ M, ∑ v ∈ D,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) =
        ((M.filter fun u => f (comp u) = true).card : ℝ) *
          ((D.filter fun v => f (comp v) = false).card : ℝ) * ForestMoments.a p r := by
    refine sum_cross_const M D comp f (w D M comp p r) (ForestMoments.a p r) ?_
    intro u hu v hv hfu hfv
    have huU : u ∈ D ∪ M := Finset.mem_union_right D hu
    have hvU : v ∈ D ∪ M := Finset.mem_union_left M hv
    have hvM : v ∉ M := Finset.disjoint_left.mp hdisj hv
    unfold w
    rw [if_neg, if_neg]
    · exact fun h => hvM h.2
    · rintro (h | h | h)
      · exact hcomp_ne u v hfu hfv h
      · exact h huU
      · exact h hvU
  have hMM :
      (∑ u ∈ M, ∑ v ∈ M,
          if f (comp u) = true ∧ f (comp v) = false then w D M comp p r u v else 0) =
        ((M.filter fun u => f (comp u) = true).card : ℝ) *
          ((M.filter fun v => f (comp v) = false).card : ℝ) * ForestMoments.b p r := by
    refine sum_cross_const M M comp f (w D M comp p r) (ForestMoments.b p r) ?_
    intro u hu v hv hfu hfv
    have huU : u ∈ D ∪ M := Finset.mem_union_right D hu
    have hvU : v ∈ D ∪ M := Finset.mem_union_right D hv
    unfold w
    rw [if_neg, if_pos ⟨hu, hv⟩]
    rintro (h | h | h)
    · exact hcomp_ne u v hfu hfv h
    · exact h huU
    · exact h hvU
  have hDT : ((D.filter fun u => f (comp u) = true).card : ℝ) = 2 * (i : ℝ) := by
    have h : (D.filter fun u => f (comp u) = true).card = 2 * i := hDf
    exact_mod_cast h
  have hDF : ((D.filter fun u => f (comp u) = false).card : ℝ) = 2 * (p : ℝ) - 2 * (i : ℝ) := by
    have h := card_filter_false_eq D comp f hDcard hDf
    push_cast at h
    exact h
  have hMT : ((M.filter fun u => f (comp u) = true).card : ℝ) = (s : ℝ) := by
    have h : (M.filter fun u => f (comp u) = true).card = s := hMf
    exact_mod_cast h
  have hMF : ((M.filter fun u => f (comp u) = false).card : ℝ) = (r : ℝ) - (s : ℝ) :=
    card_filter_false_eq M comp f hMcard hMf
  rw [hcut_one_dir, hrestrict, hfour, hDD, hDM, hMD, hMM, hDT, hDF, hMT, hMF]
  unfold ForestMoments.red
  ring

/-- Two copies of `w` give a cut weight of `2` or more on each proper component cut. -/
theorem two_le_cut_add
    {D₁ M₁ D₂ M₂ : Finset V} {comp : V → C} {p q r i j s : ℕ}
    (hr : 3 ≤ r)
    (hdisj₁ : Disjoint D₁ M₁) (hdisj₂ : Disjoint D₂ M₂)
    (hD₁ : D₁.card = 2 * p) (hM₁ : M₁.card = r)
    (hD₂ : D₂.card = 2 * q) (hM₂ : M₂.card = r)
    (f : C → Bool)
    (hD₁f : (D₁.filter fun u => f (comp u)).card = 2 * i)
    (hM₁f : (M₁.filter fun u => f (comp u)).card = s)
    (hD₂f : (D₂.filter fun u => f (comp u)).card = 2 * j)
    (hM₂f : (M₂.filter fun u => f (comp u)).card = s)
    (hne : 0 < i + j + s) (hproper : i + j + s < p + q + r) :
    2 ≤ PathSubtour.cut (w D₁ M₁ comp p r + w D₂ M₂ comp q r) (f ∘ comp) := by
  have hi : i ≤ p := by
    have hle : (D₁.filter fun u => f (comp u)).card ≤ D₁.card := Finset.card_filter_le _ _
    omega
  have hj : j ≤ q := by
    have hle : (D₂.filter fun u => f (comp u)).card ≤ D₂.card := Finset.card_filter_le _ _
    omega
  have hs : s ≤ r := by
    have hle : (M₁.filter fun u => f (comp u)).card ≤ M₁.card := Finset.card_filter_le _ _
    omega
  rw [PathSubtour.cut_add,
      cut_eq_red hdisj₁ hD₁ hM₁ f hD₁f hM₁f,
      cut_eq_red hdisj₂ hD₂ hM₂ f hD₂f hM₂f]
  exact ForestMoments.cut_ge_two p q r i j s hi hj hs hr hne hproper

end ComponentCut

#print axioms w_symm
#print axioms w_nonneg
#print axioms w_eq_zero_of_not_mem_left
#print axioms w_eq_zero_of_not_mem_right
#print axioms w_eq_zero_of_comp_eq
#print axioms w_diag
#print axioms rowSum_of_mem_D
#print axioms rowSum_of_mem_M
#print axioms rowSum_eq_one
#print axioms cut_eq_red
#print axioms two_le_cut_add

end EndpointMass
