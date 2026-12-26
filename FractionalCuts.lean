import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace FractionalCuts

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total weight of edges from `A` to `B`. -/
def crossWeight (x : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ B, x u v

/-- Weight of the cut between `U` and its complement. -/
def cutWeight (x : V → V → ℝ) (U : Finset V) : ℝ :=
  crossWeight x U Uᶜ

/-- The cut weight and the internal sum add to twice the number of vertices. -/
theorem cutWeight_eq_two_mul_card_sub {W : Type*} [Fintype W] [DecidableEq W]
    {z : W → W → ℝ} (hrow : ∀ v, ∑ w, z v w = 2) (U : Finset W) :
    cutWeight z U = 2 * (U.card : ℝ) - crossWeight z U U := by
  have hsum : crossWeight z U U + cutWeight z U = 2 * (U.card : ℝ) := by
    unfold cutWeight crossWeight
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ u ∈ U, (∑ v ∈ U, z u v) + (∑ v ∈ Uᶜ, z u v) = 2 := by
      intro u _
      rw [Finset.sum_add_sum_compl, hrow u]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- Sum of weights on all edges incident to vertex `v`. -/
def degree (x : V → V → ℝ) (v : V) : ℝ :=
  cutWeight x {v}

/-- Objective value of the symmetric Held-Karp LP. -/
noncomputable def objective (c x : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * x u v

/-- The degree, sign and cut conditions of the symmetric Held–Karp LP. -/
structure SubtourFeasible (x : V → V → ℝ) : Prop where
  symm : ∀ u v, x u v = x v u
  diag_zero : ∀ v, x v v = 0
  nonneg : ∀ u v, 0 ≤ x u v
  degree_two : ∀ v, degree x v = 2
  subtour : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 2 ≤ cutWeight x U

open Finset in
theorem SubtourFeasible.row_sum {x : V → V → ℝ} (hx : SubtourFeasible x) (v : V) :
    ∑ w, x v w = 2 := by
  rw [← hx.degree_two v]
  simp only [degree,cutWeight,crossWeight,sum_singleton]
  rw [← add_sum_erase univ (fun w => x v w) (mem_univ v),hx.diag_zero,zero_add]
  congr 1
  ext w
  simp [eq_comm]

/-- Global optimality for the symmetric Held–Karp LP. -/
def IsLPOptimum (c x : V → V → ℝ) : Prop :=
  SubtourFeasible x ∧ ∀ x', SubtourFeasible x' → objective c x ≤ objective c x'

/-- A cut of weight two with two nonempty sides. -/
def IsTightCut (x : V → V → ℝ) (U : Finset V) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧ cutWeight x U = 2

/-- Forward orientation of an edge across a vertex set `U`. -/
def IsForward (U : Finset V) (e : V × V) : Prop :=
  e.1 ∈ U ∧ e.2 ∉ U

/-- Separation of `{a, a'}` from `{b, b'}` by a vertex set `U`. -/
def Separates (U : Finset V) (a a' b b' : V) : Prop :=
  (a ∈ U ∧ a' ∈ U ∧ b ∉ U ∧ b' ∉ U) ∨ (b ∈ U ∧ b' ∈ U ∧ a ∉ U ∧ a' ∉ U)

/-- Symmetric indicator with value `1` on `(p, q)` and `(q, p)`, and `0` on other pairs. -/
def edgeInd (p q u v : V) : ℝ :=
  (if u = p ∧ v = q then 1 else 0) + (if u = q ∧ v = p then 1 else 0)

/-- Fractional 2-opt direction on four vertices. -/
def twoOptDelta (a a' b b' u v : V) : ℝ :=
  edgeInd a a' u v + edgeInd b b' u v - edgeInd a b u v - edgeInd a' b' u v

end Definitions

section CombinatorialCore

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma crossWeight_symm {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u)
    (A B : Finset V) : crossWeight x A B = crossWeight x B A := by
  unfold crossWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hsym u v

lemma cutWeight_compl {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u)
    (U : Finset V) : cutWeight x Uᶜ = cutWeight x U := by
  unfold cutWeight
  rw [compl_compl, crossWeight_symm hsym]

lemma isTightCut_compl {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u)
    {U : Finset V} (hU : IsTightCut x U) : IsTightCut x Uᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hEq : U = Finset.univ := by
      rw [← compl_compl U, h, Finset.compl_empty]
    exact hU.2.1 hEq
  · intro h
    have hEq : U = ∅ := by
      rw [← compl_compl U, h, Finset.compl_univ]
    exact hU.1.ne_empty hEq
  · rw [cutWeight_compl hsym, hU.2.2]

lemma isTightCut_singleton {x : V → V → ℝ} (hx : SubtourFeasible x)
    {a b : V} (hab : a ≠ b) : IsTightCut x {a} := by
  refine ⟨Finset.singleton_nonempty a, ?_, hx.degree_two a⟩
  intro h
  have hb : b ∈ ({a} : Finset V) := by
    rw [h]
    exact Finset.mem_univ b
  exact hab.symm (Finset.mem_singleton.mp hb)

private lemma isTightCut_compl_singleton {x : V → V → ℝ} (hx : SubtourFeasible x)
    {a b : V} (hab : a ≠ b) : IsTightCut x ({b} : Finset V)ᶜ :=
  isTightCut_compl hx.symm (isTightCut_singleton hx hab.symm)

private lemma crossWeight_eq_sum_ite (x : V → V → ℝ) (A B : Finset V) :
    crossWeight x A B =
      ∑ u : V, ∑ v : V, if u ∈ A ∧ v ∈ B then x u v else 0 := by
  unfold crossWeight
  have hmem : ∀ (S : Finset V) (f : V → ℝ),
      ∑ u ∈ S, f u = ∑ u : V, if u ∈ S then f u else 0 := by
    intro S f
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hmem A]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ A
  · rw [if_pos hu, hmem B]
    simp [hu]
  · simp [hu]

private lemma two_mul_crossWeight_eq {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u)
    (A B : Finset V) :
    2 * crossWeight x A B =
      ∑ u : V, ∑ v : V,
        ((if u ∈ A ∧ v ∈ B then x u v else 0) + (if v ∈ A ∧ u ∈ B then x u v else 0)) := by
  have h1 : crossWeight x A B = ∑ u : V, ∑ v : V, if u ∈ A ∧ v ∈ B then x u v else 0 :=
    crossWeight_eq_sum_ite x A B
  have h2 : crossWeight x A B = ∑ u : V, ∑ v : V, if v ∈ A ∧ u ∈ B then x u v else 0 := by
    rw [crossWeight_symm hsym, crossWeight_eq_sum_ite]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : u ∈ B ∧ v ∈ A
    · simp [h, h.1, h.2]
    · have h' : ¬ (v ∈ A ∧ u ∈ B) := fun hba => h ⟨hba.2, hba.1⟩
      simp [h, h']
  calc
    2 * crossWeight x A B = crossWeight x A B + crossWeight x A B := two_mul _
    _ = (∑ u : V, ∑ v : V, if u ∈ A ∧ v ∈ B then x u v else 0) +
        (∑ u : V, ∑ v : V, if v ∈ A ∧ u ∈ B then x u v else 0) :=
          congrArg₂ (· + ·) h1 h2
    _ = ∑ u : V, ∑ v : V,
        ((if u ∈ A ∧ v ∈ B then x u v else 0) + (if v ∈ A ∧ u ∈ B then x u v else 0)) := by
          simp_rw [Finset.sum_add_distrib]

/-- Posimodularity identity for symmetric edge weights. -/
lemma posimodularity {x : V → V → ℝ} (hsym : ∀ u v, x u v = x v u)
    (U W : Finset V) :
    cutWeight x U + cutWeight x W =
      cutWeight x (U \ W) + cutWeight x (W \ U) + 2 * crossWeight x (U ∩ W) (U ∪ W)ᶜ := by
  have htwice :
      2 * cutWeight x U + 2 * cutWeight x W =
        2 * cutWeight x (U \ W) + 2 * cutWeight x (W \ U) +
          2 * (2 * crossWeight x (U ∩ W) (U ∪ W)ᶜ) := by
    unfold cutWeight
    rw [two_mul_crossWeight_eq hsym, two_mul_crossWeight_eq hsym,
      two_mul_crossWeight_eq hsym, two_mul_crossWeight_eq hsym,
      two_mul_crossWeight_eq hsym]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huU : u ∈ U <;> by_cases huW : u ∈ W <;>
      by_cases hvU : v ∈ U <;> by_cases hvW : v ∈ W <;>
      simp [huU, huW, hvU, hvW] <;> ring
  linarith

/-- Two tight cuts that share a positive forward edge are comparable. -/
private lemma laminarity {x : V → V → ℝ} (hx : SubtourFeasible x)
    {U W : Finset V} (hU : IsTightCut x U) (hW : IsTightCut x W)
    {e : V × V} (hepos : 0 < x e.1 e.2) (heU : IsForward U e) (heW : IsForward W e) :
    U ⊆ W ∨ W ⊆ U := by
  by_contra hcomp
  push_neg at hcomp
  have hUW_ne : (U \ W).Nonempty := Finset.sdiff_nonempty.mpr hcomp.1
  have hWU_ne : (W \ U).Nonempty := Finset.sdiff_nonempty.mpr hcomp.2
  have hUW_proper : U \ W ≠ Finset.univ := by
    intro h
    have ha : e.1 ∈ U \ W := by
      rw [h]
      exact Finset.mem_univ e.1
    exact (Finset.mem_sdiff.mp ha).2 heW.1
  have hWU_proper : W \ U ≠ Finset.univ := by
    intro h
    have ha : e.1 ∈ W \ U := by
      rw [h]
      exact Finset.mem_univ e.1
    exact (Finset.mem_sdiff.mp ha).2 heU.1
  have hcut1 : 2 ≤ cutWeight x (U \ W) := hx.subtour (U \ W) hUW_ne hUW_proper
  have hcut2 : 2 ≤ cutWeight x (W \ U) := hx.subtour (W \ U) hWU_ne hWU_proper
  have ha_mem : e.1 ∈ U ∩ W := Finset.mem_inter.mpr ⟨heU.1, heW.1⟩
  have hb_mem : e.2 ∈ (U ∪ W)ᶜ := by
    simp [heU.2, heW.2]
  have hcross : x e.1 e.2 ≤ crossWeight x (U ∩ W) (U ∪ W)ᶜ := by
    unfold crossWeight
    calc
      x e.1 e.2 ≤ ∑ v ∈ (U ∪ W)ᶜ, x e.1 v :=
        Finset.single_le_sum (fun v _ => hx.nonneg e.1 v) hb_mem
      _ ≤ ∑ u ∈ U ∩ W, ∑ v ∈ (U ∪ W)ᶜ, x u v :=
        Finset.single_le_sum
          (fun u _ => Finset.sum_nonneg fun v _ => hx.nonneg u v) ha_mem
  have hpos := posimodularity hx.symm U W
  linarith [hU.2.2, hW.2.2]

/-- If each disjoint pair of positive edges has a tight cut in the forward
direction, one tight cut contains them all. -/
theorem exists_tight_cut_covering {x : V → V → ℝ} (hx : SubtourFeasible x)
    (F : Finset (V × V)) (hF : F.Nonempty)
    (hpos : ∀ e ∈ F, 0 < x e.1 e.2)
    (hblock : ∀ e ∈ F, ∀ f ∈ F, e.1 ≠ f.1 → e.2 ≠ f.2 →
      ∃ U : Finset V, IsTightCut x U ∧ Separates U e.1 f.1 e.2 f.2) :
    ∃ U : Finset V, IsTightCut x U ∧ ∀ e ∈ F, IsForward U e := by
  classical
  have hpair : ∀ e ∈ F, ∀ f ∈ F,
      ∃ U : Finset V, IsTightCut x U ∧ IsForward U e ∧ IsForward U f := by
    intro e he f hf
    have hene : e.1 ≠ e.2 := by
      intro h
      have h0 : x e.1 e.2 = 0 := by rw [h, hx.diag_zero]
      linarith [hpos e he]
    have hfne : f.1 ≠ f.2 := by
      intro h
      have h0 : x f.1 f.2 = 0 := by rw [h, hx.diag_zero]
      linarith [hpos f hf]
    by_cases h1 : e.1 = f.1
    · refine ⟨{e.1}, isTightCut_singleton hx hene, ?_, ?_⟩
      · exact ⟨Finset.mem_singleton_self _, fun hm => hene (Finset.mem_singleton.mp hm).symm⟩
      · refine ⟨?_, ?_⟩
        · rw [h1]
          exact Finset.mem_singleton_self _
        · intro hm
          exact hfne ((Finset.mem_singleton.mp hm).trans h1).symm
    · by_cases h2 : e.2 = f.2
      · refine ⟨({e.2} : Finset V)ᶜ, isTightCut_compl_singleton hx hene, ?_, ?_⟩
        · refine ⟨?_, by simp⟩
          simp [hene]
        · refine ⟨?_, by simp [h2]⟩
          simp [h2, hfne]
      · obtain ⟨W, hW, hsep⟩ := hblock e he f hf h1 h2
        rcases hsep with ⟨he1, hf1, he2, hf2⟩ | ⟨he2, hf2, he1, hf1⟩
        · exact ⟨W, hW, ⟨he1, he2⟩, ⟨hf1, hf2⟩⟩
        · refine ⟨Wᶜ, isTightCut_compl hx.symm hW, ?_, ?_⟩
          · exact ⟨by simp [he1], by simp [he2]⟩
          · exact ⟨by simp [hf1], by simp [hf2]⟩
  let cuts : V × V → V × V → Finset (Finset V) := fun e f =>
    Finset.univ.filter fun U => IsTightCut x U ∧ IsForward U e ∧ IsForward U f
  have hcuts_ne : ∀ e ∈ F, ∀ f ∈ F, (cuts e f).Nonempty := by
    intro e he f hf
    obtain ⟨U, hU⟩ := hpair e he f hf
    exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩⟩
  let minCut : (V × V) × (V × V) → Finset V := fun p =>
    if h : (cuts p.1 p.2).Nonempty then
      Classical.choose (Finset.exists_min_image (cuts p.1 p.2) Finset.card h)
    else ∅
  have hmin_spec : ∀ {e f}, e ∈ F → f ∈ F →
      minCut (e, f) ∈ cuts e f ∧
        ∀ W ∈ cuts e f, (minCut (e, f)).card ≤ W.card := by
    intro e f he hf
    have hne := hcuts_ne e he f hf
    simpa [minCut, hne] using
      Classical.choose_spec (Finset.exists_min_image (cuts e f) Finset.card hne)
  obtain ⟨⟨e, f⟩, hef, hmax⟩ :=
    Finset.exists_max_image (F ×ˢ F) (fun p => (minCut p).card) (hF.product hF)
  have he : e ∈ F := (Finset.mem_product.mp hef).1
  have hf : f ∈ F := (Finset.mem_product.mp hef).2
  let U := minCut (e, f)
  have hU_mem : U ∈ cuts e f := (hmin_spec he hf).1
  have hU_min : ∀ W ∈ cuts e f, U.card ≤ W.card := (hmin_spec he hf).2
  have hU_prop : IsTightCut x U ∧ IsForward U e ∧ IsForward U f :=
    (Finset.mem_filter.mp hU_mem).2
  refine ⟨U, hU_prop.1, ?_⟩
  intro g hg
  let A := minCut (e, g)
  let B := minCut (f, g)
  have hA_prop : IsTightCut x A ∧ IsForward A e ∧ IsForward A g :=
    (Finset.mem_filter.mp (hmin_spec he hg).1).2
  have hB_prop : IsTightCut x B ∧ IsForward B f ∧ IsForward B g :=
    (Finset.mem_filter.mp (hmin_spec hf hg).1).2
  have hA_card : A.card ≤ U.card := hmax (e, g) (Finset.mem_product.mpr ⟨he, hg⟩)
  have hB_card : B.card ≤ U.card := hmax (f, g) (Finset.mem_product.mpr ⟨hf, hg⟩)
  have hAU : A ⊆ U := by
    rcases laminarity hx hA_prop.1 hU_prop.1 (hpos e he) hA_prop.2.1 hU_prop.2.1 with h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h hA_card]
  have hBU : B ⊆ U := by
    rcases laminarity hx hB_prop.1 hU_prop.1 (hpos f hf) hB_prop.2.1 hU_prop.2.2 with h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h hB_card]
  rcases laminarity hx hA_prop.1 hB_prop.1 (hpos g hg) hA_prop.2.2 hB_prop.2.2 with hAB | hBA
  · have hB_cuts : B ∈ cuts e f := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB_prop.1, ?_, hB_prop.2.1⟩
      exact ⟨hAB hA_prop.2.1.1, fun hm => hU_prop.2.1.2 (hBU hm)⟩
    have hBeq : B = U := Finset.eq_of_subset_of_card_le hBU (hU_min B hB_cuts)
    rw [← hBeq]
    exact hB_prop.2.2
  · have hA_cuts : A ∈ cuts e f := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA_prop.1, hA_prop.2.1, ?_⟩
      exact ⟨hBA hB_prop.2.1.1, fun hm => hU_prop.2.2.2 (hAU hm)⟩
    have hAeq : A = U := Finset.eq_of_subset_of_card_le hAU (hU_min A hA_cuts)
    rw [← hAeq]
    exact hA_prop.2.2

end CombinatorialCore

section TwoOptStep

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma edgeInd_symm (p q u v : V) : edgeInd p q u v = edgeInd p q v u := by
  unfold edgeInd
  rw [add_comm]
  congr 1 <;> simp [and_comm]

omit [Fintype V] in
lemma edgeInd_diag_zero {p q : V} (hpq : p ≠ q) (u : V) :
    edgeInd p q u u = 0 := by
  unfold edgeInd
  have h1 : ¬ (u = p ∧ u = q) := fun h => hpq (h.1.symm.trans h.2)
  have h2 : ¬ (u = q ∧ u = p) := fun h => hpq (h.2.symm.trans h.1)
  simp [h1, h2]

omit [Fintype V] in
lemma edgeInd_nonneg (p q u v : V) : 0 ≤ edgeInd p q u v := by
  unfold edgeInd
  split_ifs <;> norm_num

omit [Fintype V] in
lemma sum_ite_pair (A B : Finset V) (p q : V) :
    (∑ u ∈ A, ∑ v ∈ B, (if u = p ∧ v = q then (1 : ℝ) else 0)) =
      if p ∈ A ∧ q ∈ B then 1 else 0 := by
  have hinner : ∀ u ∈ A,
      (∑ v ∈ B, (if u = p ∧ v = q then (1 : ℝ) else 0)) =
        if u = p ∧ q ∈ B then 1 else 0 := by
    intro u _
    by_cases hup : u = p
    · subst hup
      simp [Finset.sum_ite_eq']
    · simp [hup]
  rw [Finset.sum_congr rfl hinner]
  by_cases hq : q ∈ B
  · simp [hq, Finset.sum_ite_eq']
  · simp [hq]

private lemma cutWeight_edgeInd (p q : V) (U : Finset V) :
    cutWeight (edgeInd p q) U =
      (if p ∈ U ∧ q ∉ U then (1 : ℝ) else 0) + (if q ∈ U ∧ p ∉ U then 1 else 0) := by
  unfold cutWeight crossWeight edgeInd
  simp_rw [Finset.sum_add_distrib, sum_ite_pair, Finset.mem_compl]

private lemma degree_edgeInd {p q : V} (hpq : p ≠ q) (v : V) :
    degree (edgeInd p q) v = (if v = p then (1 : ℝ) else 0) + (if v = q then 1 else 0) := by
  unfold degree
  rw [cutWeight_edgeInd]
  by_cases hvp : v = p
  · subst hvp
    simp [hpq, hpq.symm]
  · by_cases hvq : v = q
    · subst hvq
      simp [hpq, hpq.symm]
    · simp [hvp, hvq, Ne.symm hvp, Ne.symm hvq]

/-- One edge indicator has the objective value of its edge cost. -/
lemma objective_edgeInd {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u) (p q : V) :
    objective c (edgeInd p q) = c p q := by
  unfold objective edgeInd
  have hpair : ∀ r s : V,
      (∑ u : V, ∑ v : V, c u v * (if u = r ∧ v = s then (1 : ℝ) else 0)) = c r s := by
    intro r s
    have h1 : ∀ u : V,
        (∑ v : V, c u v * (if u = r ∧ v = s then (1 : ℝ) else 0)) =
          if u = r then c u s else 0 := by
      intro u
      by_cases hur : u = r
      · subst hur
        simp
      · simp [hur]
    simp_rw [h1]
    simp
  simp_rw [mul_add, Finset.sum_add_distrib, hpair]
  rw [hc q p]
  ring

lemma cutWeight_linear (x y : V → V → ℝ) (t : ℝ) (U : Finset V) :
    cutWeight (fun u v => x u v + t * y u v) U = cutWeight x U + t * cutWeight y U := by
  unfold cutWeight crossWeight
  simp_rw [Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq V] in
private lemma objective_linear (c x y : V → V → ℝ) (t : ℝ) :
    objective c (fun u v => x u v + t * y u v) = objective c x + t * objective c y := by
  unfold objective
  have hterm : ∀ u v : V, c u v * (x u v + t * y u v) = c u v * x u v + t * (c u v * y u v) := by
    intro u v
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma cutWeight_twoOptDelta (a a' b b' : V) (U : Finset V) :
    cutWeight (twoOptDelta a a' b b') U =
      cutWeight (edgeInd a a') U + cutWeight (edgeInd b b') U -
        cutWeight (edgeInd a b) U - cutWeight (edgeInd a' b') U := by
  unfold cutWeight crossWeight twoOptDelta
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma cutWeight_twoOptDelta_eq_neg_two {a a' b b' : V} {U : Finset V}
    (hsep : Separates U a a' b b') :
    cutWeight (twoOptDelta a a' b b') U = -2 := by
  rw [cutWeight_twoOptDelta, cutWeight_edgeInd, cutWeight_edgeInd,
    cutWeight_edgeInd, cutWeight_edgeInd]
  rcases hsep with ⟨ha, ha', hb, hb'⟩ | ⟨hb, hb', ha, ha'⟩ <;>
    simp [ha, ha', hb, hb'] <;> norm_num

lemma cutWeight_twoOptDelta_nonneg {a a' b b' : V} {U : Finset V}
    (hnsep : ¬ Separates U a a' b b') :
    0 ≤ cutWeight (twoOptDelta a a' b b') U := by
  rw [cutWeight_twoOptDelta, cutWeight_edgeInd, cutWeight_edgeInd,
    cutWeight_edgeInd, cutWeight_edgeInd]
  by_cases ha : a ∈ U <;> by_cases ha' : a' ∈ U <;>
    by_cases hb : b ∈ U <;> by_cases hb' : b' ∈ U <;>
    first
    | exact False.elim (hnsep (Or.inl ⟨ha, ha', hb, hb'⟩))
    | exact False.elim (hnsep (Or.inr ⟨hb, hb', ha, ha'⟩))
    | (simp [ha, ha', hb, hb']; try norm_num)

private lemma objective_twoOptDelta {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u)
    (a a' b b' : V) :
    objective c (twoOptDelta a a' b b') = c a a' + c b b' - c a b - c a' b' := by
  have hsplit : twoOptDelta a a' b b' =
      fun u v => (edgeInd a a' u v + edgeInd b b' u v) +
        (-1 : ℝ) * (edgeInd a b u v + edgeInd a' b' u v) := by
    funext u v
    unfold twoOptDelta
    ring
  rw [hsplit, objective_linear]
  have hsum : ∀ p q r s : V,
      objective c (fun u v => edgeInd p q u v + edgeInd r s u v) = c p q + c r s := by
    intro p q r s
    have h1 := objective_linear c (edgeInd p q) (edgeInd r s) 1
    simpa [objective_edgeInd hc] using h1
  rw [hsum a a' b b', hsum a b a' b']
  ring

/-- A minimum cut that separates the two new pairs, with a specified side. -/
lemma minimum_twoOpt_cut {x : V → V → ℝ} (hx : SubtourFeasible x)
    {a a' b b' : V} (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b') :
    ∃ U : Finset V, a ∈ U ∧ a' ∈ U ∧ b ∉ U ∧ b' ∉ U ∧
      ∀ T, Separates T a a' b b' → cutWeight x U ≤ cutWeight x T := by
  classical
  let B : Finset (Finset V) :=
    Finset.univ.filter fun U => a ∈ U ∧ a' ∈ U ∧ b ∉ U ∧ b' ∉ U
  have hB_ne : B.Nonempty := by
    exact ⟨{a, a'}, by simp [B, hab.symm, ha'b.symm, hab'.symm, ha'b'.symm]⟩
  obtain ⟨U, hU, hm⟩ := Finset.exists_min_image B (cutWeight x) hB_ne
  obtain ⟨ha, ha', hb, hb'⟩ := (Finset.mem_filter.mp hU).2
  refine ⟨U, ha, ha', hb, hb', ?_⟩
  rintro T (hs | ⟨ht, ht', hu, hu'⟩)
  · exact hm T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  · rw [← cutWeight_compl hx.symm T]
    exact hm Tᶜ (by simp [B, ht, ht', hu, hu'])

/-- A specified exchange is feasible if all cuts that lose weight have enough slack. -/
lemma twoOpt_step {c x : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (hx : SubtourFeasible x)
    {a a' b b' : V}
    (haa' : a ≠ a') (hab : a ≠ b) (hab' : a ≠ b')
    (ha'b : a' ≠ b) (ha'b' : a' ≠ b') (hbb' : b ≠ b')
    {ε : ℝ} (hε : 0 ≤ ε) (hε_ab : ε ≤ x a b) (hε_a'b' : ε ≤ x a' b')
    (hε_cut : ∀ U, Separates U a a' b b' → 2 + 2 * ε ≤ cutWeight x U) :
    SubtourFeasible (fun u v => x u v + ε * twoOptDelta a a' b b' u v) ∧
      objective c (fun u v => x u v + ε * twoOptDelta a a' b b' u v) - objective c x =
        ε * (c a a' + c b b' - c a b - c a' b') := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      unfold twoOptDelta
      rw [hx.symm u v, edgeInd_symm a a', edgeInd_symm b b',
        edgeInd_symm a b, edgeInd_symm a' b']
    · intro v
      unfold twoOptDelta
      rw [hx.diag_zero v, edgeInd_diag_zero haa', edgeInd_diag_zero hbb',
        edgeInd_diag_zero hab, edgeInd_diag_zero ha'b']
      ring
    · intro u v
      have hpos1 := edgeInd_nonneg a a' u v
      have hpos2 := edgeInd_nonneg b b' u v
      by_cases h1 : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · have hval_ab : edgeInd a b u v = 1 := by
          unfold edgeInd
          rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv, hab, hab.symm]
        have hval_a'b' : edgeInd a' b' u v = 0 := by
          unfold edgeInd
          rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
            simp [hu, hv, haa', hab', ha'b, hbb', haa'.symm, hab'.symm, ha'b.symm, hbb'.symm]
        have hxuv : x u v = x a b := by
          rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]
          · rw [hu, hv, hx.symm b a]
        have hdelta : -1 ≤ twoOptDelta a a' b b' u v := by
          unfold twoOptDelta
          linarith
        nlinarith
      · by_cases h2 : (u = a' ∧ v = b') ∨ (u = b' ∧ v = a')
        · have hval_ab : edgeInd a b u v = 0 := by
            unfold edgeInd
            rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
              simp [hu, hv, haa', hab', ha'b, hbb', haa'.symm, hab'.symm, ha'b.symm, hbb'.symm]
          have hval_a'b' : edgeInd a' b' u v = 1 := by
            unfold edgeInd
            rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv, ha'b', ha'b'.symm]
          have hxuv : x u v = x a' b' := by
            rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rw [hu, hv]
            · rw [hu, hv, hx.symm b' a']
          have hdelta : -1 ≤ twoOptDelta a a' b b' u v := by
            unfold twoOptDelta
            linarith
          nlinarith
        · have h1a : ¬ (u = a ∧ v = b) := fun h => h1 (Or.inl h)
          have h1b : ¬ (u = b ∧ v = a) := fun h => h1 (Or.inr h)
          have h2a : ¬ (u = a' ∧ v = b') := fun h => h2 (Or.inl h)
          have h2b : ¬ (u = b' ∧ v = a') := fun h => h2 (Or.inr h)
          have hval_ab : edgeInd a b u v = 0 := by
            simp [edgeInd, h1a, h1b]
          have hval_a'b' : edgeInd a' b' u v = 0 := by
            simp [edgeInd, h2a, h2b]
          have hdelta : 0 ≤ twoOptDelta a a' b b' u v := by
            unfold twoOptDelta
            linarith
          nlinarith [hx.nonneg u v]
    · intro v
      unfold degree
      rw [cutWeight_linear, cutWeight_twoOptDelta]
      change degree x v + ε * (degree (edgeInd a a') v + degree (edgeInd b b') v -
        degree (edgeInd a b) v - degree (edgeInd a' b') v) = 2
      rw [hx.degree_two v, degree_edgeInd haa', degree_edgeInd hbb',
        degree_edgeInd hab, degree_edgeInd ha'b']
      ring
    · intro U hUne hUuniv
      rw [cutWeight_linear]
      by_cases hsep : Separates U a a' b b'
      · rw [cutWeight_twoOptDelta_eq_neg_two hsep]
        linarith [hε_cut U hsep]
      · have hge := hx.subtour U hUne hUuniv
        have hdn := cutWeight_twoOptDelta_nonneg hsep
        nlinarith
  · rw [objective_linear, objective_twoOptDelta hc]
    ring

/-- An unblocked disjoint pair of positive edges allows a fractional 2-opt step. -/
private lemma twoOpt_feasible_step {c x : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (hx : SubtourFeasible x)
    {a a' b b' : V}
    (haa' : a ≠ a') (hab : a ≠ b) (hab' : a ≠ b')
    (ha'b : a' ≠ b) (ha'b' : a' ≠ b') (hbb' : b ≠ b')
    (hxab : 0 < x a b) (hxa'b' : 0 < x a' b')
    (hnoblock : ∀ U : Finset V, IsTightCut x U → ¬ Separates U a a' b b') :
    ∃ ε : ℝ, 0 < ε ∧
      SubtourFeasible (fun u v => x u v + ε * twoOptDelta a a' b b' u v) ∧
      objective c (fun u v => x u v + ε * twoOptDelta a a' b b' u v) - objective c x =
        ε * (c a a' + c b b' - c a b - c a' b') := by
  obtain ⟨U, ha, ha', hb, hb', hm⟩ := minimum_twoOpt_cut hx hab hab' ha'b ha'b'
  have hu : U ≠ Finset.univ := fun h => hb (h.symm ▸ Finset.mem_univ b)
  have hs : 2 < cutWeight x U :=
    lt_of_le_of_ne (hx.subtour _ ⟨a, ha⟩ hu) fun h =>
      hnoblock U ⟨⟨a, ha⟩, hu, h.symm⟩ (.inl ⟨ha, ha', hb, hb'⟩)
  let ε := min (min (x a b) (x a' b')) ((cutWeight x U - 2) / 2)
  have hp : 0 < ε := lt_min (lt_min hxab hxa'b') (by linarith)
  refine ⟨ε, hp, twoOpt_step hc hx haa' hab hab' ha'b ha'b' hbb' hp.le
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) ?_⟩
  intro T hT
  have : ε ≤ (cutWeight x U - 2) / 2 := min_le_right _ _
  linarith [hm T hT]

end TwoOptStep

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_le_cutWeight_of_forward {x : V → V → ℝ} (hx : SubtourFeasible x)
    {F : Finset (V × V)} {U : Finset V} (hfor : ∀ e ∈ F, IsForward U e) :
    (∑ e ∈ F, x e.1 e.2) ≤ cutWeight x U := by
  have hsub : F ⊆ U ×ˢ Uᶜ := by
    intro e he
    exact Finset.mem_product.mpr ⟨(hfor e he).1, Finset.mem_compl.mpr (hfor e he).2⟩
  calc
    ∑ e ∈ F, x e.1 e.2 ≤ ∑ e ∈ U ×ˢ Uᶜ, x e.1 e.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx.nonneg e.1 e.2
    _ = cutWeight x U := by
      unfold cutWeight crossWeight
      rw [Finset.sum_product]

omit [Fintype V] [DecidableEq V] in
lemma crossWeight_eq_sum_product (x : V → V → ℝ) (A B : Finset V) :
    crossWeight x A B = ∑ e ∈ A ×ˢ B, x e.1 e.2 := by
  unfold crossWeight
  exact (Finset.sum_product (s := A) (t := B) (f := fun e : V × V => x e.1 e.2)).symm

private lemma crossWeight_eq_sum_pos {x : V → V → ℝ} (hx : SubtourFeasible x)
    (A B : Finset V) :
    crossWeight x A B = ∑ e ∈ (A ×ˢ B).filter (fun e => 0 < x e.1 e.2), x e.1 e.2 := by
  rw [crossWeight_eq_sum_product]
  symm
  refine Finset.sum_filter_of_ne fun e _ hne => ?_
  exact lt_of_le_of_ne (hx.nonneg e.1 e.2) (Ne.symm hne)

/-- At an LP optimum, one tight cut contains all good positive edges in its forward cut. -/
theorem exists_tight_cut_covering_good_edges {c x : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (hopt : IsLPOptimum c x)
    (S : Finset V) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ)
    (F : Finset (V × V))
    (hFsub : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∉ S ∧ 0 < x e.1 e.2)
    (hstrict : ∀ e ∈ F, ∀ f ∈ F, e.1 ≠ f.1 → e.2 ≠ f.2 →
      c e.1 f.1 + c e.2 f.2 < c e.1 e.2 + c f.1 f.2) :
    ∃ U : Finset V, IsTightCut x U ∧ ∀ e ∈ F, IsForward U e := by
  by_cases hFne : F.Nonempty
  · refine exists_tight_cut_covering hopt.1 F hFne (fun e he => (hFsub e he).2.2) ?_
    intro e he f hf h1 h2
    by_contra hnoblock
    push_neg at hnoblock
    obtain ⟨heS, heT, hepos⟩ := hFsub e he
    obtain ⟨hfS, hfT, hfpos⟩ := hFsub f hf
    have he12 : e.1 ≠ e.2 := fun h => heT (h ▸ heS)
    have he1f2 : e.1 ≠ f.2 := fun h => hfT (h ▸ heS)
    have hf1e2 : f.1 ≠ e.2 := fun h => heT (h ▸ hfS)
    have hf12 : f.1 ≠ f.2 := fun h => hfT (h ▸ hfS)
    obtain ⟨ε, hε, hfeas, hdiff⟩ :=
      twoOpt_feasible_step hc hopt.1 h1 he12 he1f2 hf1e2 hf12 h2 hepos hfpos hnoblock
    have hle : objective c x ≤ objective c (fun u v => x u v + ε * twoOptDelta e.1 f.1 e.2 f.2 u v) :=
      hopt.2 _ hfeas
    have hlt : c e.1 f.1 + c e.2 f.2 - c e.1 e.2 - c f.1 f.2 < 0 := by
      linarith [hstrict e he f hf h1 h2]
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hFne
    obtain ⟨a, ha⟩ := hSne
    have hSc_ne : Sᶜ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hSuniv (by rw [← compl_compl S, h, Finset.compl_empty])
    obtain ⟨b, hb⟩ := hSc_ne
    have hab : a ≠ b := fun h => (Finset.mem_compl.mp hb) (h ▸ ha)
    refine ⟨{a}, isTightCut_singleton hopt.1 hab, ?_⟩
    intro e he
    rw [hFne] at he
    exact False.elim (Finset.not_mem_empty e he)

/-- Strict 2-opt cut theorem for the symmetric Held–Karp LP. -/
theorem strict_twoOpt_cut_eq_two {c x : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (hopt : IsLPOptimum c x)
    (S : Finset V) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ)
    (hstrict : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ Sᶜ, ∀ b' ∈ Sᶜ,
      a ≠ a' → b ≠ b' → c a a' + c b b' < c a b + c a' b') :
    cutWeight x S = 2 := by
  classical
  let F : Finset (V × V) := (S ×ˢ Sᶜ).filter fun e => 0 < x e.1 e.2
  have hFsub : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∉ S ∧ 0 < x e.1 e.2 := by
    intro e he
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    exact ⟨ha, Finset.mem_compl.mp hb, hpos⟩
  obtain ⟨U, hU, hfor⟩ :=
    exists_tight_cut_covering_good_edges hc hopt S hSne hSuniv F hFsub
      (fun e he f hf h1 h2 =>
        hstrict e.1 (hFsub e he).1 f.1 (hFsub f hf).1
          e.2 (Finset.mem_compl.mpr (hFsub e he).2.1)
          f.2 (Finset.mem_compl.mpr (hFsub f hf).2.1) h1 h2)
  have hle : cutWeight x S ≤ 2 := by
    calc
      cutWeight x S = ∑ e ∈ F, x e.1 e.2 := crossWeight_eq_sum_pos hopt.1 S Sᶜ
      _ ≤ cutWeight x U := sum_le_cutWeight_of_forward hopt.1 hfor
      _ = 2 := hU.2.2
  exact le_antisymm hle (hopt.1.subtour S hSne hSuniv)

private lemma row_sum_le_degree {x : V → V → ℝ} (hx : SubtourFeasible x)
    (u : V) (B : Finset V) : (∑ v ∈ B, x u v) ≤ degree x u := by
  calc
    ∑ v ∈ B, x u v ≤ ∑ v : V, x u v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun v _ _ => hx.nonneg u v
    _ = degree x u := by
      unfold degree cutWeight crossWeight
      rw [Finset.sum_singleton]
      have hsplit := Finset.add_sum_erase Finset.univ (fun v => x u v) (Finset.mem_univ u)
      dsimp only at hsplit
      have herase : Finset.univ.erase u = ({u} : Finset V)ᶜ := by
        ext v
        simp [eq_comm]
      rw [herase, hx.diag_zero u, zero_add] at hsplit
      exact hsplit.symm

/-- Clean cut bound and `2 * |D| + 2` cut bound for dirty vertices `D`. -/
theorem dirty_vertex_cut_bounds {c x : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (hopt : IsLPOptimum c x)
    (S D : Finset V) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ)
    (hstrict : ∀ a ∈ S \ D, ∀ a' ∈ S \ D, ∀ b ∈ Sᶜ \ D, ∀ b' ∈ Sᶜ \ D,
      a ≠ a' → b ≠ b' → c a a' + c b b' < c a b + c a' b') :
    crossWeight x (S \ D) (Sᶜ \ D) ≤ 2 ∧ cutWeight x S ≤ 2 * (D.card : ℝ) + 2 := by
  classical
  let Eclean : Finset (V × V) := (S \ D) ×ˢ (Sᶜ \ D)
  let F : Finset (V × V) := Eclean.filter fun e => 0 < x e.1 e.2
  have hFsub : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∉ S ∧ 0 < x e.1 e.2 := by
    intro e he
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    exact ⟨(Finset.mem_sdiff.mp ha).1, Finset.mem_compl.mp (Finset.mem_sdiff.mp hb).1, hpos⟩
  obtain ⟨U, hU, hfor⟩ :=
    exists_tight_cut_covering_good_edges hc hopt S hSne hSuniv F hFsub
      (fun e he f hf h1 h2 => by
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
        obtain ⟨ha', hb'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
        exact hstrict e.1 ha f.1 ha' e.2 hb f.2 hb' h1 h2)
  have hclean : crossWeight x (S \ D) (Sᶜ \ D) ≤ 2 := by
    calc
      crossWeight x (S \ D) (Sᶜ \ D) = ∑ e ∈ F, x e.1 e.2 :=
        crossWeight_eq_sum_pos hopt.1 (S \ D) (Sᶜ \ D)
      _ ≤ cutWeight x U := sum_le_cutWeight_of_forward hopt.1 hfor
      _ = 2 := hU.2.2
  refine ⟨hclean, ?_⟩
  have hEclean_sub : Eclean ⊆ S ×ˢ Sᶜ :=
    Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset
  have hdirty_sub : (S ×ˢ Sᶜ) \ Eclean ⊆ ((S ∩ D) ×ˢ Sᶜ) ∪ (S ×ˢ (Sᶜ ∩ D)) := by
    intro e he
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    by_cases haD : e.1 ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨ha, haD⟩, hb⟩)
    · have hbD : e.2 ∈ D := by
        by_contra hbnot
        exact hnot (Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨ha, haD⟩, Finset.mem_sdiff.mpr ⟨hb, hbnot⟩⟩)
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨ha, Finset.mem_inter.mpr ⟨hb, hbD⟩⟩)
  have hunion_le :
      (∑ e ∈ ((S ∩ D) ×ˢ Sᶜ) ∪ (S ×ˢ (Sᶜ ∩ D)), x e.1 e.2) ≤
        (∑ e ∈ (S ∩ D) ×ˢ Sᶜ, x e.1 e.2) + (∑ e ∈ S ×ˢ (Sᶜ ∩ D), x e.1 e.2) := by
    have hui := Finset.sum_union_inter
      (s₁ := (S ∩ D) ×ˢ Sᶜ) (s₂ := S ×ˢ (Sᶜ ∩ D)) (f := fun e : V × V => x e.1 e.2)
    have hnonneg : 0 ≤ ∑ e ∈ ((S ∩ D) ×ˢ Sᶜ) ∩ (S ×ˢ (Sᶜ ∩ D)), x e.1 e.2 :=
      Finset.sum_nonneg fun e _ => hopt.1.nonneg e.1 e.2
    linarith
  have hpart1 : (∑ e ∈ (S ∩ D) ×ˢ Sᶜ, x e.1 e.2) ≤ 2 * ((S ∩ D).card : ℝ) := by
    rw [Finset.sum_product]
    calc
      ∑ a ∈ S ∩ D, ∑ b ∈ Sᶜ, x a b ≤ ∑ a ∈ S ∩ D, (2 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← hopt.1.degree_two a]
        exact row_sum_le_degree hopt.1 a Sᶜ
      _ = 2 * ((S ∩ D).card : ℝ) := by
        simp [mul_comm]
  have hpart2 : (∑ e ∈ S ×ˢ (Sᶜ ∩ D), x e.1 e.2) ≤ 2 * ((Sᶜ ∩ D).card : ℝ) := by
    rw [Finset.sum_product, Finset.sum_comm]
    calc
      ∑ b ∈ Sᶜ ∩ D, ∑ a ∈ S, x a b = ∑ b ∈ Sᶜ ∩ D, ∑ a ∈ S, x b a := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hopt.1.symm a b
      _ ≤ ∑ b ∈ Sᶜ ∩ D, (2 : ℝ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← hopt.1.degree_two b]
        exact row_sum_le_degree hopt.1 b S
      _ = 2 * ((Sᶜ ∩ D).card : ℝ) := by
        simp [mul_comm]
  have hcard : (S ∩ D).card + (Sᶜ ∩ D).card = D.card := by
    have hdisj : Disjoint (S ∩ D) (Sᶜ ∩ D) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).1) (Finset.mem_inter.mp hv1).1
    have hunion : (S ∩ D) ∪ (Sᶜ ∩ D) = D := by
      ext v
      by_cases hv : v ∈ S <;> simp [hv]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hdirty_le : (∑ e ∈ (S ×ˢ Sᶜ) \ Eclean, x e.1 e.2) ≤ 2 * (D.card : ℝ) := by
    have h1 : (∑ e ∈ (S ×ˢ Sᶜ) \ Eclean, x e.1 e.2) ≤
        ∑ e ∈ ((S ∩ D) ×ˢ Sᶜ) ∪ (S ×ˢ (Sᶜ ∩ D)), x e.1 e.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hdirty_sub fun e _ _ => hopt.1.nonneg e.1 e.2
    have hcardR : ((S ∩ D).card : ℝ) + ((Sᶜ ∩ D).card : ℝ) = (D.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hsplit : cutWeight x S =
      (∑ e ∈ (S ×ˢ Sᶜ) \ Eclean, x e.1 e.2) + crossWeight x (S \ D) (Sᶜ \ D) := by
    unfold cutWeight
    rw [crossWeight_eq_sum_product, crossWeight_eq_sum_product]
    exact (Finset.sum_sdiff hEclean_sub).symm
  linarith

#print axioms exists_tight_cut_covering
#print axioms exists_tight_cut_covering_good_edges
#print axioms strict_twoOpt_cut_eq_two
#print axioms dirty_vertex_cut_bounds
#print axioms objective_edgeInd
#print axioms cutWeight_eq_two_mul_card_sub

end MainTheorems

end FractionalCuts
