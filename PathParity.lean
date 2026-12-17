import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace PathParity

private lemma even_internal_sum {V : Type*} [DecidableEq V]
    (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0)
    (S : Finset V) :
    Even (∑ u ∈ S, ∑ v ∈ S, w u v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    simp_rw [Finset.sum_insert hx]
    rw [hdiag x, zero_add, Finset.sum_add_distrib]
    have hswap : (∑ u ∈ s, w u x) = ∑ v ∈ s, w x v :=
      Finset.sum_congr rfl fun u _ => hsym u x
    rw [hswap]
    rcases ih with ⟨k, hk⟩
    exact ⟨(∑ v ∈ s, w x v) + k, by omega⟩

private lemma sum_deg_add_endpoints
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : V → V → ℕ) (comp : V → C) (a b : C → V) (hab : ∀ i, a i ≠ b i)
    (hdeg : ∀ u, (∑ v : V, w u v) = if u = a (comp u) ∨ u = b (comp u) then 1 else 2)
    (i : C) (S : Finset V) (hS : ∀ u ∈ S, comp u = i) :
    (∑ u ∈ S, ∑ v : V, w u v) + (if a i ∈ S then 1 else 0) + (if b i ∈ S then 1 else 0) =
      2 * S.card := by
  rw [← Finset.sum_ite_eq S (a i) (fun _ => 1), ← Finset.sum_ite_eq S (b i) (fun _ => 1),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpoint :
      ∑ u ∈ S, ((∑ v : V, w u v) + (if a i = u then 1 else 0) + (if b i = u then 1 else 0)) =
        ∑ _u ∈ S, 2 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hdeg u, hS u hu]
    by_cases hua : u = a i
    · subst hua; simp [hab i, Ne.symm (hab i)]
    · by_cases hub : u = b i
      · subst hub; simp [hab i, Ne.symm (hab i)]
      · simp [hua, hub, Ne.symm hua, Ne.symm hub]
  rw [hpoint, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_deg_eq_internal_add_outgoing
    {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (S : Finset V) :
    (∑ u ∈ S, ∑ v : V, w u v) =
      (∑ u ∈ S, ∑ v ∈ S, w u v) + ∑ u ∈ S, ∑ v : V, if v ∉ S then w u v else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hmem : (∑ v ∈ S, w u v) = ∑ v : V, if v ∈ S then w u v else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext v; simp
  rw [hmem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S <;> simp [hv]

private lemma even_outgoing_of_endpoints_iff
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0)
    (comp : V → C) (a b : C → V) (hab : ∀ i, a i ≠ b i)
    (hdeg : ∀ u, (∑ v : V, w u v) = if u = a (comp u) ∨ u = b (comp u) then 1 else 2)
    (i : C) (S : Finset V) (hS : ∀ u ∈ S, comp u = i)
    (heq : a i ∈ S ↔ b i ∈ S) :
    Even (∑ u ∈ S, ∑ v : V, if v ∉ S then w u v else 0) := by
  have h1 := sum_deg_add_endpoints w comp a b hab hdeg i S hS
  have h2 := sum_deg_eq_internal_add_outgoing w S
  rcases even_internal_sum w hsym hdiag S with ⟨k, hk⟩
  by_cases ha : a i ∈ S
  · have hb : b i ∈ S := heq.mp ha
    simp only [ha, hb, ↓reduceIte] at h1
    exact ⟨S.card - k - 1, by omega⟩
  · have hb : b i ∉ S := fun h => ha (heq.mpr h)
    simp only [ha, hb, ↓reduceIte] at h1
    exact ⟨S.card - k, by omega⟩

private lemma outgoing_eq_true_false
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : V → V → ℕ) (comp : V → C)
    (hwithin : ∀ u v, 0 < w u v → comp u = comp v)
    (f : V → Bool) (i : C) :
    (∑ u ∈ Finset.univ.filter (fun u => comp u = i ∧ f u = true),
        ∑ v : V, if v ∉ Finset.univ.filter (fun u => comp u = i ∧ f u = true) then w u v else 0) =
      ∑ u ∈ Finset.univ.filter (fun u => comp u = i ∧ f u = true),
        ∑ v : V, if f v = false then w u v else 0 := by
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
  have hui : comp u = i := (Finset.mem_filter.mp hu).2.1
  cases hfv : f v
  · simp [hfv]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfv, and_true, Bool.true_eq_false,
      ↓reduceIte]
    by_cases hvi : comp v = i
    · simp [hvi]
    · simp only [hvi, not_false_eq_true, ↓reduceIte]
      by_contra hne
      exact hvi ((hwithin u v (Nat.pos_of_ne_zero hne)).symm.trans hui)

private lemma const_of_component_cut_zero
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u) (comp : V → C)
    (hwithin : ∀ u v, 0 < w u v → comp u = comp v)
    (hconn : ∀ g : V → Bool, (∀ u v, 0 < w u v → g u = g v) →
      ∀ u v, comp u = comp v → g u = g v)
    (f : V → Bool) (i : C)
    (hzero : (∑ u ∈ Finset.univ.filter (fun u => comp u = i ∧ f u = true),
        ∑ v : V, if f v = false then w u v else 0) = 0) :
    ∀ u v, comp u = i → comp v = i → f u = f v := by
  have hcut0 : ∀ x y, comp x = i → f x = true → f y = false → w x y = 0 := by
    intro x y hxi hfx hfy
    have hx : x ∈ Finset.univ.filter (fun u => comp u = i ∧ f u = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi, hfx⟩
    have hsum : (∑ v : V, if f v = false then w x v else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hzero) x hx
    have hterm : (if f y = false then w x y else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) y (Finset.mem_univ y)
    simpa [hfy] using hterm
  let g : V → Bool := fun v => if comp v = i then f v else false
  have hg : ∀ u v, 0 < w u v → g u = g v := by
    intro u v hpos
    have hcomp : comp u = comp v := hwithin u v hpos
    by_cases hui : comp u = i
    · have hvi : comp v = i := hcomp.symm.trans hui
      simp only [g, hui, hvi, ↓reduceIte]
      cases hfu : f u <;> cases hfv : f v
      · rfl
      · have := hcut0 v u hvi hfv hfu; rw [hsym u v] at hpos; omega
      · have := hcut0 u v hui hfu hfv; omega
      · rfl
    · have hvi : comp v ≠ i := fun h => hui (hcomp.trans h)
      simp [g, hui, hvi]
  intro u v hui hvi
  simpa [g, hui, hvi] using hconn g hg u v (hui.trans hvi.symm)

private lemma component_cut_lower_bound
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0)
    (comp : V → C) (a b : C → V)
    (hcomp_a : ∀ i, comp (a i) = i) (hcomp_b : ∀ i, comp (b i) = i)
    (hab : ∀ i, a i ≠ b i)
    (hwithin : ∀ u v, 0 < w u v → comp u = comp v)
    (hconn : ∀ g : V → Bool, (∀ u v, 0 < w u v → g u = g v) →
      ∀ u v, comp u = comp v → g u = g v)
    (hdeg : ∀ u, (∑ v : V, w u v) = if u = a (comp u) ∨ u = b (comp u) then 1 else 2)
    (f : V → Bool) (i : C) :
    (if (∀ u v, comp u = i → comp v = i → f u = f v) then 0
      else if f (a i) ≠ f (b i) then 1 else 2) ≤
      ∑ u ∈ Finset.univ.filter (fun u => comp u = i ∧ f u = true),
        ∑ v : V, if f v = false then w u v else 0 := by
  set S := Finset.univ.filter (fun u => comp u = i ∧ f u = true)
  set cut := ∑ u ∈ S, ∑ v : V, if f v = false then w u v else 0
  by_cases hconst : ∀ u v, comp u = i → comp v = i → f u = f v
  · rw [if_pos hconst]; exact Nat.zero_le _
  · rw [if_neg hconst]
    have hne : cut ≠ 0 := fun hz =>
      hconst (const_of_component_cut_zero w hsym comp hwithin hconn f i hz)
    by_cases hdiff : f (a i) ≠ f (b i)
    · rw [if_pos hdiff]; omega
    · rw [if_neg hdiff]
      have heq : f (a i) = f (b i) := not_not.mp hdiff
      have hS : ∀ u ∈ S, comp u = i := fun u hu => (Finset.mem_filter.mp hu).2.1
      have hmem : a i ∈ S ↔ b i ∈ S := by simp [S, hcomp_a i, hcomp_b i, heq]
      have heven : Even cut := by
        dsimp only [cut, S]
        rw [← outgoing_eq_true_false w comp hwithin f i]
        exact even_outgoing_of_endpoints_iff w hsym hdiag comp a b hab hdeg i S hS hmem
      rcases heven with ⟨k, hk⟩
      omega

private lemma sum_components_eq_true_false
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (w : V → V → ℕ) (comp : V → C) (f : V → Bool) :
    (∑ i : C, ∑ u ∈ Finset.univ.filter (fun u => comp u = i ∧ f u = true),
        ∑ v : V, if f v = false then w u v else 0) =
      ∑ u : V, ∑ v : V, if f u = true ∧ f v = false then w u v else 0 := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases hfu : f u
  · simp
  · simp only [and_true, true_and]
    rw [Finset.sum_ite_eq]
    simp

private lemma two_mul_true_false_eq_total_cut
    {V : Type*} [Fintype V]
    (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u) (f : V → Bool) :
    2 * (∑ u : V, ∑ v : V, if f u = true ∧ f v = false then w u v else 0) =
      ∑ u : V, ∑ v : V, if f u ≠ f v then w u v else 0 := by
  have hsplit :
      (∑ u : V, ∑ v : V, if f u ≠ f v then w u v else 0) =
        (∑ u : V, ∑ v : V, if f u = true ∧ f v = false then w u v else 0) +
          (∑ u : V, ∑ v : V, if f u = false ∧ f v = true then w u v else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases f u <;> cases f v <;> simp
  have hrev :
      (∑ u : V, ∑ v : V, if f u = false ∧ f v = true then w u v else 0) =
        ∑ u : V, ∑ v : V, if f u = true ∧ f v = false then w u v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    cases f u <;> cases f v <;> simp [hsym v u]
  rw [hsplit, hrev, two_mul]

/-- This theorem gives a lower bound for the cut weight of a path forest. -/
theorem path_parity_cut_bound
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (w : V → V → ℕ)
    (hsym : ∀ u v, w u v = w v u)
    (hdiag : ∀ u, w u u = 0)
    (comp : V → C)
    (a b : C → V)
    (hcomp_a : ∀ i, comp (a i) = i)
    (hcomp_b : ∀ i, comp (b i) = i)
    (hab : ∀ i, a i ≠ b i)
    (hwithin : ∀ u v, 0 < w u v → comp u = comp v)
    (hconn : ∀ g : V → Bool, (∀ u v, 0 < w u v → g u = g v) →
      ∀ u v, comp u = comp v → g u = g v)
    (hdeg : ∀ u, (∑ v : V, w u v) = if u = a (comp u) ∨ u = b (comp u) then 1 else 2)
    (f : V → Bool) :
    (∑ i : C, if (∀ u v, comp u = i → comp v = i → f u = f v) then 0
      else if f (a i) ≠ f (b i) then 1 else 2) ≤
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if f u ≠ f v then (w u v : ℝ) else 0 := by
  let costNat (i : C) : ℕ :=
    if (∀ u v, comp u = i → comp v = i → f u = f v) then 0
    else if f (a i) ≠ f (b i) then 1 else 2
  have hsum_nat :
      (∑ i : C, costNat i) ≤
        ∑ u : V, ∑ v : V, if f u = true ∧ f v = false then w u v else 0 := by
    rw [← sum_components_eq_true_false w comp f]
    exact Finset.sum_le_sum fun i _ =>
      component_cut_lower_bound w hsym hdiag comp a b hcomp_a hcomp_b hab hwithin hconn hdeg f i
  have hdouble :
      2 * (∑ i : C, costNat i) ≤ ∑ u : V, ∑ v : V, if f u ≠ f v then w u v else 0 := by
    rw [← two_mul_true_false_eq_total_cut w hsym f]
    exact Nat.mul_le_mul_left 2 hsum_nat
  have hcast :
      ((2 * ∑ i : C, costNat i : ℕ) : ℝ) ≤
        ((∑ u : V, ∑ v : V, if f u ≠ f v then w u v else 0 : ℕ) : ℝ) := by
    exact_mod_cast hdouble
  have hlhs :
      ((∑ i : C, costNat i : ℕ) : ℝ) =
        ∑ i : C, if (∀ u v, comp u = i → comp v = i → f u = f v) then (0 : ℝ)
          else if f (a i) ≠ f (b i) then 1 else 2 := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [costNat]
    split_ifs <;> norm_num
  have hrhs :
      ((∑ u : V, ∑ v : V, if f u ≠ f v then w u v else 0 : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if f u ≠ f v then (w u v : ℝ) else 0 := by
    simp [Nat.cast_sum, apply_ite]
  rw [Nat.cast_mul, Nat.cast_ofNat, hlhs, hrhs] at hcast
  linarith

#print axioms path_parity_cut_bound

end PathParity
