import TriangleParity
import CapSupport

/-!
# The cost of the rails in a walk

Charge one for each rail step and two for each cap arc.
The two ends of the cap arc contribute one each.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

/-- The cost of one rail includes its share of the two cap triangles. -/
def railPrice (R : Equiv.Perm (I × Bool))
    (f : City I n → City I n → ℕ) (i : I) : ℕ :=
  railCapCount R f (i, false) + railCapCount R f (i, true) +
    ∑ t, railStepCount f i t

/-- An even rail with no zero entry costs two more units. -/
theorem railPrice_lower (hl : ∀ i, LocalRailBound R f i) (i : I) :
    (n + 2) + (if i ∈ evenRails R f then n else 0) ≤ railPrice R f i ∧
    (Even (railCapCount R f (i, false)) →
      0 < railCapCount R f (i, false) → 0 < railCapCount R f (i, true) →
      (∀ t, 0 < railStepCount f i t) →
      (n + 2) + (if i ∈ evenRails R f then n else 0) + 2 ≤ railPrice R f i) := by
  have hb := (hl i).2.2.2
  simp only [evenRails, mem_filter, mem_univ, true_and, railPrice]
  refine ⟨(Nat.le_add_right _ _).trans hb, ?_⟩
  intro he ha hb' ht
  rw [if_pos he] at hb ⊢
  rw [if_pos ⟨he, ha, hb', ht⟩] at hb
  exact hb

/-- The total bound retains the cost of a rail with all entries positive. -/
theorem total_railPrice (hl : ∀ i, LocalRailBound R f i) :
    let base := Fintype.card I * (n + 2) + (evenRails R f).card * n
    base ≤ ∑ i, railPrice R f i ∧
    ((∃ i, Even (railCapCount R f (i, false)) ∧
      0 < railCapCount R f (i, false) ∧ 0 < railCapCount R f (i, true) ∧
      ∀ t, 0 < railStepCount f i t) → base + 2 ≤ ∑ i, railPrice R f i) := by
  let b (i : I) := n + 2 + if i ∈ evenRails R f then n else 0
  have he : ∑ i, b i = Fintype.card I * (n + 2) + (evenRails R f).card * n := by
    simp only [b, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
      univ_inter, sum_const, smul_eq_mul, card_univ, Nat.mul_add]
  dsimp only
  rw [← he]
  refine ⟨sum_le_sum fun i _ => (railPrice_lower hl i).1, ?_⟩
  rintro ⟨a,ha,hf,hg,ht⟩
  calc
    _ = ∑ i, (b i + if i = a then 2 else 0) := by simp [sum_add_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i = a
      · subst i
        rw [if_pos rfl]
        exact (railPrice_lower hl a).2 ha hf hg ht
      · rw [if_neg hi, add_zero]
        exact (railPrice_lower hl i).1

/-- A capacity bound gives a budget for each rail. -/
theorem railPrice_upper (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (F : Fin m → City I n → City I n → ℕ)
    (hload : ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) ≤ C * x u v) (i : I) :
    ((∑ j, railPrice R (F j) i : ℕ) : ℝ) ≤ C * (n + 2) ∧
    (((∑ j, railPrice R (F j) i : ℕ) : ℝ) = C * (n + 2) → ∃ a : ℕ, C = 2 * a) := by
  have hc (p : I × Bool) :
      ((∑ j, railCapCount R (F j) p : ℕ) : ℝ) ≤ C ∧
      (((∑ j, railCapCount R (F j) p : ℕ) : ℝ) = C → ∃ a : ℕ, C = 2 * a) := by
    have hb (q : I × Bool) :
        ((∑ j, F j (tip n q) (tip n (R q)) : ℕ) : ℝ) ≤ C * (1 / 2) := by
      simpa only [port_arc_half hn hx hv hR hsep] using hload (tip n q) (tip n (R q))
    have hp := hb (R.symm p)
    rw [Equiv.apply_symm_apply] at hp
    simp only [railCapCount_eq hR, sum_add_distrib, Nat.cast_add]
    constructor
    · linarith [hb p]
    · intro he
      refine ⟨∑ j, F j (tip n p) (tip n (R p)), ?_⟩
      linarith [hb p]
  have hs : ((∑ j, ∑ t, railStepCount (F j) i t : ℕ) : ℝ) ≤ n * C := by
    rw [sum_comm, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin n, C := by
        refine sum_le_sum fun t _ => ?_
        have hne : (i,t.castSucc) ≠ (i,t.succ) := by
          intro he
          have he' := congrArg (fun p : City I n => p.2.val) he
          simp at he'
        exact (hload _ _).trans (mul_le_of_le_one_right hC
          (HalfCuts.subtour_edge_le_one hsize hx hne))
      _ = _ := by simp
  simp only [railPrice, sum_add_distrib, Nat.cast_add]
  have hf := hc (i,false)
  have ht := hc (i,true)
  constructor
  · linarith [hf.1,ht.1]
  · intro he
    apply hf.2
    linarith [hf.1,ht.1]

#print axioms total_railPrice
#print axioms railPrice_upper

end

end RailBridge.Subdivision
