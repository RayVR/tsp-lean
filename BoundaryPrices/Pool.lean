import BoundaryPrices.AtomBudget

/-!
# One edge budget for all boundary colors

The laws can give each boundary coloring a different mass. Each coloring
keeps its two marginal laws. Only the sum of the repair loads matters.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

/-- Reserve a minimum amount on the inside for each boundary coloring.
The remaining demand can use either shore at a fixed rate. -/
theorem divide_budget {C : Type} [Fintype C] {a d : C → ℝ} {m R Z : ℝ}
    (hm : 0 < m) (ha : ∀ t, 0 ≤ a t) (hz : 0 ≤ Z)
    (hmin : ∑ t, a t ≤ R) (hsum : ∑ t, max (d t) (m * a t) ≤ m*R + Z) :
    ∃ r s : C → ℝ, (∀ t, a t ≤ r t) ∧ (∀ t, 0 ≤ s t) ∧
      (∀ t, d t ≤ m * r t + s t) ∧ (∑ t, r t ≤ R) ∧ (∑ t, s t ≤ Z) ∧
      ∀ t, 0 ≤ r t := by
  let f (t) := max (d t) (m * a t) - m * a t
  have hf (t) : 0 ≤ f t := sub_nonneg.mpr (le_max_right _ _)
  have hh : ∑ t, f t ≤ m * (R - ∑ t, a t) + Z := by
    simp only [f,sum_sub_distrib,← mul_sum]
    linarith only [hsum]
  obtain ⟨b,hb,hb',hneed,hout⟩ : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
      (1-b) * ∑ t, f t ≤ m * (R - ∑ t, a t) ∧ b * ∑ t, f t ≤ Z := by
    rcases le_or_gt (∑ t, f t) Z with h|h
    · exact ⟨1,zero_le_one,le_rfl,by simpa using mul_nonneg hm.le (sub_nonneg.mpr hmin),
        by simpa using h⟩
    have hn := hz.trans_lt h
    have he := div_mul_cancel₀ Z hn.ne'
    exact ⟨_,div_nonneg hz hn.le,(div_le_one hn).mpr h.le,by linarith only [hh,he],he.le⟩
  let r (t) := a t + (1-b) * f t / m
  have hr (t) : a t ≤ r t :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hb') (hf t)) hm.le)
  refine ⟨r,fun t => b * f t,hr,fun t => mul_nonneg hb (hf t),?_,?_,?_,fun t => (ha t).trans (hr t)⟩
  · intro t
    calc
      _ ≤ max (d t) (m * a t) := le_max_left _ _
      _ = m * a t + f t := by unfold f; ring
      _ = _ := by unfold r; field_simp; ring
  · simp only [r,sum_add_distrib,← sum_div,← mul_sum]
    exact add_le_of_le_sub_left ((div_le_iff₀ hm).mpr (hneed.trans_eq (mul_comm _ _)))
  rwa [← mul_sum]

#print axioms divide_budget

variable {C : Type} [Fintype C] [Fintype X] [Fintype Y]
    {p : C → X → ℝ} {q : C → Y → ℝ} {F : C → X → Row E} {G : C → Y → Row E}

/-- Combine the conditional laws. An edge can have high frequency
at a particular boundary coloring if the total is at most one sixth. -/
theorem pool_laws (hsum : ∑ t, ∑ i, p t i = 1)
    {R Z : ℝ}
    (hle : ∀ e ∈ inside g S, (∑ t, ∑ i, if e ∈ (F t i).H then p t i else 0) + R ≤ 1/6)
    (hre : ∀ e ∉ inside g S, (∑ t, ∑ j, if e ∈ (G t j).H then q t j else 0) + Z ≤ 1/6)
    {r s : C → ℝ} (hr : ∑ t, r t ≤ R) (hs : ∑ t, s t ≤ Z)
    (hroute : ∀ t, Routed (p t) (q t)
      (fun i j => Valid g u (glue g S (F t i) (G t j)))
      (fun i j e => e ∈ inside g S ∪ inside g (Sᶜ.erase u) ∧
        Valid g u ((glue g S (F t i) (G t j)).addEdges {e}))
      (fun e => if e ∈ inside g S then r t else s t)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (z : Ω → ℝ) (l : Ω → C)
      (x : Ω → X) (y : Ω → Y) (H : Ω → Finset E),
      (∀ w, 0 ≤ z w) ∧ (∑ w, z w = 1) ∧
      (∀ a : C → X → ℝ, ∀ c : C → Y → ℝ,
        (∑ w, z w * (a (l w) (x w) + c (l w) (y w))) =
          ∑ t, mean (p t) (q t) (a t) (c t)) ∧
      (∀ w, (H w).card ≤ 1 ∧ H w ⊆ inside g S ∪ inside g (Sᶜ.erase u) ∧
        Valid g u ((glue g S (F (l w) (x w)) (G (l w) (y w))).addEdges (H w))) ∧
      ∀ e, (∑ w, if e ∈ (glue g S (F (l w) (x w)) (G (l w) (y w))).H ∪ H w
        then z w else 0) ≤ 1/6 := by
  let B (t : C) (e : E) :=
    (if e ∈ inside g S then ∑ i, if e ∈ (F t i).H then p t i else 0
     else ∑ j, if e ∈ (G t j).H then q t j else 0) +
    (if e ∈ inside g S then r t else s t)
  have hb (e) : ∑ t, B t e ≤ 1/6 := by
    by_cases h : e ∈ inside g S
    · simp only [B,if_pos h,sum_add_distrib]
      exact (add_le_add_left hr _).trans (hle e h)
    simp only [B,if_neg h,sum_add_distrib]
    exact (add_le_add_left hs _).trans (hre e h)
  choose Ω inst z x y H hz htot hmean hvalid hbudget using
    fun t => total_law (B := B t) (hroute t) (fun _ => le_rfl)
  letI : ∀ t, Fintype (Ω t) := inst
  refine ⟨Σ t, Ω t,inferInstance,fun w => z w.1 w.2,Sigma.fst,
    fun w => x w.1 w.2,fun w => y w.1 w.2,fun w => H w.1 w.2,
    fun w => hz w.1 w.2,?_,?_,fun w => hvalid w.1 w.2,?_⟩
  · rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun t _ => htot t).trans hsum
  · intro a c
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun t _ => hmean t (a t) (c t)
  intro e
  rw [Fintype.sum_sigma]
  exact (sum_le_sum fun t _ => hbudget t e).trans (hb e)

#print axioms pool_laws

/-- The two inequalities use sums over all boundary colorings.
The colorings, masses and local row distributions can all differ.
Only the aggregate initial repairs reduce the available budgets. -/
theorem pooled_budget {D : C → Row E} {col : C → Bool}
    {A : C → Finset E} {o : C → E}
    (hg : Quartic g) (hc : SixCuts g) (hinj : Set.InjOn (port g S) (border g S))
    (hu : u ∉ S) (hd : ∀ t, CleanSix g u S (D t))
    (ha : ∀ t, color (D t).x (col t) ∩ border g S = A t)
    (h4 : ∀ t, (A t).card = 4) (ho : ∀ t, o t ∈ A t)
    (hl : ∀ t i, Local g u S (F t i) ∧ Same g S (F t i) (D t))
    (hr : ∀ t j, Local g u Sᶜ (G t j) ∧ Same g S (G t j) (D t))
    (hp : ∀ t i, 0 ≤ p t i) (hq : ∀ t j, 0 ≤ q t j)
    (he : ∀ t, ∑ i, p t i = ∑ j, q t j)
    (hsum : ∑ t, ∑ i, p t i = 1)
    {R Z : ℝ}
    (hle : ∀ e ∈ inside g S, (∑ t, ∑ i, if e ∈ (F t i).H then p t i else 0) + R ≤ 1/6)
    (hre : ∀ e ∉ inside g S, (∑ t, ∑ j, if e ∈ (G t j).H then q t j else 0) + Z ≤ 1/6)
    {m : ℕ} (hm : 0 < m) (hwidth : m = 3 ∨
      ∀ t, ∀ W ⊆ S, (A t ∩ border g W).card = 2 → m ≤ (across g S W).card)
    {a d : C → ℝ}
    (hs : ∀ t k, (∑ i ∈ univ.filter
        (fun i => splitAt g u S (col t) (A t) (o t) (F t) i k), p t i) +
      (∑ j ∈ univ.filter
        (fun j => splitAt g u Sᶜ (col t) (A t) (o t) (G t) j k), q t j) ≤
        (∑ j, q t j) + d t)
    (hall : ∀ t, (∑ i ∈ univ.filter
        (fun i => splitTest (splitAt g u S (col t) (A t) (o t) (F t)) none i), p t i) +
      (∑ j ∈ univ.filter
        (fun j => banTest (splitAt g u Sᶜ (col t) (A t) (o t) (G t)) none j), q t j) ≤
        (∑ j, q t j) + 6 * a t)
    (hpos : ∀ t, 0 ≤ a t) (hz : 0 ≤ Z)
    (hmin : ∑ t, a t ≤ R) (hcost : ∑ t, max (d t) (m * a t) ≤ m*R + Z) :
    ∃ (Ω : Type) (_ : Fintype Ω) (z : Ω → ℝ) (l : Ω → C)
      (x : Ω → X) (y : Ω → Y) (H : Ω → Finset E),
      (∀ w, 0 ≤ z w) ∧ (∑ w, z w = 1) ∧
      (∀ a : C → X → ℝ, ∀ c : C → Y → ℝ,
        (∑ w, z w * (a (l w) (x w) + c (l w) (y w))) =
          ∑ t, mean (p t) (q t) (a t) (c t)) ∧
      (∀ w, (H w).card ≤ 1 ∧ H w ⊆ inside g S ∪ inside g (Sᶜ.erase u) ∧
        Valid g u ((glue g S (F (l w) (x w)) (G (l w) (y w))).addEdges (H w))) ∧
      ∀ e, (∑ w, if e ∈ (glue g S (F (l w) (x w)) (G (l w) (y w))).H ∪ H w
        then z w else 0) ≤ 1/6 := by
  obtain ⟨r,s,hfloor,hs',hd',hrsum,hssum,hr'⟩ :=
    divide_budget (m := (m : ℝ)) (by exact_mod_cast hm) hpos hz hmin hcost
  refine pool_laws hsum hle hre hrsum hssum ?_
  intro t
  refine atom_route hg hc hinj hu (hd t) (ha t) (h4 t) (ho t) (hl t) (hr t)
    (hp t) (hq t) (he t) (hr' t) (hs' t) (m := m) (hwidth.imp_right (fun h => h t)) ?_ ?_
  · intro k
    exact (hs t k).trans (add_le_add_left (hd' t) _)
  exact (hall t).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hfloor t) (by norm_num)) _)

#print axioms pooled_budget

end
end RailBridge.ShorePrice
