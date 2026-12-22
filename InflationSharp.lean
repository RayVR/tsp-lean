import RailSharp
import ColorTour
import InflatedParity
import SubdivisionPoint

/-!
# Sharpness of the connector budget on cubic inflations

Three disjoint paths with two endpoint triangles give a finite lower bound on
the budget constant `b`. Long paths of equal length give the lower bound `1 / 6` in the limit.
-/

namespace RailBridge

open Finset RailMixture FractionalCuts TSPRealTours

noncomputable section

/-- Send each port `(j, flag)` to `(j + 1, flag)` in each endpoint triangle. -/
def trianglePerm : Equiv.Perm (Fin 3 × Bool) :=
  Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl Bool)

theorem trianglePerm_ne (q : Fin 3 × Bool) : q.1 ≠ (trianglePerm q).1 := by
  revert q
  decide

theorem trianglePerm_cube (q : Fin 3 × Bool) :
    trianglePerm (trianglePerm (trianglePerm q)) = q := by
  revert q
  decide

theorem trianglePerm_three_cut (f : Fin 3 × Bool → Bool)
    (hf : ∀ q, f (trianglePerm q) = f q)
    (hnc : PathSubtour.Nonconstant f) :
    3 ≤ (univ.filter fun i : Fin 3 => f (i, false) ≠ f (i, true)).card := by
  have hconst (i : Fin 3) (flag : Bool) : f (i, flag) = f (0, flag) := by
    fin_cases i
    · rfl
    · exact hf (0, flag)
    · exact (hf (1, flag)).trans (hf (0, flag))
  have hdiff : f (0, false) ≠ f (0, true) := by
    intro heq
    obtain ⟨u, v, huv⟩ := hnc
    apply huv
    rw [hconst u.1 u.2, hconst v.1 v.2]
    cases u.2 <;> cases v.2 <;> simp [heq]
  have hfilt : (univ.filter fun i : Fin 3 => f (i, false) ≠ f (i, true)) = univ := by
    ext i
    simp [hconst i false, hconst i true, hdiff]
  rw [hfilt]
  decide

/-- The inflated graph point is equal to the three-rail value for symmetric costs. -/
theorem inflated_triangle_cost {V : Type} [Fintype V] [DecidableEq V]
    (r : V) (L : Fin 3 → List V) (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) :
    objective c (graphPoint 4 (inflated r L trianglePerm)) = railValue r c L := by
  rw [graphPoint_cost 4 (inflated r L trianglePerm) c hc, Fintype.sum_sum_type]
  simp only [inflated, Sum.elim_inl, Sum.elim_inr]
  have hport :
      (∑ j : Fin 3 × Bool,
        c (portCity r L j) (portCity r L (trianglePerm j))) =
      (∑ i : Fin 3, c (H r L i) (H r L (Equiv.addRight 1 i))) +
      (∑ i : Fin 3, c (D r L i) (D r L (Equiv.addRight 1 i))) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, portCity, trianglePerm, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply, id_eq, Bool.false_eq_true, ↓reduceIte,
      sum_add_distrib]
    ring
  have hrail :
      (∑ e : RailEdge L × Bool, c (railEnds L e.1).1 (railEnds L e.1).2) =
      2 * ∑ i : Fin 3, line c (L i) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← two_mul, ← mul_sum]
    have hsum := sum_railEdges L c univ
    simp only [mem_univ, ↓reduceIte] at hsum
    rw [hsum]
  rw [hport, hrail, ← triangle_value r c hc L, cycleValue]
  norm_num
  ring

/-- A complementary connector budget on three inflated rails obeys the finite lower bound. -/
theorem inflated_budget_lower {V : Type} [Fintype V] [DecidableEq V]
    (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v : V, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length)
    (b : ℝ)
    (hprice : ∀ w : (Fin 3 × Bool) ⊕ (RailEdge L × Bool) → ℝ, (∀ e, 0 ≤ w e) →
      ∃ s h : Finset ((Fin 3 × Bool) ⊕ (RailEdge L × Bool)),
        EvenState (inflated r L trianglePerm) s ∧
        Connected (inflated r L trianglePerm) (s ∪ h) ∧
        Connected (inflated r L trianglePerm) (sᶜ ∪ h) ∧
        (∑ e ∈ h, w e) ≤ ∑ e, b * w e) :
    1 ≤ 2 * b * pathBase (p L) := by
  haveI : Nonempty V := ⟨r⟩
  haveI : Nontrivial V := by
    have h0 : 2 ≤ (L 0).length := hL 0
    have hnd : (L 0).Nodup := three_rail_nodup hall 0
    refine ⟨⟨(L 0).get ⟨0, by omega⟩, (L 0).get ⟨1, by omega⟩, ?_⟩⟩
    intro heq
    have hidx := (List.nodup_iff_injective_get.mp hnd) heq
    simp at hidx
  obtain ⟨_, _, _, hc1, _, _⟩ := hprice (fun _ => 0) (fun _ => le_rfl)
  have hconn : Connected (inflated r L trianglePerm) univ :=
    connected_mono hc1 (subset_univ _)
  obtain ⟨I, _, pI, T, hp, hp1, hTe, hTc, hpb⟩ :=
    (complementary_price_iff (b := fun _ => b) hconn
      (inflated_even_all r L trianglePerm)).mp hprice
  obtain ⟨A, _, q, l, hq, hq1, hl, hmix⟩ :=
    color_partition_mixture r hconn hp hp1 (complementary_unique T hTc) hTe hpb
  obtain ⟨x, _, c, _, hval, _, _, hzero, hpos, hsymm, htri, hbase, htour, _, _, _⟩ :=
    RailMixture.exists_sharp_rail r L hall hcover hL
  have hnonneg : ∀ u v, 0 ≤ c u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      exact (hzero u).ge
    · exact (hpos u v huv).le
  have hupper := hmix c hsymm hzero hnonneg htri
  have hrhs :
      (∑ e, (1 + 2 * b) / (Fintype.card Bool : ℝ) *
        c (inflated r L trianglePerm e).1 (inflated r L trianglePerm e).2) =
      (1 + 2 * b) * pathBase (p L) := by
    calc
      (∑ e, (1 + 2 * b) / (Fintype.card Bool : ℝ) *
          c (inflated r L trianglePerm e).1 (inflated r L trianglePerm e).2)
        = (1 + 2 * b) * ((2 / (4 : ℝ)) *
            ∑ e, c (inflated r L trianglePerm e).1 (inflated r L trianglePerm e).2) := by
              rw [← mul_sum, Fintype.card_bool]
              push_cast
              ring
      _ = (1 + 2 * b) * objective c (graphPoint 4 (inflated r L trianglePerm)) := by
            rw [graphPoint_cost 4 (inflated r L trianglePerm) c hsymm]
            norm_num
      _ = (1 + 2 * b) * railValue r c L := by
            rw [inflated_triangle_cost r L c hsymm]
      _ = (1 + 2 * b) * pathBase (p L) := by
            rw [← hval c hsymm, hbase]
  have hlower : pathBase (p L) + 1 ≤ ∑ a, q a * pathCost c r (l a) r := by
    calc
      pathBase (p L) + 1 = ∑ a, q a * (pathBase (p L) + 1) := by
        rw [← sum_mul, hq1, one_mul]
      _ ≤ ∑ a, q a * pathCost c r (l a) r :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (htour (hl a)) (hq a)
  have hcomb : pathBase (p L) + 1 ≤ (1 + 2 * b) * pathBase (p L) :=
    hlower.trans (hupper.trans_eq hrhs)
  linarith

private theorem uniform_three_nodup (n : ℕ) :
    (Subdivision.rails (I := Fin 3) n 0 ++
      Subdivision.rails (I := Fin 3) n 1 ++
      Subdivision.rails (I := Fin 3) n 2).Nodup := by
  have h01 : (Subdivision.rails (I := Fin 3) n 0 ++
      Subdivision.rails (I := Fin 3) n 1).Nodup := by
    rw [List.nodup_append]
    exact ⟨Subdivision.rails_nodup n 0, Subdivision.rails_nodup n 1,
      Subdivision.rails_disjoint n (by decide : (0 : Fin 3) ≠ 1)⟩
  rw [List.nodup_append]
  refine ⟨h01, Subdivision.rails_nodup n 2, ?_⟩
  intro a ha hb
  rcases List.mem_append.mp ha with h0 | h1
  · exact Subdivision.rails_disjoint n (by decide : (0 : Fin 3) ≠ 2) h0 hb
  · exact Subdivision.rails_disjoint n (by decide : (1 : Fin 3) ≠ 2) h1 hb

private theorem uniform_three_cover (n : ℕ) (v : Subdivision.City (Fin 3) n) :
    v ∈ Subdivision.rails (I := Fin 3) n 0 ++
      Subdivision.rails (I := Fin 3) n 1 ++
      Subdivision.rails (I := Fin 3) n 2 := by
  obtain ⟨i, hi⟩ := Subdivision.rails_cover (I := Fin 3) n v
  fin_cases i <;> simp_all

private theorem uniform_three_pathBase (n : ℕ) :
    pathBase (p (Subdivision.rails (I := Fin 3) n)) = 3 * (1 + 2 / (n : ℝ)) := by
  unfold pathBase p
  simp only [Subdivision.rails_length, add_tsub_cancel_right, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- Three rails give half-integral optima with tour gaps that approach `4 / 3`. -/
theorem exists_rail_limit {ρ : ℝ} (hρ : ρ < 4 / 3) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
      3 ≤ Fintype.card V ∧
      ∃ (r : V) (x c : V → V → ℝ),
        IsLPOptimum c x ∧
        (∀ i j, ∃ k : ℕ, 2 * x i j = k) ∧
        (∀ a b, c a b = c b a) ∧
        (∀ a, c a a = 0) ∧
        (∀ a b d, c a d ≤ c a b + c b d) ∧
        ∀ z ∈ TourHull.points r, ρ * objective c x < objective c z := by
  have hgap : 0 < 4 / 3 - ρ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (3 * (4 / 3 - ρ)))
  let n : ℕ := m + 1
  have hn : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn : 2 / (3 * (4 / 3 - ρ)) < (n : ℝ) :=
    hm.trans_le (by exact_mod_cast Nat.le_succ m)
  have hden : 0 < 3 * (4 / 3 - ρ) := mul_pos (by norm_num) hgap
  have hmul : 2 < (n : ℝ) * (3 * (4 / 3 - ρ)) :=
    (div_lt_iff₀ hden).mp hmn
  have hdiv : 2 / (n : ℝ) < 3 * (4 / 3 - ρ) :=
    (div_lt_iff₀ hnR).mpr (by linarith)
  have hratio : ρ * (3 * (1 + 2 / (n : ℝ))) <
      3 * (1 + 2 / (n : ℝ)) + 1 := by
    have hq : 0 ≤ 2 / (n : ℝ) := div_nonneg (by norm_num) hnR.le
    have hprod : 0 ≤ (3 * (4 / 3 - ρ)) * (2 / (n : ℝ)) :=
      mul_nonneg hden.le hq
    nlinarith
  let V := Subdivision.City (Fin 3) n
  let r : V := (0, 0)
  let L : Fin 3 → List V := Subdivision.rails n
  have hL : ∀ i : Fin 3, 2 ≤ (L i).length := by
    intro i
    change 2 ≤ (Subdivision.rails (I := Fin 3) n i).length
    rw [Subdivision.rails_length]
    omega
  obtain ⟨x, T, c, hlp, hvalue, hT, hbalanced, hzero, hpos, hsymm, htri,
      hbase, htour, hattain, hmix, hsharp⟩ :=
    RailMixture.exists_sharp_rail r L (uniform_three_nodup n)
      (uniform_three_cover n) hL
  refine ⟨V, inferInstance, inferInstance, ?_, r, x, c, hlp, ?_, hsymm, hzero, htri, ?_⟩
  · dsimp [V]
    simp
  · intro i j
    let g := inflated r L trianglePerm
    have h₁ := hvalue (edgeInd i j) (edgeInd_symm i j)
    have h₂ := inflated_triangle_cost r L (edgeInd i j) (edgeInd_symm i j)
    rw [CutObjectives.objective_edge_value hlp.1.symm] at h₁
    rw [CutObjectives.objective_edge_value (graphPoint_symm 4 g)] at h₂
    rw [h₁, ← h₂]
    change ∃ k : ℕ, 2 * graphPoint 4 g i j = k
    refine ⟨∑ e, ((if i = (g e).1 ∧ j = (g e).2 then 1 else 0) +
      (if i = (g e).2 ∧ j = (g e).1 then 1 else 0)), ?_⟩
    simp only [graphPoint,edgeInd,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
    ring
  · intro z hz
    obtain ⟨_, _, l, hl, hcost⟩ := hz
    have hlower := htour hl
    have hratio' : ρ * objective c x < pathBase (p L) + 1 := by
      rw [hbase]
      rw [show pathBase (p L) = 3 * (1 + 2 / (n : ℝ)) by
        simpa [L, V] using uniform_three_pathBase n]
      exact hratio
    rw [← hcost c hsymm] at hlower
    exact hratio'.trans_le hlower

#print axioms exists_rail_limit

/-- A constant budget for all uniform three-rail inflations has a minimum of `1 / 6`. -/
theorem uniform_triangle_budget_ge_one_sixth (b : ℝ)
    (hb : ∀ n : ℕ, 1 ≤ n →
      ∀ w : (Fin 3 × Bool) ⊕ (RailEdge (Subdivision.rails (I := Fin 3) n) × Bool) → ℝ,
        (∀ e, 0 ≤ w e) →
        ∃ s h, EvenState (inflated ((0 : Fin 3), (0 : Fin (n + 1)))
            (Subdivision.rails n) trianglePerm) s ∧
          Connected (inflated ((0 : Fin 3), (0 : Fin (n + 1)))
            (Subdivision.rails n) trianglePerm) (s ∪ h) ∧
          Connected (inflated ((0 : Fin 3), (0 : Fin (n + 1)))
            (Subdivision.rails n) trianglePerm) (sᶜ ∪ h) ∧
          (∑ e ∈ h, w e) ≤ ∑ e, b * w e) :
    (1 : ℝ) / 6 ≤ b := by
  have hbound (n : ℕ) (hn : 1 ≤ n) : 1 ≤ 6 * b + 12 * b / (n : ℝ) := by
    have hL : ∀ i : Fin 3, 2 ≤ (Subdivision.rails (I := Fin 3) n i).length := by
      intro i
      rw [Subdivision.rails_length]
      omega
    have hfin := inflated_budget_lower ((0 : Fin 3), (0 : Fin (n + 1)))
      (Subdivision.rails (I := Fin 3) n)
      (uniform_three_nodup n) (uniform_three_cover n) hL b (hb n hn)
    rw [uniform_three_pathBase n] at hfin
    calc
      1 ≤ 2 * b * (3 * (1 + 2 / (n : ℝ))) := hfin
      _ = 6 * b + 12 * b / (n : ℝ) := by ring
  by_contra hlt
  push_neg at hlt
  have hgap : 0 < 1 - 6 * b := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (12 * b / (1 - 6 * b))
  let n : ℕ := m + 1
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn : 12 * b / (1 - 6 * b) < (n : ℝ) :=
    hm.trans_le (by exact_mod_cast Nat.le_succ m)
  have hmul : 12 * b < (n : ℝ) * (1 - 6 * b) := (div_lt_iff₀ hgap).mp hmn
  have hdiv : 12 * b / (n : ℝ) < 1 - 6 * b := (div_lt_iff₀ hnR).mpr (by linarith)
  have hbn := hbound n hn1
  linarith

/-- The budget constant for all cubic inflations has a lower bound of `1 / 6`. -/
theorem cubic_inflation_price_sharp (b : ℝ)
    (hb : ∀ {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      {R : Equiv.Perm (I × Bool)} {L : I → List V} (r : V),
      (∀ q, q.1 ≠ (R q).1) →
      (∀ q, R (R (R q)) = q) →
      (∀ f : I × Bool → Bool, (∀ q, f (R q) = f q) →
        PathSubtour.Nonconstant f →
        3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card) →
      (∀ i, 2 ≤ (L i).length) →
      (∀ v, ∃ i, v ∈ L i) →
      ∀ w : (I × Bool) ⊕ (RailEdge L × Bool) → ℝ, (∀ e, 0 ≤ w e) →
        ∃ s h, EvenState (inflated r L R) s ∧
          Connected (inflated r L R) (s ∪ h) ∧
          Connected (inflated r L R) (sᶜ ∪ h) ∧
          (∑ e ∈ h, w e) ≤ ∑ e, b * w e) :
    (1 : ℝ) / 6 ≤ b := by
  refine uniform_triangle_budget_ge_one_sixth b fun n hn w hw => ?_
  have hL : ∀ i : Fin 3, 2 ≤ (Subdivision.rails (I := Fin 3) n i).length := by
    intro i
    rw [Subdivision.rails_length]
    omega
  exact hb ((0 : Fin 3), (0 : Fin (n + 1))) trianglePerm_ne trianglePerm_cube
    trianglePerm_three_cut hL (Subdivision.rails_cover n) w hw

#print axioms inflated_triangle_cost
#print axioms inflated_budget_lower
#print axioms uniform_triangle_budget_ge_one_sixth
#print axioms cubic_inflation_price_sharp

end
end RailBridge
