import RailLower
import RailHull
import RailPoint
import FactorOptimum
import ShortcutCost

/-!
# The lower metric for odd rails and sharpness for three rails

The rail metric gives the base point value `pathBase (p L)`. Each tour costs
one or more units above this value. The three-rail construction attains the bound. Thus no smaller shortcut factor can enter the tour hull.
-/

namespace RailMixture

open Finset FractionalCuts CutObjectives TSPRealTours TourHull
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem line_of_constant_chain (c : V → V → ℝ) (w : ℝ) :
    ∀ K : List V, K.Chain' (fun a b ↦ c a b = w) →
      line c K = ((K.length - 1 : ℕ) : ℝ) * w
  | [], _ => by simp [line]
  | [a], _ => by simp [line]
  | a :: b :: K, hchain => by
      have hab := (List.chain'_cons.mp hchain).1
      have htail := line_of_constant_chain c w (b :: K) (List.chain'_cons.mp hchain).2
      simp only [line, hab, htail, List.length_cons]
      push_cast
      ring

omit [Fintype V] [DecidableEq V] in
theorem pathBase_pos {I : Type} [Fintype I] [Nonempty I] (L : I → List V)
    (hL : ∀ i, 2 ≤ (L i).length) : 0 < pathBase (p L) := by
  unfold pathBase
  apply sum_pos
  · intro i _
    have hp : 0 < p L i := by unfold p; have := hL i; omega
    positivity
  · exact univ_nonempty

omit [Fintype V] [DecidableEq V] in
private theorem headD_eq_get_zero (r : V) (K : List V) (hK : 0 < K.length) :
    K.headD r = K.get ⟨0, hK⟩ := by
  cases K with
  | nil => simp at hK
  | cons a K => rfl

omit [Fintype V] [DecidableEq V] in
private theorem getLastD_eq_get_last (r : V) (K : List V) (hK : 0 < K.length) :
    K.getLast?.getD r = K.get ⟨K.length - 1, by omega⟩ := by
  have hne : K ≠ [] := List.ne_nil_of_length_pos hK
  rw [List.getLast?_eq_getLast_of_ne_nil hne]
  simp only [Option.getD_some, List.getLast_eq_getElem, List.get_eq_getElem]

omit [Fintype V] [DecidableEq V] in
private theorem metric_rail_value {I : Type} [Fintype I]
    (r : V) (L : I → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (A B : Equiv.Perm I) (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (c : V → V → ℝ)
    (hedge : ∀ i j (hj : j + 1 < (L i).length),
      c ((L i).get ⟨j, Nat.lt_of_succ_lt hj⟩) ((L i).get ⟨j + 1, hj⟩) =
        1 / (p L i : ℝ))
    (hhead : ∀ i j, i ≠ j →
      c ((L i).get ⟨0, by have := hL i; omega⟩)
          ((L j).get ⟨0, by have := hL j; omega⟩) =
        1 / (p L i : ℝ) + 1 / (p L j : ℝ))
    (hlast : ∀ i j, i ≠ j →
      c ((L i).get ⟨(L i).length - 1, by have := hL i; omega⟩)
          ((L j).get ⟨(L j).length - 1, by have := hL j; omega⟩) =
        1 / (p L i : ℝ) + 1 / (p L j : ℝ)) :
    cycleValue r c L A B = pathBase (p L) := by
  have hp (i : I) : 0 < p L i := by unfold p; have := hL i; omega
  have hchain (i : I) :
      (L i).Chain' (fun a b ↦ c a b = 1 / (p L i : ℝ)) := by
    rw [List.chain'_iff_get]
    intro j hj
    exact hedge i j (by omega)
  have hline (i : I) : line c (L i) = 1 := by
    rw [line_of_constant_chain c _ (L i) (hchain i)]
    change ((p L i : ℕ) : ℝ) * (1 / (p L i : ℝ)) = 1
    have hpR : (p L i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne'
    field_simp [hpR]
  have hH (i : I) : H r L i =
      (L i).get ⟨0, by have := hL i; omega⟩ := by
    unfold H
    exact headD_eq_get_zero r (L i) (by have := hL i; omega)
  have hD (i : I) : D r L i =
      (L i).get ⟨(L i).length - 1, by have := hL i; omega⟩ := by
    unfold D
    exact getLastD_eq_get_last r (L i) (by have := hL i; omega)
  have htop (i : I) : c (H r L i) (H r L (A i)) =
      1 / (p L i : ℝ) + 1 / (p L (A i) : ℝ) := by
    rw [hH i, hH (A i)]
    exact hhead i _ (hA i).symm
  have hbottom (i : I) : c (D r L i) (D r L (B i)) =
      1 / (p L i : ℝ) + 1 / (p L (B i) : ℝ) := by
    rw [hD i, hD (B i)]
    exact hlast i _ (hB i).symm
  have hfrac (i : I) : 2 / (p L i : ℝ) = 2 * (1 / (p L i : ℝ)) := by ring
  unfold cycleValue pathBase
  simp only [hline, htop, hbottom, hfrac, sum_add_distrib, ← mul_sum]
  rw [Equiv.sum_comp A (fun i => 1 / (p L i : ℝ)),
    Equiv.sum_comp B (fun i => 1 / (p L i : ℝ))]
  ring

/-- An odd number of unit paths gives a lower bound for all choices of cap cycles. -/
theorem exists_sharp_metric {I : Type} [Fintype I] [DecidableEq I]
    (r : V) (L : I → List V) (hodd : Odd (Fintype.card I)) (hI : 3 ≤ Fintype.card I)
    (hall : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v : V, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (A B : Equiv.Perm I) (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = cycleValue r c L A B) :
    ∃ c : V → V → ℝ,
      (∀ a, c a a = 0) ∧
      (∀ a b, a ≠ b → 0 < c a b) ∧
      (∀ a b, c a b = c b a) ∧
      (∀ a b d, c a d ≤ c a b + c b d) ∧
      IsLPOptimum c x ∧ objective c x = pathBase (p L) ∧
      ∀ {a : V} {l : List V}, IsTour a l →
        pathBase (p L) + 1 ≤ pathCost c a l a := by
  have hn : 3 ≤ Fintype.card V := (card_ge_rails L hall hdisj hcover hL).trans' (by omega)
  obtain ⟨c, hzero, hpos, hsymm, htri, hlp, htour, hedge, hhead, hlast⟩ :=
    exists_metric L hn hodd hI hall hdisj hcover hL
  have hb := (hvalue c hsymm).trans (metric_rail_value r L hL A B hA hB c hedge hhead hlast)
  refine ⟨c, hzero, hpos, hsymm, htri, ⟨hx, fun z hz ↦ hb.trans_le (hlp z hz)⟩, hb, ?_⟩
  intro a l ht
  linarith [htour ht]

/-- A paired mixture in the hull supplies a tour for each symmetric metric. -/
theorem metric_bound_of_mix
    (r : V) {x : V → V → ℝ}
    {T : V → V → V → ℝ} (hT : Paired x T)
    {s : ℝ} (hs : 0 ≤ s) (hmix : mix x T s ∈ convexHull ℝ (points r))
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (htri : ∀ a b d, c a d ≤ c a b + c b d) :
    ∃ l : List V, IsTour r l ∧ pathCost c r l r ≤ (1 + s) * objective c x := by
  obtain ⟨z, ⟨_, _, l, hl, hcost⟩, hle⟩ := minimum_of_mixture hmix c
  refine ⟨l, hl, ?_⟩
  rw [← hcost c hc]
  rw [objective_mix] at hle
  have h := shortcut_cost hT.1.nonneg hT.1.symm hT.2 c hc htri
  linarith only [hle, mul_le_mul_of_nonneg_left h hs]

private theorem hull_cost_lower
    (r : V) (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (B : ℝ) (htour : ∀ {a : V} {l : List V}, IsTour a l → B ≤ pathCost c a l a)
    {y : V → V → ℝ} (hy : y ∈ convexHull ℝ (points r)) :
    B ≤ objective c y := by
  obtain ⟨z, hz, hzy⟩ := minimum_of_mixture hy c
  obtain ⟨_, _, l, hl, hcost⟩ := hz
  have hlower := htour hl
  rw [← hcost c hc] at hlower
  exact hlower.trans hzy

/-- No smaller coefficient gives a mixture in the tour hull. -/
theorem smaller_factor_not_tour_hull {I : Type} [Fintype I] [Nonempty I]
    (r : V) (L : I → List V) (hL : ∀ i, 2 ≤ (L i).length)
    {x : V → V → ℝ}
    {T : V → V → V → ℝ} (hT : Paired x T)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hbase : objective c x = pathBase (p L))
    (htour : ∀ {a : V} {l : List V}, IsTour a l →
      pathBase (p L) + 1 ≤ pathCost c a l a)
    (hmix : mix x T (pathBase (p L))⁻¹ ∈ convexHull ℝ (points r))
    {t : ℝ} (ht : t < (pathBase (p L))⁻¹) :
    mix x T t ∉ convexHull ℝ (points r) := by
  let B := pathBase (p L)
  have hB : 0 < B := pathBase_pos L hL
  have hBinv : B⁻¹ * B = 1 := inv_mul_cancel₀ hB.ne'
  have hlower := hull_cost_lower r c hc (B + 1) htour hmix
  rw [objective_mix, hbase] at hlower
  change B + 1 ≤ (1 - B⁻¹) * B + B⁻¹ * objective c (joined T) at hlower
  have hupper := shortcut_cost hT.1.nonneg hT.1.symm hT.2 c hc htri
  have hjoin : objective c (joined T) = 2 * B := by
    rw [hbase] at hupper
    nlinarith
  intro htHull
  have hlowerT := hull_cost_lower r c hc (B + 1) htour htHull
  rw [objective_mix, hbase, hjoin] at hlowerT
  have htB : t * B < 1 := by
    change t < B⁻¹ at ht
    have := mul_lt_mul_of_pos_right ht hB
    rw [hBinv] at this
    exact this
  linarith

/-- One rail point, one balanced pairing, and one metric give the sharp factor. -/
theorem exists_sharp_rail
    (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v : V, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length) :
    ∃ x : V → V → ℝ, ∃ T : V → V → V → ℝ, ∃ c : V → V → ℝ,
      IsLPOptimum c x ∧
      (∀ d : V → V → ℝ, (∀ a b, d a b = d b a) → objective d x = railValue r d L) ∧
      Paired x T ∧
      (∀ S ∈ sides V, defect T S ≤ 0) ∧
      (∀ a, c a a = 0) ∧
      (∀ a b, a ≠ b → 0 < c a b) ∧
      (∀ a b, c a b = c b a) ∧
      (∀ a b d, c a d ≤ c a b + c b d) ∧
      objective c x = pathBase (p L) ∧
      (∀ {a : V} {l : List V}, IsTour a l →
        pathBase (p L) + 1 ≤ pathCost c a l a) ∧
      (∃ l, IsTour r l ∧ pathCost c r l r = pathBase (p L) + 1) ∧
      mix x T (pathBase (p L))⁻¹ ∈ convexHull ℝ (points r) ∧
      ∀ t : ℝ, t < (pathBase (p L))⁻¹ →
        mix x T t ∉ convexHull ℝ (points r) := by
  obtain ⟨x, hx, hvalue⟩ := exists_point r L hall hcover hL
  obtain ⟨c, hzero, hpos, hsymm, htri, hlp, hbase, htour⟩ :=
    exists_sharp_metric r L (by decide) (by decide) (three_rail_nodup hall)
      (fun _ _ hij => three_rails_disjoint hall hij) (three_cover hcover) hL
      (Equiv.addRight 1) (Equiv.addRight 1) (by decide) (by decide) hx
      (fun d hd => (hvalue d hd).trans (triangle_value r d hd L).symm)
  obtain ⟨T, hT, hbalanced, hmix⟩ :=
    exists_balanced_mix r L hall hcover hL hx hvalue
  have hp := pathBase_pos L hL
  obtain ⟨l, hl, hle⟩ := metric_bound_of_mix r hT (inv_nonneg.mpr hp.le) hmix c hsymm htri
  rw [hbase, add_mul, one_mul, inv_mul_cancel₀ hp.ne'] at hle
  refine ⟨x, T, c, hlp, hvalue, hT, hbalanced, hzero, hpos, hsymm, htri,
    hbase, htour, ⟨l, hl, le_antisymm hle (htour hl)⟩, hmix, ?_⟩
  intro t ht
  exact smaller_factor_not_tour_hull r L hL hT c hsymm htri hbase htour hmix ht

#print axioms exists_sharp_metric
#print axioms metric_bound_of_mix
#print axioms smaller_factor_not_tour_hull
#print axioms exists_sharp_rail

end
end RailMixture
