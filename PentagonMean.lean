import PentagonCycles
import PentagonPorts

/-!
# Mean bound for five tight chains on `K₅`

Five ordered blocks divide the vertex set `Σ i : Fin 5, W i` with tight suffix cuts.
The edge weights are half-integral, and each pair of different blocks has total mass `1 / 2`.
By `pentagon_ports`, each pair of blocks has one positive port edge and each block has two `false` neighbors.
In the 12 cycles of `pentagon`, each block has no `true` incidence in two cycles.
The sum of the 12 cycle bounds is `12` times the port objective plus `16` times the sum of block floors.

One cycle gives a tour that costs at most the LP objective plus one third of the internal cost.
-/

namespace TightChain

open Finset
open scoped BigOperators

/-- Give the symmetric edge charge with zero diagonal for a pair of blocks. -/
def pentagonEdgeCharge (d : Fin 5 → Fin 5 → Bool) (m : Fin 5 → ℝ)
    (D : (Fin 5 × Bool) → (Fin 5 × Bool) → ℝ) (i j : Fin 5) : ℝ :=
  if i = j then 0
  else D (i, d i j) (j, d j i) + portFloor m (i, d i j) + portFloor m (j, d j i)

private lemma true_neighbor_card (d : Fin 5 → Fin 5 → Bool) (i : Fin 5)
    (hfalse : (Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = false)).card = 2) :
    (Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = true)).card = 2 := by
  let sFalse := Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = false)
  let sTrue := Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = true)
  have hdisj : Disjoint sFalse sTrue := by
    refine Finset.disjoint_filter.mpr fun j _ h1 h2 => ?_
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2
  have hunion : sFalse ∪ sTrue = Finset.univ.erase i := by
    ext j
    simp only [sFalse, sTrue, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩)
      · exact ⟨hne.symm, trivial⟩
      · exact ⟨hne.symm, trivial⟩
    · rintro ⟨hne, _⟩
      cases d i j
      · exact Or.inl ⟨hne.symm, rfl⟩
      · exact Or.inr ⟨hne.symm, rfl⟩
  have hcard : sFalse.card + sTrue.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  change sFalse.card = 2 at hfalse
  change sTrue.card = 2
  omega

/-- Show that two cycles in `pentagon` have no incidence on port `true` at block `i`. -/
theorem pentagon_no_true_count (d : Fin 5 → Fin 5 → Bool) (i : Fin 5)
    (hfalse : (Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = false)).card = 2) :
    (Finset.univ.filter (fun k : Fin 12 =>
      ∀ t : Fin 5, (pentagonEdge d k t).1 ≠ (i, true) ∧ (pentagonEdge d k t).2 ≠ (i, true))).card = 2 := by
  obtain ⟨j, l, hjl, hset⟩ := Finset.card_eq_two.mp hfalse
  have hmem (u : Fin 5) : (i ≠ u ∧ d i u = false) ↔ u = j ∨ u = l := by
    have h := Finset.ext_iff.mp hset u
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using h
  have hij : i ≠ j := ((hmem j).mpr (Or.inl rfl)).1
  have hil : i ≠ l := ((hmem l).mpr (Or.inr rfl)).1
  have hfilt :
      Finset.univ.filter (fun k : Fin 12 =>
        ∀ t : Fin 5, (pentagonEdge d k t).1 ≠ (i, true) ∧ (pentagonEdge d k t).2 ≠ (i, true)) =
      Finset.univ.filter (fun k : Fin 12 =>
        ∀ t : Fin 5,
          (pentagon k t = i → pentagon k (t + 1) = j ∨ pentagon k (t + 1) = l) ∧
          (pentagon k (t + 1) = i → pentagon k t = j ∨ pentagon k t = l)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun t => ?_
    have hne : pentagon k t ≠ pentagon k (t + 1) := pentagon_ne_succ k t
    dsimp only [pentagonEdge]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · intro hti
        have hfalse1 : d i (pentagon k (t + 1)) = false := by
          cases hd : d i (pentagon k (t + 1))
          · rfl
          · exfalso
            apply h1
            rw [hti, hd]
        exact (hmem (pentagon k (t + 1))).mp ⟨hti ▸ hne, hfalse1⟩
      · intro ht1i
        have hfalse2 : d i (pentagon k t) = false := by
          cases hd : d i (pentagon k t)
          · rfl
          · exfalso
            apply h2
            rw [ht1i, hd]
        exact (hmem (pentagon k t)).mp ⟨ht1i ▸ hne.symm, hfalse2⟩
    · rintro ⟨h1, h2⟩
      constructor
      · intro heq
        have hti : pentagon k t = i := congrArg Prod.fst heq
        have hdt : d (pentagon k t) (pentagon k (t + 1)) = true := congrArg Prod.snd heq
        rw [hti] at hdt
        have hdf : d i (pentagon k (t + 1)) = false := ((hmem _).mpr (h1 hti)).2
        rw [hdf] at hdt
        exact Bool.false_ne_true hdt
      · intro heq
        have ht1i : pentagon k (t + 1) = i := congrArg Prod.fst heq
        have hdt : d (pentagon k (t + 1)) (pentagon k t) = true := congrArg Prod.snd heq
        rw [ht1i] at hdt
        have hdf : d i (pentagon k t) = false := ((hmem _).mpr (h2 ht1i)).2
        rw [hdf] at hdt
        exact Bool.false_ne_true hdt
  rw [hfilt]
  exact pentagon_pair_count i j l hij hil hjl

private lemma sum_D_eq_four_mul_objective (d : Fin 5 → Fin 5 → Bool)
    (D : (Fin 5 × Bool) → (Fin 5 × Bool) → ℝ)
    (w : (Fin 5 × Bool) → (Fin 5 × Bool) → ℝ)
    (hw : ∀ i j a b, w (i, a) (j, b) = if i ≠ j ∧ d i j = a ∧ d j i = b then (1 / 2 : ℝ) else 0) :
    (∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else D (i, d i j) (j, d j i)) =
      4 * FractionalCuts.objective D w := by
  unfold FractionalCuts.objective
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner (i : Fin 5) :
      (∑ a : Bool, ∑ j : Fin 5, ∑ b : Bool, D (i, a) (j, b) * w (i, a) (j, b)) =
        ∑ j : Fin 5, if i = j then 0 else D (i, d i j) (j, d j i) * (1 / 2 : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [hw i j]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte, Fintype.sum_bool]
      cases d i j <;> cases d j i <;> simp
  simp_rw [hinner]
  have hfactor :
      (∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else D (i, d i j) (j, d j i) * (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) * ∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else D (i, d i j) (j, d j i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hfactor]
  ring

private lemma sum_portFloor_eq_two_mul (d : Fin 5 → Fin 5 → Bool) (m : Fin 5 → ℝ)
    (hfalse : ∀ i : Fin 5, (Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = false)).card = 2) :
    (∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else portFloor m (i, d i j)) =
      2 * ∑ i : Fin 5, m i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm (j : Fin 5) :
      (if i = j then 0 else portFloor m (i, d i j)) =
        if i ≠ j ∧ d i j = true then m i else 0 := by
    by_cases hij : i = j
    · simp [hij]
    · unfold portFloor
      cases hd : d i j <;> simp [hij, hd]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, true_neighbor_card d i (hfalse i)]
  norm_num

/-- Give the sum of edge charges with the two port floors for all 12 cycles. -/
theorem pentagon_edge_charge_sum (d : Fin 5 → Fin 5 → Bool) (m : Fin 5 → ℝ)
    (D : (Fin 5 × Bool) → (Fin 5 × Bool) → ℝ)
    (w : (Fin 5 × Bool) → (Fin 5 × Bool) → ℝ)
    (hD_symm : ∀ p q, D p q = D q p)
    (hw : ∀ i j a b, w (i, a) (j, b) = if i ≠ j ∧ d i j = a ∧ d j i = b then (1 / 2 : ℝ) else 0)
    (hfalse : ∀ i : Fin 5, (Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = false)).card = 2) :
    (∑ k : Fin 12, ∑ t : Fin 5,
      (D (pentagonEdge d k t).1 (pentagonEdge d k t).2 +
        portFloor m (pentagonEdge d k t).1 +
        portFloor m (pentagonEdge d k t).2)) =
      12 * FractionalCuts.objective D w + 12 * ∑ i : Fin 5, m i := by
  have hC_symm : ∀ i j : Fin 5, pentagonEdgeCharge d m D i j = pentagonEdgeCharge d m D j i := by
    intro i j
    unfold pentagonEdgeCharge
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [hD_symm]
      ring
  have hC_diag : ∀ i : Fin 5, pentagonEdgeCharge d m D i i = 0 := fun i => by
    simp [pentagonEdgeCharge]
  have hmatch :
      (∑ k : Fin 12, ∑ t : Fin 5,
        (D (pentagonEdge d k t).1 (pentagonEdge d k t).2 +
          portFloor m (pentagonEdge d k t).1 +
          portFloor m (pentagonEdge d k t).2)) =
        ∑ k : Fin 12, ∑ t : Fin 5,
          pentagonEdgeCharge d m D (pentagon k t) (pentagon k (t + 1)) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
    unfold pentagonEdgeCharge pentagonEdge
    simp [pentagon_ne_succ k t]
  rw [hmatch, pentagon_sum (pentagonEdgeCharge d m D) hC_symm hC_diag]
  have hsplit :
      (∑ i : Fin 5, ∑ j : Fin 5, pentagonEdgeCharge d m D i j) =
        (∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else D (i, d i j) (j, d j i)) +
        (∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else portFloor m (i, d i j)) +
        (∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else portFloor m (j, d j i)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold pentagonEdgeCharge
    split_ifs <;> ring
  have hswap :
      (∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else portFloor m (j, d j i)) =
        ∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else portFloor m (i, d i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [hsplit, hswap, sum_D_eq_four_mul_objective d D w hw, sum_portFloor_eq_two_mul d m hfalse]
  ring

/-- Give the sum of all 12 cycle bounds with the floor penalties. -/
theorem pentagon_cycle_bound_sum (d : Fin 5 → Fin 5 → Bool) (m : Fin 5 → ℝ)
    (D : (Fin 5 × Bool) → (Fin 5 × Bool) → ℝ)
    (w : (Fin 5 × Bool) → (Fin 5 × Bool) → ℝ)
    (hD_symm : ∀ p q, D p q = D q p)
    (hw : ∀ i j a b, w (i, a) (j, b) = if i ≠ j ∧ d i j = a ∧ d j i = b then (1 / 2 : ℝ) else 0)
    (hfalse : ∀ i : Fin 5, (Finset.univ.filter (fun j : Fin 5 => i ≠ j ∧ d i j = false)).card = 2) :
    (∑ k : Fin 12,
      ((∑ t : Fin 5,
        (D (pentagonEdge d k t).1 (pentagonEdge d k t).2 +
          portFloor m (pentagonEdge d k t).1 +
          portFloor m (pentagonEdge d k t).2)) +
        ∑ i : Fin 5,
          if ∀ t : Fin 5, (pentagonEdge d k t).1 ≠ (i, true) ∧ (pentagonEdge d k t).2 ≠ (i, true)
          then 2 * m i
          else 0)) =
      12 * FractionalCuts.objective D w + 16 * ∑ i : Fin 5, m i := by
  rw [Finset.sum_add_distrib, pentagon_edge_charge_sum d m D w hD_symm hw hfalse]
  have hpen :
      (∑ k : Fin 12, ∑ i : Fin 5,
        if ∀ t : Fin 5, (pentagonEdge d k t).1 ≠ (i, true) ∧ (pentagonEdge d k t).2 ≠ (i, true)
        then 2 * m i
        else 0) = 4 * ∑ i : Fin 5, m i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pentagon_no_true_count d i (hfalse i)]
    norm_num
    ring
  rw [hpen]
  ring

/-- Give a metric tour for five tight chains on `K₅`.
The tour cost is not more than the LP objective plus `1 / 3` of the internal block cost. -/
theorem pentagon_chains_four_thirds
    {W : Fin 5 → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
    [∀ i, OrderBot (W i)] [∀ i, Nontrivial (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hmass : ∀ i j : Fin 5, i ≠ j → (∑ u : W i, ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩) = 1 / 2)
    (r : Σ i, W i)
    {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        FractionalCuts.objective c x +
          (1 / 3 : ℝ) * ∑ i : Fin 5, (1 / 2 : ℝ) *
            ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩ := by
  obtain ⟨hrow, _, _, _, m, D, _, _, hD_symm, _, hobj, hm_internal, htour⟩ :=
    leg_port_reduction hx ht hc h0 htri
  obtain ⟨d, hd_weight, hd_false⟩ := pentagon_ports hx.nonneg hx.symm hhalf hmass hrow
  have hpos (k : Fin 12) (t : Fin 5) :
      0 < portWeight legPort x (pentagonEdge d k t).1 (pentagonEdge d k t).2 := by
    dsimp only [pentagonEdge]
    rw [hd_weight]
    simp only [pentagon_ne_succ k t, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    norm_num
  choose l hl_tour hl_cost using fun k : Fin 12 =>
    htour r (pentagonEdge d k) (pentagonEdge_even d k) (pentagonEdge_connected d k) (hpos k)
  let internal : ℝ :=
    ∑ i : Fin 5, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩
  have hsum_le :
      (∑ k : Fin 12, TSPRealTours.pathCost c r (l k) r) ≤
        12 * FractionalCuts.objective c x + 4 * internal := by
    have h1 :
        (∑ k : Fin 12, TSPRealTours.pathCost c r (l k) r) ≤
          12 * FractionalCuts.objective D (portWeight legPort x) + 16 * ∑ i : Fin 5, m i := by
      calc
        (∑ k : Fin 12, TSPRealTours.pathCost c r (l k) r)
          ≤ ∑ k : Fin 12,
              ((∑ t : Fin 5,
                (D (pentagonEdge d k t).1 (pentagonEdge d k t).2 +
                  portFloor m (pentagonEdge d k t).1 +
                  portFloor m (pentagonEdge d k t).2)) +
                ∑ i : Fin 5,
                  if ∀ t : Fin 5,
                    (pentagonEdge d k t).1 ≠ (i, true) ∧ (pentagonEdge d k t).2 ≠ (i, true)
                  then 2 * m i
                  else 0) :=
            Finset.sum_le_sum fun k _ =>
              (hl_cost k).trans_eq (by
                congr 1
                refine Finset.sum_congr rfl fun i _ => ?_
                split_ifs <;> rfl)
        _ = 12 * FractionalCuts.objective D (portWeight legPort x) + 16 * ∑ i : Fin 5, m i :=
            pentagon_cycle_bound_sum d m D (portWeight legPort x) hD_symm hd_weight hd_false
    linarith
  refine Classical.byContradiction fun hnone => ?_
  have hgt : ∀ k ∈ (Finset.univ : Finset (Fin 12)),
      FractionalCuts.objective c x + (1 / 3 : ℝ) * internal <
        TSPRealTours.pathCost c r (l k) r :=
    fun k _ => lt_of_not_ge fun hle => hnone ⟨l k, hl_tour k, hle⟩
  have hsum_gt :
      (∑ _k ∈ (Finset.univ : Finset (Fin 12)),
        (FractionalCuts.objective c x + (1 / 3 : ℝ) * internal)) <
        ∑ k ∈ (Finset.univ : Finset (Fin 12)), TSPRealTours.pathCost c r (l k) r :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hgt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
  norm_num at hsum_gt
  linarith

#print axioms pentagon_no_true_count
#print axioms pentagon_edge_charge_sum
#print axioms pentagon_cycle_bound_sum
#print axioms pentagon_chains_four_thirds

end TightChain
