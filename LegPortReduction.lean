import PortFloor
import PortCompression
import PortLift

/-!
# General port reduction for tight legs

Each leg `W i` has two or more vertices and tight suffix cuts for a subtour point `x`.
The map `legPort` sends `⟨i, ⊥⟩` to `(i, false)` and all other vertices in `W i` to `(i, true)`.
The weight `portWeight legPort x` is symmetric, nonnegative, and zero in each block, and each row sum is `1`.

This file uses `port_floor_metric`, `port_compression`, and `RailBridge.port_lift` to give block floors `m` and a port cost `D`.
The port objective plus the sum of block floors is not more than the LP objective.
The sum of block floors is not more than the sum of internal block objectives.
Each even, connected table of port edges with positive weight gives a metric tour on `Σ i, W i`.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

/-- Give the port `(v.1, decide (v.2 ≠ ⊥))` of a vertex `v` in `Σ i, W i`. -/
def legPort {I : Type*} {W : I → Type*} [∀ i, Bot (W i)] [∀ i, DecidableEq (W i)]
    (v : Σ i, W i) : I × Bool :=
  (v.1, decide (v.2 ≠ ⊥))

/-- The exterior weight of a city is its contribution to its port. -/
lemma externalMass_legPort_eq_exterior {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, Bot (W i)] [∀ i, DecidableEq (W i)]
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (i : I) (w : W i) :
    externalMass legPort x ⟨i, w⟩ = exterior x (Sigma.mk i) w := by
  unfold externalMass externalWeight exterior
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_image,
    legPort]
  constructor
  · rintro hne ⟨t, ht⟩
    exact hne (congrArg Sigma.fst ht)
  · intro hnot heq
    cases q with
    | mk j v =>
      dsimp only at heq
      subst heq
      exact hnot ⟨v, rfl⟩

private lemma objective_split_blocks {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, Bot (W i)] [∀ i, DecidableEq (W i)]
    (c x : (Σ i, W i) → (Σ i, W i) → ℝ) :
    (∑ u : Σ i, W i, ∑ v : Σ i, W i, externalWeight legPort x u v * c u v / 2) +
      (∑ i : I, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩) =
      FractionalCuts.objective c x := by
  have hext :
      (∑ u : Σ i, W i, ∑ v : Σ i, W i, externalWeight legPort x u v * c u v / 2) =
        (1 / 2 : ℝ) * ∑ u : Σ i, W i, ∑ v : Σ i, W i,
          if u.1 = v.1 then 0 else c u v * x u v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold externalWeight legPort
    split_ifs <;> ring
  have hint :
      (∑ i : I, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩) =
        (1 / 2 : ℝ) * ∑ u : Σ i, W i, ∑ v : Σ i, W i,
          if u.1 = v.1 then c u v * x u v else 0 := by
    rw [← Finset.mul_sum]
    congr 1
    symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hext, hint, ← mul_add, ← Finset.sum_add_distrib]
  unfold FractionalCuts.objective
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

private lemma sigma_mk_cast {I : Type*} {W : I → Type*} (a : Σ i, W i) {j : I} (h : a.1 = j) :
    (⟨j, h ▸ a.2⟩ : Σ i, W i) = a := by
  cases a
  cases h
  rfl

/-- Give port weights, block floors `m`, and a port cost `D` for legs with tight suffix cuts.
Each port has row sum `1`, and `portWeight legPort x` is symmetric, nonnegative, and zero in each block.
The port objective plus the sum of block floors is not more than the LP objective.
The sum of block floors is not more than the sum of internal block objectives.
Each even, connected table of port edges with positive weight gives a metric tour on `Σ i, W i`. -/
theorem leg_port_reduction {I : Type} [Fintype I] [DecidableEq I]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
    [∀ i, OrderBot (W i)] [∀ i, Nontrivial (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    (∀ p : I × Bool, ∑ q : I × Bool, portWeight legPort x p q = 1) ∧
    (∀ p q : I × Bool, portWeight legPort x p q = portWeight legPort x q p) ∧
    (∀ p q : I × Bool, 0 ≤ portWeight legPort x p q) ∧
    (∀ p q : I × Bool, p.1 = q.1 → portWeight legPort x p q = 0) ∧
    ∃ (m : I → ℝ) (D : (I × Bool) → (I × Bool) → ℝ),
      (∀ i : I, 0 ≤ m i) ∧
      (∀ p q : I × Bool, 0 ≤ D p q) ∧
      (∀ p q : I × Bool, D p q = D q p) ∧
      (∀ p q : I × Bool, p.1 = q.1 → D p q = 0) ∧
      FractionalCuts.objective D (portWeight legPort x) + ∑ i : I, m i ≤
        FractionalCuts.objective c x ∧
      (∑ i : I, m i) ≤
        ∑ i : I, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩ ∧
      ∀ {E : Type} [Fintype E] (r : Σ i, W i) (g : E → (I × Bool) × (I × Bool)),
        (∀ f : I → ZMod 2, (∑ e : E, (f (g e).1.1 + f (g e).2.1)) = 0) →
        (∀ f : I → Bool, (∀ e : E, f (g e).1.1 = f (g e).2.1) → ∀ i j : I, f i = f j) →
        (∀ e : E, 0 < portWeight legPort x (g e).1 (g e).2) →
        ∃ l, TSPRealTours.IsTour r l ∧
          TSPRealTours.pathCost c r l r ≤
            (∑ e : E, (D (g e).1 (g e).2 + portFloor m (g e).1 + portFloor m (g e).2)) +
            ∑ i : I,
              if ∀ e : E, (g e).1 ≠ (i, true) ∧ (g e).2 ≠ (i, true)
              then 2 * m i
              else 0 := by
  have hleg := fun i : I =>
    port_floor_metric hx (Sigma.mk i) (fun _ _ h => by cases h; rfl) (ht i) hc h0 htri
  have hbot : ∀ i : I, exterior x (Sigma.mk i) ⊥ = 1 := fun i => (hleg i).1
  have hrest : ∀ i : I, (∑ w ∈ Finset.univ.erase (⊥ : W i), exterior x (Sigma.mk i) w) = 1 :=
    fun i => (hleg i).2.1
  choose dLeg m paths floor hm_nonneg hd_bot hd_sum hfloor_conn hfloor_cost hpath
    using fun i => (hleg i).2.2
  have hunit (p : I × Bool) :
      ∑ u ∈ univ.filter (fun u => legPort u = p), externalMass legPort x u = 1 := by
    rcases p with ⟨i, _ | _⟩
    · have hfilt : univ.filter (fun u : Σ k, W k => legPort u = (i, false)) = {⟨i, ⊥⟩} := by
        ext ⟨j, w⟩
        simp only [mem_filter, mem_univ, true_and, mem_singleton, legPort, Prod.mk.injEq,
          decide_eq_false_iff_not, not_not, Sigma.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, HEq.rfl⟩
        · rintro ⟨rfl, hw⟩
          exact ⟨rfl, eq_of_heq hw⟩
      rw [hfilt, sum_singleton, externalMass_legPort_eq_exterior, hbot i]
    · have hfilt :
          univ.filter (fun u : Σ k, W k => legPort u = (i, true)) =
            (univ.erase (⊥ : W i)).image (Sigma.mk i) := by
        ext ⟨j, w⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, legPort, Prod.mk.injEq,
          decide_eq_true_eq]
        constructor
        · rintro ⟨rfl, hw⟩
          exact ⟨w, ⟨hw, trivial⟩, rfl⟩
        · rintro ⟨t, ⟨htne, _⟩, hEq⟩
          cases hEq
          exact ⟨rfl, htne⟩
      rw [hfilt, sum_image (fun _ _ _ _ h => by cases h; rfl)]
      simpa [externalMass_legPort_eq_exterior] using hrest i
  have hb_rows (p : I × Bool) : ∑ q : I × Bool, portWeight legPort x p q = 1 := by
    rw [portWeight_sum_right, hunit p]
  have hpos_ext {u v : Σ i, W i} (hne : u.1 ≠ v.1) (huv : 0 < x u v) :
      0 < exterior x (Sigma.mk u.1) u.2 := by
    rw [← externalMass_legPort_eq_exterior]
    have hle : externalWeight legPort x u v ≤ externalMass legPort x u :=
      Finset.single_le_sum (f := fun q => externalWeight legPort x u q)
        (fun q _ => by
          dsimp only [externalWeight]
          split_ifs
          · exact le_rfl
          · exact hx.nonneg u q)
        (mem_univ v)
    have hval : externalWeight legPort x u v = x u v := by
      unfold externalWeight
      exact if_neg hne
    linarith
  let d : (Σ i, W i) → ℝ := fun a => dLeg a.1 a.2
  have hc_nonneg : ∀ u v, 0 ≤ c u v := fun u v => by linarith [h0 u, hc v u, htri u v u]
  have hd : ∀ u v : Σ i, W i,
      (legPort u).1 ≠ (legPort v).1 → 0 < x u v → portFloor m (legPort u) ≤ d u := by
    intro u v hne huv
    have hext : 0 < exterior x (Sigma.mk u.1) u.2 := hpos_ext hne huv
    by_cases hw : u.2 = ⊥
    · simp [portFloor, legPort, hw, d, hd_bot u.1]
    · simpa [portFloor, legPort, hw, d] using (hpath u.1 u.2 hext).2.2.2 hw
  obtain ⟨D, hD_symm, hD_nonneg, hD_same, hD_witness, hD_obj⟩ :=
    port_compression legPort hx.symm hx.nonneg hunit hc hc_nonneg m d hd
  have hobj_eq :
      FractionalCuts.objective D (portWeight legPort x) =
        ∑ p : I × Bool, ∑ q : I × Bool, portWeight legPort x p q * D p q / 2 := by
    unfold FractionalCuts.objective
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hd_total :
      (∑ u : Σ i, W i, externalMass legPort x u * d u) ≤
        ∑ i : I, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩ := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [d, externalMass_legPort_eq_exterior] using hd_sum i
  have hobj :
      FractionalCuts.objective D (portWeight legPort x) + ∑ i : I, m i ≤
        FractionalCuts.objective c x := by
    rw [hobj_eq, ← objective_split_blocks c x]
    linarith
  have hm_internal :
      (∑ i : I, m i) ≤
        ∑ i : I, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩ := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hext_nonneg (w : W i) : 0 ≤ exterior x (Sigma.mk i) w :=
      Finset.sum_nonneg fun _ _ => hx.nonneg _ _
    have hmi_le : m i ≤ ∑ w : W i, exterior x (Sigma.mk i) w * dLeg i w := by
      calc
        m i = (∑ w ∈ Finset.univ.erase (⊥ : W i), exterior x (Sigma.mk i) w) * m i := by
          rw [hrest i, one_mul]
        _ = ∑ w ∈ Finset.univ.erase (⊥ : W i), exterior x (Sigma.mk i) w * m i := by
          rw [Finset.sum_mul]
        _ ≤ ∑ w ∈ Finset.univ.erase (⊥ : W i), exterior x (Sigma.mk i) w * dLeg i w := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hne : w ≠ ⊥ := (Finset.mem_erase.mp hw).1
          by_cases hpos : 0 < exterior x (Sigma.mk i) w
          · exact mul_le_mul_of_nonneg_left ((hpath i w hpos).2.2.2 hne) (le_of_lt hpos)
          · have hzero : exterior x (Sigma.mk i) w = 0 :=
              le_antisymm (not_lt.mp hpos) (hext_nonneg w)
            simp [hzero]
        _ = ∑ w : W i, exterior x (Sigma.mk i) w * dLeg i w := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun w : W i => exterior x (Sigma.mk i) w * dLeg i w) (Finset.mem_univ (⊥ : W i)),
            hd_bot i, mul_zero, zero_add]
    exact hmi_le.trans (hd_sum i)
  refine ⟨hb_rows, portWeight_symm legPort hx.symm, portWeight_nonneg legPort hx.nonneg,
    fun _ _ h => portWeight_same_block legPort x h,
    m, D, hm_nonneg, hD_nonneg, hD_symm, hD_same, hobj, hm_internal, ?_⟩
  intro E _ r g hEven hConn hpos
  haveI : Nontrivial (Σ i, W i) := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne (W r.1)
    exact ⟨⟨⟨r.1, a⟩, ⟨r.1, b⟩, fun h => hab (eq_of_heq (Sigma.mk.inj h).2)⟩⟩
  choose u v hu hv hxu hDe using fun e : E => hD_witness (g e).1 (g e).2 (hpos e)
  have hu1 (e : E) : (u e).1 = (g e).1.1 := congrArg Prod.fst (hu e)
  have hv1 (e : E) : (v e).1 = (g e).2.1 := congrArg Prod.fst (hv e)
  let U : ∀ e : E, W (g e).1.1 := fun e => hu1 e ▸ (u e).2
  let V : ∀ e : E, W (g e).2.1 := fun e => hv1 e ▸ (v e).2
  have hUeq (e : E) : (⟨(g e).1.1, U e⟩ : Σ i, W i) = u e := sigma_mk_cast (u e) (hu1 e)
  have hVeq (e : E) : (⟨(g e).2.1, V e⟩ : Σ i, W i) = v e := sigma_mk_cast (v e) (hv1 e)
  have hne (e : E) : (u e).1 ≠ (v e).1 := by
    rw [hu1 e, hv1 e]
    intro h
    have hzero := portWeight_same_block legPort x h
    linarith [hpos e]
  have hUext (e : E) : 0 < exterior x (Sigma.mk (g e).1.1) (U e) := by
    rw [← externalMass_legPort_eq_exterior, hUeq e, externalMass_legPort_eq_exterior]
    exact hpos_ext (hne e) (hxu e)
  have hVext (e : E) : 0 < exterior x (Sigma.mk (g e).2.1) (V e) := by
    rw [← externalMass_legPort_eq_exterior, hVeq e, externalMass_legPort_eq_exterior]
    exact hpos_ext (Ne.symm (hne e)) (by rw [hx.symm]; exact hxu e)
  have hU_ne (e : E) (htrue : (g e).1.2 = true) : U e ≠ ⊥ := by
    have hport : legPort ⟨(g e).1.1, U e⟩ = (g e).1 := by rw [hUeq e]; exact hu e
    exact of_decide_eq_true ((congrArg Prod.snd hport).trans htrue)
  have hV_ne (e : E) (htrue : (g e).2.2 = true) : V e ≠ ⊥ := by
    have hport : legPort ⟨(g e).2.1, V e⟩ = (g e).2 := by rw [hVeq e]; exact hv e
    exact of_decide_eq_true ((congrArg Prod.snd hport).trans htrue)
  let p₁ : ∀ e : E, W (g e).1.1 → W (g e).1.1 × W (g e).1.1 := fun e => paths (g e).1.1 (U e)
  let p₂ : ∀ e : E, W (g e).2.1 → W (g e).2.1 × W (g e).2.1 := fun e => paths (g e).2.1 (V e)
  obtain ⟨l, hl, hcost⟩ := RailBridge.port_lift c hc h0 htri dLeg m r g U V p₁ p₂ floor
    hEven hConn
    (fun e => (hpath (g e).1.1 (U e) (hUext e)).1)
    (fun e => (hpath (g e).2.1 (V e) (hVext e)).1)
    (fun e htrue => (hpath (g e).1.1 (U e) (hUext e)).2.1 (hU_ne e htrue))
    (fun e htrue => (hpath (g e).2.1 (V e) (hVext e)).2.1 (hV_ne e htrue))
    hfloor_conn
    (fun e => (hpath (g e).1.1 (U e) (hUext e)).2.2.1)
    (fun e => (hpath (g e).2.1 (V e) (hVext e)).2.2.1)
    hfloor_cost
  refine ⟨l, hl, hcost.trans_eq ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have hd1 : dLeg (g e).1.1 (U e) = d (u e) := by
    change d ⟨(g e).1.1, U e⟩ = d (u e)
    rw [hUeq e]
  have hd2 : dLeg (g e).2.1 (V e) = d (v e) := by
    change d ⟨(g e).2.1, V e⟩ = d (v e)
    rw [hVeq e]
  rw [hUeq e, hVeq e, hd1, hd2]
  linarith [hDe e]

#print axioms legPort
#print axioms leg_port_reduction

end

end TightChain
