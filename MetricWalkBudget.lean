import IntegralLoads
import ParityCharacter
import WalkBudgetTours
import WalkExact

/-!
# Walks of equal weight for a rational subtour point

Give each ordered pair its own price. The two directions share a price in the
metric objective. Their integer multiplicities add on the undirected edge.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem symm_cut (m : V × V → ℕ) (g : V → Bool) :
    railCut (fun u v => m (u,v) + m (v,u)) g =
      ∑ e, m e * (if g e.1 ≠ g e.2 then 1 else 0) := by
  unfold railCut
  simp_rw [sum_add_distrib]
  rw [sum_comm (s := univ.filter fun u => g u = true)
      (t := univ.filter fun v => g v = false) (f := fun u v => m (v,u)),
    Fintype.sum_prod_type]
  simp only [sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rcases Bool.eq_false_or_eq_true (g u) with hu | hu <;>
    simp only [hu, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, add_zero,
      zero_add] <;> apply sum_congr rfl <;> intro v _ <;>
    rcases Bool.eq_false_or_eq_true (g v) with hv | hv <;> simp [hv]

private theorem state_cut (s F : Finset (V × V)) (he : EvenState id s)
    (hc : Connected id (s ∪ F)) (g : V → Bool) (hg : PathSubtour.Nonconstant g) :
    let m := fun e => (if e ∈ s then 1 else 0) + 2 * (if e ∈ F then 1 else 0 : ℕ)
    let t := railCut (fun u v => m (u,v) + m (v,u)) g
    2 ≤ t ∧ Even t := by
  intro m t
  have hpos : 0 < t := by
    by_contra! h
    unfold t at h
    rw [symm_cut] at h
    obtain ⟨u,v,huv⟩ := hg
    apply huv
    apply hc g _ u v
    intro e he'
    have hzero := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      (Nat.eq_zero_of_le_zero h) e (mem_univ _)
    by_contra hne
    rcases mem_union.mp he' with hmem | hmem <;> simp [m, hmem] at hzero <;>
      exact hne hzero
  have hp : Even t := by
    unfold t
    rw [symm_cut]
    let z := fun u => if g u then (1 : ZMod 2) else 0
    have hc' (e : V × V) :
        ((if g e.1 ≠ g e.2 then 1 else 0 : ℕ) : ZMod 2) = z e.1 + z e.2 := by
      unfold z
      cases h : g e.1 <;> cases h' : g e.2 <;> decide
    apply ZMod.eq_zero_iff_even.mp
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp only [m, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      htwo, zero_mul, add_zero, hc', Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ite_mul, one_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
    exact he z
  refine ⟨?_, hp⟩
  rw [Nat.even_iff] at hp
  omega

/-- A rational bound for all metrics gives one list of walks for all edge prices. -/
theorem walk_packing_of_metric (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    {d : ℕ} (hd : 0 < d) (hden : ∀ u v, ∃ m : ℕ, (d : ℝ) * x u v = m)
    (a t : ℕ) (htpos : 0 < t)
    (ht : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 2 * (a : ℝ) / t * objective c x) :
    ∃ q : ℕ, 0 < q ∧ WalkPacking x (t * (d * q)) (2 * (a : ℝ) * (d * q)) := by
  classical
  choose m hm using hden
  let b := fun e : V × V => a * m e.1 e.2
  have heq (e : V × V) : (b e : ℝ) / ((t * d : ℕ) : ℝ) = (a : ℝ) / t * x e.1 e.2 := by
    simp only [b, Nat.cast_mul, ← hm]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have ht' : (0 : ℝ) < t := by exact_mod_cast htpos
    field_simp
    ring
  have hall : Connected (id : V × V → V × V) univ := fun g hg u v => hg (u,v) (mem_univ _)
  have ht' : TourBudget id r (fun e => (a : ℝ) / t * x e.1 e.2) := by
    intro c hc hz hn htri
    have hobj : 2 * (a : ℝ) / t * objective c x =
        ∑ e : V × V, (a : ℝ) / t * x e.1 e.2 * c (id e).1 (id e).2 := by
      rw [objective, Fintype.sum_prod_type, ← mul_assoc, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by simp only [id]; ring
    rw [← hobj]
    exact ht c hc hz hn htri
  let A := {a : Finset (V × V) × Finset (V × V) //
    EvenState id a.1 ∧ Connected id (a.1 ∪ a.2)}
  let M := fun (a : A) e => (if e ∈ a.val.1 then (1 : ℕ) else 0) +
    2 * (if e ∈ a.val.2 then 1 else 0)
  have hc (w : V × V → ℝ) (hw : ∀ e, 0 ≤ w e) :
      ∃ a, (∑ e, (M a e : ℝ) * w e) ≤ ∑ e, (b e : ℝ) / ((t*d : ℕ) : ℝ) * w e := by
    obtain ⟨s,F,hs,hF,hc⟩ := priced_parity r hall
      (fun e : V × V => mul_nonneg (by positivity : (0:ℝ) ≤ (a : ℝ) / t) (hx.nonneg e.1 e.2)) ht' w hw
    refine ⟨⟨(s,F),hs,hF⟩, ?_⟩
    simp_rw [heq]
    simpa only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, add_mul, mul_assoc, ite_mul, one_mul,
      zero_mul, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum] using hc
  obtain ⟨q,hq,hf⟩ := uniform_load (t * d) (by positivity) M b hc
  rw [Nat.mul_assoc] at hf
  obtain ⟨f,hf⟩ := hf
  refine ⟨q,hq,fun j u v => M (f j) (u,v) + M (f j) (v,u), ?_, ?_, ?_⟩
  · exact fun _ _ _ => Nat.add_comm _ _
  · exact fun j => state_cut _ _ (f j).property.1 (f j).property.2
  intro u v
  rw [sum_add_distrib]
  refine (Nat.cast_le (α := ℝ) |>.mpr (Nat.add_le_add (hf (u,v)) (hf (v,u)))).trans ?_
  simp only [b, Nat.cast_add, Nat.cast_mul, ← hm, hx.symm v u]
  exact le_of_eq (by ring)

#print axioms walk_packing_of_metric

/-- With rational entries, a metric guarantee gives a common denominator for the walks. -/
theorem walk_budget_of_metric (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    {d : ℕ} (hd : 0 < d) (hden : ∀ u v, ∃ m : ℕ, (d : ℝ) * x u v = m)
    (ht : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x) :
    ∃ q : ℕ, 0 < q ∧ WalkBudget x (d * q) := by
  obtain ⟨q,hq,hw⟩ := walk_packing_of_metric r hx hd hden 2 3 (by decide) (by norm_num; exact ht)
  refine ⟨q,hq,?_⟩
  unfold WalkBudget
  push_cast
  norm_num at hw
  exact hw

theorem WalkBudget.metric (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} {k : ℕ} (hk : 0 < k) (h : WalkBudget x k)
    (c : V → V → ℝ) (hc : ∀ u v, c u v = c v u) (hz : ∀ u, c u u = 0)
    (ht : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x := by
  obtain ⟨l,hl,hw,hs,hb⟩ := h.equalTours hn r hk
  obtain ⟨j, _, hmin⟩ := exists_min_image univ (fun i => pathCost c r (l i) r)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨l j,hl j,?_⟩
  calc
    _ = ∑ _i : Fin (3 * k), 1 / (3 * (k:ℝ)) * pathCost c r (l j) r := by
      rw [← sum_mul, hs, one_mul]
    _ ≤ ∑ i, 1 / (3 * (k:ℝ)) * pathCost c r (l i) r :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (hw i)
    _ ≤ _ := hb c hc hz ht

/-- The variable multiplier permits an exact edge decomposition.
The members are connected even multigraphs on the support. -/
theorem metric_iff_exact_walks (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} (hx : SubtourFeasible x) {d : ℕ} (hd : 0 < d)
    (hden : ∀ u v, ∃ m : ℕ, (d : ℝ) * x u v = m) :
    (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x) ↔
    ∃ q : ℕ, 0 < q ∧ ∃ f : Fin (3 * (d * q)) → V → V → ℕ,
      (∀ j u v, f j u v = f j v u) ∧
      (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)) ∧
      ∀ u v, ((∑ j, f j u v : ℕ) : ℝ) = 4 * ↑(d * q) * x u v := by
  have he (q : ℕ) (hq : 0 < q) :=
    walk_budget_iff_exact (Nat.mul_pos hd hq) hx (by
      intro u v
      obtain ⟨m,hm⟩ := hden u v
      refine ⟨4 * q * m, ?_⟩
      push_cast
      rw [← hm]
      ring)
  constructor
  · intro h
    obtain ⟨q,hq,hw⟩ := walk_budget_of_metric r hx hd hden h
    exact ⟨q,hq,(he q hq).mp hw⟩
  rintro ⟨q,hq,h⟩ c hc hz _ ht
  exact ((he q hq).mpr h).metric hn r (Nat.mul_pos hd hq) c hc hz ht

#print axioms metric_iff_exact_walks

end RailBridge.Subdivision
