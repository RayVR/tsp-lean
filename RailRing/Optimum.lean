import RailRing.Feasible

/-!
# A strict tour gap forces a unique slot pattern

The single laps have tour cost or more. Their maximum mass gives a lower bound on the cost
of the full point. If the point is optimal and there is a gap, no single lap can occur.
At an arbitrary point, each switch of a slot gives a bound on the gap for signed costs.
-/

namespace RailRing
open Finset FractionalCuts TSPRealTours RailBridge RailMixture
noncomputable section

variable {V : Type} {n : ℕ} [NeZero n] {w : Flow n} {f : Word n}
  {L : Fin n → List V} {c : V → V → ℝ} {z : ℝ}

/-- Give each arc in the slot matching half of the weight. -/
def half (f : Word n) : Flow n := fun i a b => pair f i a b / 2

theorem half_balanced (f : Word n) : Balanced (half f) 1 where
  nonneg := fun i a b => div_nonneg ((pair_balanced f).nonneg i a b) (by norm_num)
  slot := by intro i; simp only [half, ← sum_div, (pair_balanced f).slot]; norm_num
  state := by intro i a; simp only [half, ← sum_div, (pair_balanced f).state]

private theorem eq_half (hw : Balanced w 1) (hf : Twisted f)
    (hz : misses w f = 0) : w = half f := by
  have h0 (i : Fin n) (a : Bool) : w i a (!step f i a) = 0 := by
    have hn (j : Fin n) (b : Bool) := hw.nonneg j b (!step f j b)
    exact (sum_eq_zero_iff_of_nonneg (fun b _ => hn i b)).mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => sum_nonneg fun b _ => hn j b)).mp
        hz i (mem_univ i)) a (mem_univ a)
  funext i a b
  unfold half pair
  split
  next h => rw [← h, hf.on_arc hw h0]
  next h => rw [Bool.eq_not_of_ne (Ne.symm h), h0, zero_div]

private theorem cost_split (r : V) (L : Fin n → List V) (p : Weights n)
    (c : V → V → ℝ)
    (hp : ∀ i a b, rest w p i a b = (1 - ∑ v, p v) / 2 * pair f i a b) :
    value r L w c = (∑ u, p u * value r L (lap u) c) +
      (1 - ∑ v, p v) * value r L (half f) c := by
  have he (i : Fin n) (a b : Bool) :
      w i a b = load p i a b + (1 - ∑ v, p v) * half f i a b := by
    have h0 := hp i a b
    simp only [rest,Pi.sub_apply] at h0
    unfold half
    linarith
  rw [value_sum]
  unfold value
  simp only [he, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

variable [Fintype V] [DecidableEq V]

/-- The cost of the two-lap point bounds the gap at each real table.
The factor on that point is one minus the maximum mass of single laps. -/
theorem Rails.gap (h : Rails L) (r : V) (hw : Balanced w 1)
    (hs : ∀ a b, c a b = c b a)
    (ht : ∀ l, IsTour r l → z ≤ pathCost c r l r)
    (hlt : objective c (table r L w) < z) :
    ∃ f, Twisted f ∧ 0 ≤ misses w f ∧ misses w f < 1 ∧
      misses w f * z + (1 - misses w f) * objective c (table r L (half f)) ≤
        objective c (table r L w) := by
  obtain ⟨p,hp⟩ := maximum_exists (A := ⊤) hw isClosed_univ
  have htop : ∀ i a b, w i a b ∈ (⊤ : AddSubgroup ℝ) := fun _ _ _ => AddSubgroup.mem_top _
  have hmin (u : Word n) : z ≤ value r L (lap u) c := by
    obtain ⟨l,hl,he⟩ := h.tour r u
    exact (ht l hl).trans_eq (he c hs)
  have hbound (q : Weights n) (hq : ∀ u, 0 ≤ q u) :
      (∑ u, q u) * z ≤ ∑ u, q u * value r L (lap u) c := by
    rw [sum_mul]
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hmin u) (hq u)
  have hmass : ∑ u, p u < 1 := by
    rcases (hp.mass_le hw).eq_or_lt with he|hl
    · have hc (g : Word n) (hg : Twisted g) : 1 ≤ misses w g :=
        he ▸ hp.misses_le hg
      obtain ⟨q,hq,_,hq1,hqw⟩ := (full_iff hw isClosed_univ htop).mpr hc
      have hbs := hbound q hq
      rw [hq1, one_mul, ← value_load r L q hq1, hqw] at hbs
      rw [table_objective _ _ _ hs] at hlt
      exact (not_le.mpr hlt hbs).elim
    exact hl
  obtain ⟨g,hg,he,_,hr⟩ := hp.remainder hw htop hmass
  refine ⟨g,hg,he.symm ▸ sum_nonneg (fun u _ => hp.nonneg u), he.symm ▸ hmass,?_⟩
  rw [he, table_objective _ _ _ hs, table_objective _ _ _ hs, cost_split r L p c hr]
  exact add_le_add (hbound p hp.nonneg) le_rfl

theorem Rails.optimum (h : Rails L) (r : V) (hw : Balanced w 1)
    (hs : ∀ a b, c a b = c b a) (hx : IsLPOptimum c (table r L w))
    (ht : ∀ l, IsTour r l → z ≤ pathCost c r l r)
    (hlt : objective c (table r L w) < z) :
    ∃ f, Twisted f ∧ w = half f := by
  obtain ⟨g,hg,h0,h1,hb⟩ := h.gap r hw hs ht hlt
  have ho := hx.2 _ (h.feasible r (half_balanced g))
  refine ⟨g,hg,eq_half hw hg (le_antisymm (le_of_not_gt ?_) h0)⟩
  intro hpos
  linarith [mul_lt_mul_of_pos_left hlt hpos, mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr h1.le)]

/-- Cost change when the two other edges replace the slot matching. -/
def switchCost (d : Flow n) (f : Word n) (i : Fin n) : ℝ :=
  (∑ a, d i a (!step f i a)) - ∑ a, d i a (step f i a)

omit [Fintype V] [DecidableEq V] in
private theorem two_laps (r : V) (L : Fin n → List V) (c : V → V → ℝ)
    (hf : Twisted f) (i : Fin n) :
    ∃ u v, value r L (lap u) c + value r L (lap v) c =
      2 * value r L (half f) c + switchCost (arcCost r L c) f i := by
  obtain ⟨u,hu,hi,hj⟩ := hf.change i false
  let v : Word n := fun j => !(u j)
  let d := arcCost r L c
  let t (j : Fin n) := ∑ a, d j a (step f j a)
  let cost (b : Word n) (j : Fin n) := d j (b j) (b (j+1))
  have he : ∑ j, (cost u j + cost v j - t j) = switchCost d f i := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [cost, t, v, switchCost, Fintype.sum_bool, hi, hu, step, add_comm]
    · intro j _ hne
      simp only [cost,v,t,← hj j hne, Fintype.sum_bool]
      cases u j <;> simp [step, add_comm]
  rw [sum_sub_distrib, sum_add_distrib] at he
  have hval (j : Fin n) :
      (∑ a, ∑ b, half f j a b * d j a b) = (1 / 2:ℝ) * t j := by
    simp [t, half, pair, ite_div, ite_mul, mul_add]
  have hsum : value r L (half f) c =
      (∑ j, line c (L j)) + (1 / 2:ℝ) * ∑ j, t j := by
    unfold value
    rw [mul_sum]
    exact congrArg _ (sum_congr rfl fun j _ => hval j)
  refine ⟨u,v,?_⟩
  rw [hsum, value_lap, value_lap]
  unfold cost d at he
  linarith

/-- At a strict gap, each slot has a cheaper matching in the same two-lap pattern.
Each price difference controls the full gap. -/
theorem Rails.switch_bound (h : Rails L) (r : V) (hw : Balanced w 1)
    (hs : ∀ a b, c a b = c b a)
    (ht : ∀ l, IsTour r l → z ≤ pathCost c r l r)
    (hlt : objective c (table r L w) < z) :
    ∃ f, Twisted f ∧ misses w f < 1 ∧ ∀ i,
      2 * (z - objective c (table r L w)) ≤
        (1 - misses w f) * switchCost (arcCost r L c) f i := by
  obtain ⟨g,hg,_,h1,hb⟩ := h.gap r hw hs ht hlt
  rw [table_objective _ _ _ hs] at hb
  have hm (u : Word n) : z ≤ value r L (lap u) c := by
    obtain ⟨l,hl,he⟩ := h.tour r u
    exact (ht l hl).trans_eq (he c hs)
  refine ⟨g,hg,h1,?_⟩
  intro i
  obtain ⟨u,v,he⟩ := two_laps r L c hg i
  have haux := add_le_add (hm u) (hm v)
  rw [he] at haux
  linarith [mul_le_mul_of_nonneg_left haux (sub_nonneg.mpr h1.le)]

#print axioms Rails.gap
#print axioms Rails.optimum
#print axioms Rails.switch_bound

end
end RailRing
