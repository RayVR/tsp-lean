import GirthTours.Charges
import GirthTours.Tours

/-!
# The common budget in the presence of short cycles

A factor can use each charged endpoint of a specified edge
only if the edge belongs to that factor. Sum first over
factors and then over the vertices with high paid degree.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

variable {R P X : Finset E} {b m t : ℕ}

theorem sparse_rank [Nonempty V]
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) m) (hmd : m + b ≤ d+2)
    (hw : ∀ A : Finset V, m ≤ A.card → m ≤ Aᶜ.card → 2*t ≤ (border g A).card)
    (hall : Connected g univ) {Y : Fin d → Finset E}
    (hu : ∀ e, ∃! i, e ∈ Y i) (hY : ∀ i, Two g (Y i))
    (hd' : 2 ≤ d) (ht : 0 < t) (hcst : L * ((d-1) * d + t * b) ≤ t * d) (P : Finset E) :
    L * (∑ i, repairRank g (Y i) P) ≤ P.card := by
  let B := ∑ i, ∑ v ∈ (univ.filter fun v => d ≤ (P ∩ border g {v}).card), (Y i ∩ (R ∩ border g {v})).card
  let a := ∑ i, repairRank g (Y i) P
  have hs := sum_le_sum (s := univ) fun i _ =>
    sparse_row hl hd hb hg hmd hw hall (hY i) P
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,missing hu hd'] at hs
  change 2*t * a ≤ 2 * ((d-1)*P.card) + t * B at hs
  have he : d * B ≤ b * (2 * P.card) := summed_endpoints hu hl hb P
  apply Nat.le_of_mul_le_mul_left (c := 2*t*d) _ (by positivity)
  change 2*t*d * (L*a) ≤ _
  calc
    _ = L*d * (2*t * a) := by ring
    _ ≤ L*d * (2 * ((d-1)*P.card) + t * B) := Nat.mul_le_mul_left _ hs
    _ = 2 * ((d-1)*d) * (L*P.card) + L*t * (d * B) := by ring
    _ ≤ 2 * ((d-1)*d) * (L*P.card) + L*t * (b * (2*P.card)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _
    _ = 2 * (L * ((d-1) * d + t * b)) * P.card := by ring
    _ ≤ 2 * (t * d) * P.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcst)
    _ = _ := by ring

#print axioms sparse_rank

open TSPRealTours FractionalCuts

variable [Nontrivial V]

theorem sparse_tours
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) m) (hm : 3 ≤ m) (hbd : b ≤ d)
    (ht : 2*t + 2*m + m*b ≤ 2*d*m) (hr : 2*r < m)
    (hk : K * (2*t) ≤ (d-b) ^ r + 2 * (∑ j ∈ range r, (d-b) ^ j))
    (hx : Layers.Expands g K)
    (hmd : m + b ≤ d+2) (hd' : 2 ≤ d) (ht' : 0 < t) (hL : 0 < L)
    (hcst : L * ((d-1) * d + t * b) ≤ t * d)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f)
    (o : V) :
    SubtourFeasible (graphPoint (2*d) g) ∧
    ∃ a : Fin L × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((L : ℝ) * d) ≤
        (1 + 2 / (L : ℝ)) * objective c (graphPoint (2*d) g) := by
  have hw := sparse_exits hl hd hb hg hm hbd ht hr hk hx
  obtain ⟨k,hk'⟩ := Join.factor_partition (h := d) (by omega) hl
    (by simpa only [two_mul] using hd) (by simpa only [two_mul] using hc)
  let Y (i) := univ.filter fun e => k e = i
  have hu (e) : ∃! i, e ∈ Y i :=
    ⟨k e,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun _ he => (mem_filter.mp he).2.symm⟩
  have hY (i) : Two g (Y i) := hk' i
  have hall := connected_of_four_cuts (h := g) (fun f hf => le_trans (by omega) (hc f hf))
  obtain ⟨a,ha,ha'⟩ := lists hu hY hall o L (fun _ => 1) (by
    intro P
    simpa using sparse_rank hl hd hb hg hmd hw hall hu hY hd' ht' hcst P)
  refine ⟨graphPoint_feasible _ (by omega) g hl hd hc,a,ha,?_⟩
  intro c cs cz cn ct
  have h := ha' c cs cz cn ct
  rw [← mul_sum] at h
  rw [graphPoint_cost _ _ _ cs,div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  push_cast
  field_simp
  ring

#print axioms sparse_tours

end
end RailBridge.GirthTours
