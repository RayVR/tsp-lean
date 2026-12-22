import RailRing.Face
import RailRing.Tables
import DirectedProjection
import TourSeparator

/-!
# Contraction to two ends on each rail

Keep the first city of each rail. Use its last end for all its other cities.
Each metric on the smaller ring then charges one step on each rail.
Projection of a tour gives a walk of the same cost and permits shortcuts.
-/

namespace RailRing
open Finset PrismBarrier FractionalCuts RailMixture TSPRealTours TourHull
noncomputable section

variable {V : Type} {n : ℕ} [NeZero n] {w : Flow n} {L : Fin n → List V}

/-- The table after contraction of each rail to one edge. -/
def short (w : Flow n) (s t : City n) : ℝ :=
  if s.1 = t.1 then (if s.2 = t.2 then 0 else 1)
  else if s.1 + 1 = t.1 then w s.1 s.2 (!t.2)
  else if t.1 + 1 = s.1 then w t.1 t.2 (!s.2) else 0

theorem short_ring (w : Flow n) : OnRing (short w) where
  unit := by simp [short]
  near i j a b h0 h1 h2 := by simp [short,h0,h1,h2]

theorem short_flow (hn : 3 ≤ n) (w : Flow n) : transition (short w) = w := by
  funext i a b
  simp [transition, short, (add_one_ne_self hn i).symm]

private theorem short_symm (hn : 3 ≤ n) (w : Flow n) (s t : City n) :
    short w s t = short w t s := by
  have h (i j : Fin n) (he : i+1 = j) : j+1 ≠ i := by
    intro hj
    exact add_one_ne_sub_one hn i (he.trans (eq_sub_of_add_eq hj))
  by_cases h0 : s.1 = t.1
  · simp [short,h0,eq_comm (a := s.2)]
  by_cases h1 : s.1+1 = t.1
  · simp only [short, if_neg h0, if_neg (Ne.symm h0), if_pos h1, if_neg (h _ _ h1)]
  by_cases h2 : t.1+1 = s.1 <;> simp only
    [short, if_neg h0, if_neg (Ne.symm h0), if_neg h1, h2, if_true, if_false]

private theorem short_degree (hn : 3 ≤ n) (hw : Balanced w 1) (s : City n) :
    ∑ t, short w s t = 2 := by
  rcases s with ⟨i,a⟩
  rw [Fintype.sum_prod_type, fin_sum_three_neighbors hn i
    (fun j => ∑ b, short w (i,a) (j,b))]
  · have he : (∑ b, short w (i,a) (i,b)) = 1 := by
      cases a <;> simp [short,Fintype.sum_bool]
    have hs : (∑ b, short w (i,a) (i+1,b)) = ∑ b, w i a b := by
      simp only [short, if_neg (add_one_ne_self hn i).symm, if_true]
      simp [Fintype.sum_bool, add_comm]
    have hp : (∑ b, short w (i,a) (i-1,b)) = ∑ b, w i (!a) b := by
      simpa only [short, if_neg (sub_one_ne_self hn i).symm, if_neg (add_one_ne_sub_one hn i),
        sub_add_cancel, if_true] using hw.state (i-1) (!a)
    rw [he,hs,hp,add_assoc]
    have hh : (∑ b, w i a b) + (∑ b, w i (!a) b) = 1 := by
      cases a <;> simpa [Fintype.sum_bool, add_comm] using hw.slot i
    rw [hh]
    norm_num
  · intro j h0 h1 h2
    exact sum_eq_zero fun b _ => (short_ring w).near i j a b h0 h1 h2

variable [DecidableEq V]

def collapse (r : V) (L : Fin n → List V) (x : V) : City n :=
  (component L x, decide (x ≠ H r L (component L x)))

theorem Rails.collapse_port (h : Rails L) (r : V) (i : Fin n) (a : Bool) :
    collapse r L (port r L i a) = (i,a) := by
  unfold collapse
  rw [component_eq h.disjoint (h.port_mem r i a)]
  cases a <;> simp [port,(H_ne_D r L h.simple h.length i).symm]

theorem Rails.onto (h : Rails L) (r : V) : Function.Surjective (collapse r L) := by
  rintro ⟨i,a⟩
  exact ⟨_, h.collapse_port r i a⟩

private theorem collapse_line (h : Rails L) (r : V) {c : City n → City n → ℝ}
    (hd : ∀ i, c i i = 0) (i : Fin n) :
    line (fun s t => c (collapse r L s) (collapse r L t)) (L i) = c (i,false) (i,true) := by
  have hlen := h.length i
  have hno := h.simple i
  cases he : L i with
  | nil => simp [he] at hlen
  | cons a l =>
    cases l with
    | nil => simp [he] at hlen
    | cons b t =>
      rw [he] at hno
      have ha : collapse r L a = (i,false) := by
        simpa [port,H,he] using h.collapse_port r i false
      have hb (x : V) (hx : x ∈ b :: t) : collapse r L x = (i,true) := by
        have hx' : x ∈ L i := he.symm ▸ List.mem_cons_of_mem a hx
        have hne : x ≠ a := fun hh => (List.nodup_cons.mp hno).1 (hh ▸ hx)
        simp [collapse, component_eq h.disjoint hx',H,he,hne]
      rw [line,ha,hb b List.mem_cons_self,
        line_of_constant c hd _ (i,true) _ hb, add_zero]

variable [Fintype V]

theorem Rails.collapsed_cost (h : Rails L) (r : V) (w : Flow n)
    {c : City n → City n → ℝ} (hs : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0) :
    objective (fun u v => c (collapse r L u) (collapse r L v)) (table r L w) =
      objective c (short w) := by
  rw [table_objective _ _ _ (fun a b => hs _ _), ring_objective h.size
    (short_symm h.size w) (by simp [short]) (short_ring w).near hs, short_flow h.size]
  simp only [value, arcCost, collapse_line h r hd, h.collapse_port, (short_ring w).unit, one_mul]
  rw [add_comm]

/-- An exact tour mixture gives a tour mixture on the short ring. -/
theorem Rails.short_hull (h : Rails L) (r : V) (hw : Balanced w 1)
    (hx : table r L w ∈ convexHull ℝ (points r)) :
    short w ∈ convexHull ℝ (points (collapse r L r)) := by
  have hn : 3 ≤ Fintype.card (City n) := by
    have := h.size
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  apply (tour_hull_iff_integer_metrics hn _ (short_symm h.size w)
    (by simp [short]) (short_degree h.size hw) 0).mpr
  intro c hd hs ht _
  let d : City n → City n → ℝ := fun s t => c s t
  have hcs : ∀ a b, d a b = d b a := fun a b => by simp [d, hs a b]
  have hcd : ∀ a, d a a = 0 := by simp [d,hd]
  have hct : ∀ a b e, d a e ≤ d a b + d b e := by
    intro a b e
    unfold d
    exact_mod_cast ht a b e
  obtain ⟨l,hl,hle⟩ := tour_at_most_average hx
    (fun s t => d (collapse r L s) (collapse r L t)) (fun s t => hcs _ _)
  obtain ⟨q,hq,hcost⟩ := DirectedProjection.exists_shortcut_tour _ (h.onto r) d hct hl
  exact ⟨q,hq,hcost.trans (hle.trans_eq (h.collapsed_cost r w hcs hcd))⟩

/-- The parity inequalities in the slots characterize membership in the tour hull.
The test is independent of the length of each rail. -/
theorem Rails.hull_iff (h : Rails L) (r : V) (hw : Balanced w 1) :
    table r L w ∈ convexHull ℝ (points r) ↔ ∀ f, Twisted f → 1 ≤ misses w f := by
  constructor
  · intro hx f hf
    have hh := hull_misses h.size (h.short_hull r hw hx) (short_ring w) f hf
    rwa [short_flow h.size] at hh
  · intro hmiss
    obtain ⟨p,hp,_,hs,he⟩ := (full_iff (A := ⊤) hw isClosed_univ
      (fun _ _ _ => AddSubgroup.mem_top _)).mpr hmiss
    rw [← he]
    exact h.hull_of_load r hp hs

/-- The same test applies directly to a subtour table on pairs of cities. -/
theorem OnRing.hull_iff {x : City n → City n → ℝ} (hr : OnRing x) (hn : 3 ≤ n)
    (r : City n) (hx : SubtourFeasible x) :
    x ∈ convexHull ℝ (points r) ↔ ∀ f, Twisted f → 1 ≤ misses (transition x) f := by
  let J (i : Fin n) : List (City n) := [(i,false), (i,true)]
  have hJ : Rails J := by
    refine ⟨hn,by simp [J],by simp [J],?_,?_⟩
    · intro i j he
      rw [List.disjoint_left]
      rintro ⟨k,a⟩ hu hv
      simp [J] at hu hv
      rcases hu with ⟨h,_⟩|⟨h,_⟩ <;> rcases hv with ⟨h',_⟩|⟨h',_⟩ <;>
        exact he (h.symm.trans h')
    · rintro ⟨i,a⟩
      exact ⟨i,by cases a <;> simp [J]⟩
  have heq : table r J (transition x) = x := by
    funext s t
    have hc := edgeInd_symm s t
    rw [← CutObjectives.objective_edge_value (table_symm r J (transition x)) s t,
      ← CutObjectives.objective_edge_value hx.symm s t,
      table_objective _ _ _ hc, ring_objective hn hx.symm hx.diag_zero hr.near hc]
    have hport (i : Fin n) (a : Bool) : port r J i a = (i,a) := by
      cases a <;> simp [port, J, H, D]
    simp only [value, arcCost, hport, hr.unit, one_mul]
    simp [J, line, add_comm]
  simpa only [heq] using hJ.hull_iff r (hr.balanced hn hx)

#print axioms Rails.short_hull
#print axioms Rails.hull_iff
#print axioms OnRing.hull_iff

end
end RailRing
