import Petersen
import RankObstruction

/-!
# Petersen tour obstruction

Each tour on the ten vertices of the Petersen graph has an arc that is not an edge.
-/

namespace Petersen
open TSPRealTours SelectedCutTours

/-- Test for a simple path from `u` to `z` with `n` new internal vertices. -/
private def canExtend (z u : City) (used : List City) : ℕ → Bool
  | 0 => adj u z
  | n + 1 => (neighbors u).any fun v => !used.contains v && canExtend z v (v :: used) n

/-- A simple path of Petersen edges gives `canExtend z u used l.length = true`. -/
private theorem canExtend_of_path {z u : City} {used l : List City}
    (hnd : l.Nodup)
    (hdisj : ∀ v ∈ l, v ∉ used)
    (hadj : ∀ e ∈ arcs u l z, adj e.1 e.2 = true) :
    canExtend z u used l.length = true := by
  induction l generalizing u used with
  | nil =>
    exact hadj (u, z) (by simp)
  | cons v l ih =>
    simp only [List.length_cons, canExtend, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true']
    have huv : adj u v = true := hadj (u, v) (by simp)
    have hv_mem : v ∈ neighbors u := by
      simpa [adj] using huv
    have hv_not_used : used.contains v = false := by
      simp [hdisj v List.mem_cons_self]
    obtain ⟨hv_not_l, hl_nd⟩ := List.nodup_cons.mp hnd
    have hdisj' : ∀ w ∈ l, w ∉ v :: used := by
      intro w hw
      rw [List.mem_cons]
      rintro (rfl | hwu)
      · exact hv_not_l hw
      · exact hdisj w (List.mem_cons_of_mem v hw) hwu
    have hadj' : ∀ e ∈ arcs v l z, adj e.1 e.2 = true := by
      intro e he
      exact hadj e (by simp [he])
    exact ⟨v, hv_mem, hv_not_used, ih hl_nd hdisj' hadj'⟩

private theorem no_petersen_cycle : ∀ r : City, canExtend r r [r] 9 = false := by
  decide +kernel

/-- Each tour on the ten vertices of the Petersen graph has an arc that is not an edge. -/
theorem obstruction (r : City) (l : List City) (ht : IsTour r l) :
    ∃ e ∈ arcs r l r, adj e.1 e.2 = false := by
  by_contra h
  push_neg at h
  have hadj : ∀ e ∈ arcs r l r, adj e.1 e.2 = true := by
    intro e he
    cases hval : adj e.1 e.2
    · exact (h e he hval).elim
    · rfl
  have hcard := RankObstruction.tour_length_eq_card ht
  rw [Fintype.card_fin] at hcard
  have hlen : l.length = 9 := by omega
  have hdisj : ∀ v ∈ l, v ∉ ([r] : List City) := by
    intro v hv hvr
    rw [List.mem_singleton] at hvr
    exact ht.2.1 (hvr ▸ hv)
  have htrue : canExtend r r [r] 9 = true := by
    rw [← hlen]
    exact canExtend_of_path ht.1 hdisj hadj
  have hfalse : canExtend r r [r] 9 = false := no_petersen_cycle r
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

#print axioms obstruction

end Petersen
