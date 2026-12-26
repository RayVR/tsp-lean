import PathMinimum
import RankObstruction
import TourArcs
import Mathlib.Data.List.SplitLengths

/-!
# Partitions into open paths

Cut a tour at prescribed positions. Conversely, join a path partition at a cost
of at most one diameter per path, including the edge that closes the tour.
-/

namespace PathMinimum

open TSPRealTours

variable {V : Type} {c : V → V → ℝ} {B : ℝ}

/-- The order within each part specifies the path. -/
def Partition (P : List (List V)) (b p : ℕ) : Prop :=
  P.map List.length = List.replicate b p ∧ P.flatten.Nodup ∧ ∀ v, v ∈ P.flatten

private theorem cost_across (hn : ∀ a b, 0 ≤ c a b) (hB : 0 ≤ B)
    (hb : ∀ a b, c a b ≤ B) (p q : List V) :
    listCost c p + listCost c q ≤ listCost c (p ++ q) ∧
      listCost c (p ++ q) ≤ listCost c p + listCost c q + B := by
  by_cases hp : p = []
  · simp [hp,listCost,hB]
  cases q with
  | nil => simp [listCost,hB]
  | cons v l =>
    rw [listCost_append c p (v :: l) _ v (List.getLast?_eq_getLast_of_ne_nil hp) rfl]
    constructor <;> linarith [hn (p.getLast hp) v,hb (p.getLast hp) v]

theorem pieces_cost (hn : ∀ a b, 0 ≤ c a b) (hB : 0 ≤ B)
    (hb : ∀ a b, c a b ≤ B) (P : List (List V)) :
    (P.map (listCost c)).sum ≤ listCost c P.flatten ∧
      (P ≠ [] → listCost c P.flatten + B ≤ (P.map (listCost c)).sum + P.length * B) := by
  induction P with
  | nil => simp [listCost]
  | cons p P ih =>
    have h := cost_across hn hB hb p P.flatten
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one]
    refine ⟨(add_le_add_left ih.1 _).trans h.1, fun _ => ?_⟩
    by_cases he : P = []
    · simp [he]
    linarith [h.2,ih.2 he]

/-- Closing a nonempty list adds the cost of its last step to the start. -/
theorem close_cost (c : V → V → ℝ) (a : V) (l : List V) :
    ∃ b, pathCost c a l a = listCost c (a :: l) + c b a := by
  have h := pathCost_of_head_last c a a _ a (a :: l) rfl
    (List.getLast?_eq_getLast_of_ne_nil (by simp))
  rw [pathCost,add_assoc] at h
  exact ⟨_,add_left_cancel h⟩

/-- Any tour supplies a path partition with the specified equal part sizes. -/
theorem pieces_of_tour [Fintype V] {b p : ℕ} (hcard : Fintype.card V = b * p)
    (hn : ∀ a b, 0 ≤ c a b) (hB : 0 ≤ B) (hb : ∀ a b, c a b ≤ B)
    {r : V} {l : List V} (hl : IsTour r l) :
    ∃ P : List (List V), Partition P b p ∧ (P.map (listCost c)).sum ≤ pathCost c r l r := by
  let s := List.replicate b p
  have hsize : (r :: l).length = s.sum := by
    rw [List.length_cons,RankObstruction.tour_length_eq_card hl,hcard]
    simp [s,List.sum_replicate]
  let P := s.splitLengths (r :: l)
  have hflat : P.flatten = r :: l := List.flatten_splitLengths _ _ hsize.le
  refine ⟨P,⟨List.map_splitLengths_length _ _ hsize.ge,?_,?_⟩,?_⟩
  · rw [hflat]
    exact List.nodup_cons.mpr ⟨hl.2.1,hl.1⟩
  · intro v
    rw [hflat]
    exact List.mem_cons.mpr (hl.2.2 v)
  · obtain ⟨w,hw⟩ := close_cost c r l
    apply (pieces_cost hn hB hb P).1.trans
    rw [hflat,hw]
    exact le_add_of_nonneg_right (hn _ _)

/-- One edge per path suffices, even when the starting city is prescribed. -/
theorem tour_of_pieces {b p : ℕ} {P : List (List V)} (hP : Partition P b p)
    (hn : ∀ a b, 0 ≤ c a b) (hB : 0 ≤ B) (hb : ∀ a b, c a b ≤ B) (r : V) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (P.map (listCost c)).sum + b * B := by
  have hlen : P.length = b := by simpa using congrArg List.length hP.1
  have hr := hP.2.2 r
  have he : P ≠ [] := by intro h; simp [h] at hr
  obtain ⟨a,t,ha⟩ := List.exists_cons_of_ne_nil (show P.flatten ≠ [] by
    intro h; simp [h] at hr)
  have ht : IsTour a t := by
    have hd := hP.2.1
    rw [ha,List.nodup_cons] at hd
    exact ⟨hd.2,hd.1,fun v => List.mem_cons.mp (ha ▸ hP.2.2 v)⟩
  obtain ⟨l,hl,hcost⟩ := SelectedCutTours.reanchor r a ht
  obtain ⟨w,hw⟩ := close_cost c a t
  have h := (pieces_cost hn hB hb P).2 he
  rw [ha,hlen] at h
  exact ⟨l,hl,by rw [hcost,hw]; exact (add_le_add_left (hb w a) _).trans h⟩

#print axioms pieces_cost
#print axioms pieces_of_tour
#print axioms tour_of_pieces

end PathMinimum
