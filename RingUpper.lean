import RealTourExchange
import RingDistance
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Dist

/-!
An explicit path visits the two semicircles in opposite directions.
Its only long edge joins the two open semicircle ends.
-/

namespace RingUpper

private def highSeq (h : ℕ) (hh : 3 ≤ h) : Fin ((h - 1) + 1) → Fin (2 * h) :=
  fun i => if hi : i.val = 0 then RingGap.start h hh else ⟨2 * h - i.val,by omega⟩

private def lowSeq (h : ℕ) (hh : 3 ≤ h) : Fin ((h - 2) + 1) → Fin (2 * h) :=
  fun i => ⟨i.val + 1,by omega⟩

private def highPart (h : ℕ) (hh : 3 ≤ h) : List (Fin (2 * h)) :=
  (List.finRange (h - 1)).map fun i => highSeq h hh i.succ

private def lowPart (h : ℕ) (hh : 3 ≤ h) : List (Fin (2 * h)) :=
  lowSeq h hh 0 :: (List.finRange (h - 2)).map fun i => lowSeq h hh i.succ

/-- The path first uses descending high indices and then ascending low indices. -/
def path (h : ℕ) (hh : 3 ≤ h) : List (Fin (2 * h)) :=
  highPart h hh ++ lowPart h hh

/-- The list has all vertices other than the two endpoints. -/
theorem path_length (h : ℕ) (hh : 3 ≤ h) :
    (path h hh).length = 2 * h - 2 := by
  simp [path,highPart,lowPart]
  omega

private theorem high_value {h : ℕ} {hh : 3 ≤ h} {u : Fin (2 * h)}
    (hu : u ∈ highPart h hh) : h < u.val := by
  rw [highPart,List.mem_map] at hu
  obtain ⟨i,_hi,rfl⟩ := hu
  simp [highSeq]
  omega

private theorem low_value {h : ℕ} {hh : 3 ≤ h} {u : Fin (2 * h)}
    (hu : u ∈ lowPart h hh) : 0 < u.val ∧ u.val < h := by
  rw [lowPart,List.mem_cons] at hu
  rcases hu with rfl | hu
  · simp [lowSeq]
    omega
  · rw [List.mem_map] at hu
    obtain ⟨i,_hi,rfl⟩ := hu
    simp [lowSeq]
    omega

private theorem highPart_nodup (h : ℕ) (hh : 3 ≤ h) :
    (highPart h hh).Nodup := by
  refine List.Nodup.map ?_ (List.nodup_finRange _)
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  simp [highSeq] at hval
  omega

private theorem lowPart_nodup (h : ℕ) (hh : 3 ≤ h) :
    (lowPart h hh).Nodup := by
  rw [lowPart,List.nodup_cons]
  constructor
  · intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨i,hi,heq⟩ := hmem
    have hval := congrArg Fin.val heq
    simp [lowSeq] at hval
  · refine List.Nodup.map ?_ (List.nodup_finRange _)
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp [lowSeq] at hval
    omega

/-- The full path has no duplicate vertices. -/
theorem full_nodup (h : ℕ) (hh : 3 ≤ h) :
    (RingGap.start h hh :: (path h hh ++ [RingGap.finish h hh])).Nodup := by
  have hcross : (highPart h hh).Disjoint (lowPart h hh) := by
    rw [List.disjoint_left]
    intro u huHigh huLow
    have huHigh' := high_value huHigh
    have huLow' := low_value huLow
    omega
  have hpath : (path h hh).Nodup := by
    rw [path]
    exact List.Nodup.append (highPart_nodup h hh) (lowPart_nodup h hh) hcross
  rw [List.nodup_cons]
  constructor
  · simp only [List.mem_append,List.mem_singleton,not_or]
    constructor
    · intro hs
      rcases (List.mem_append.mp hs) with hs | hs
      · have hv := high_value hs
        simp [RingGap.start] at hv
      · have hv := low_value hs
        simp [RingGap.start] at hv
    · simp [RingGap.start,RingGap.finish]
      omega
  · apply List.Nodup.append hpath (by simp)
    rw [List.disjoint_left]
    intro u huPath huFinish
    simp only [List.mem_singleton] at huFinish
    subst u
    rcases (List.mem_append.mp huPath) with hf | hf
    · have hv := high_value hf
      simp [RingGap.finish] at hv
    · have hv := low_value hf
      simp [RingGap.finish] at hv

/-- The full endpoint path contains each ring index. -/
theorem full_mem (h : ℕ) (hh : 3 ≤ h) (u : Fin (2 * h)) :
    u ∈ RingGap.start h hh :: (path h hh ++ [RingGap.finish h hh]) := by
  simp only [List.mem_cons,List.mem_append,List.mem_singleton]
  by_cases hu0 : u.val = 0
  · exact Or.inl (Fin.ext hu0)
  by_cases huh : u.val = h
  · exact Or.inr (Or.inr (by simpa [RingGap.finish] using Fin.ext huh))
  apply Or.inr
  apply Or.inl
  rw [path,List.mem_append]
  by_cases hlow : u.val < h
  · right
    rw [lowPart,List.mem_cons]
    by_cases hu1 : u.val = 1
    · left
      exact Fin.ext (by simp [lowSeq,hu1])
    · right
      rw [List.mem_map]
      let i : Fin (h - 2) := ⟨u.val - 2,by omega⟩
      refine ⟨i,List.mem_finRange i,?_⟩
      apply Fin.ext
      simp [i,lowSeq]
      omega
  · left
    rw [highPart,List.mem_map]
    let i : Fin (h - 1) := ⟨2 * h - 1 - u.val,by omega⟩
    refine ⟨i,List.mem_finRange i,?_⟩
    apply Fin.ext
    simp [i,highSeq]
    omega

private theorem pathCost_append_cons {V : Type*} (c : V → V → ℝ)
    (a : V) (xs : List V) (b : V) (ys : List V) (z : V) :
    TSPRealTours.pathCost c a (xs ++ b :: ys) z =
      TSPRealTours.pathCost c a xs b + TSPRealTours.pathCost c b ys z := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append,TSPRealTours.pathCost,ih,add_assoc]

private theorem pathCost_finRange {V : Type*} (c : V → V → ℝ) :
    ∀ {n : ℕ} (f : Fin (n + 1) → V),
      (∀ i : Fin n, c (f i.castSucc) (f i.succ) = 1) → ∀ z,
      TSPRealTours.pathCost c (f 0)
          ((List.finRange n).map fun i => f i.succ) z =
        (n : ℝ) + c (f (Fin.last n)) z
  | 0, f, _hstep, z => by simp [TSPRealTours.pathCost]
  | n + 1, f, hstep, z => by
      rw [List.finRange_succ_eq_map]
      simp only [List.map_cons,List.map_map,TSPRealTours.pathCost]
      rw [show c (f 0) (f (Fin.succ 0)) = 1 by
        simpa using hstep (0 : Fin (n + 1))]
      change 1 + TSPRealTours.pathCost c (f (Fin.succ 0))
        ((List.finRange n).map fun i => f i.succ.succ) z = _
      rw [pathCost_finRange c (fun i => f i.succ)
        (fun i => hstep i.succ) z]
      have hlast : f (Fin.last n).succ = f (Fin.last (n + 1)) := by
        apply congrArg f
        apply Fin.ext
        simp
      rw [hlast]
      push_cast
      ring

/-- The explicit path has cost `3 * h - 2` for the circular distance. -/
theorem path_cost (h : ℕ) (hh : 3 ≤ h) (c : Fin (2 * h) → Fin (2 * h) → ℝ)
    (hc : ∀ u v, c u v =
      ((min (Nat.dist u.val v.val) (2 * h - Nat.dist u.val v.val) : ℕ) : ℝ)) :
    TSPRealTours.pathCost c (RingGap.start h hh) (path h hh) (RingGap.finish h hh) =
      (3 * h - 2 : ℕ) := by
  have hhigh (i : Fin (h - 1)) :
      c (highSeq h hh i.castSucc) (highSeq h hh i.succ) = 1 := by
    rw [hc]
    norm_num only [Nat.cast_eq_one]
    by_cases hi : i.val = 0
    · simp [highSeq,RingGap.start,hi,Nat.dist]
      omega
    · simp [highSeq,hi,Nat.dist]
      omega
  have hlow (i : Fin (h - 2)) :
      c (lowSeq h hh i.castSucc) (lowSeq h hh i.succ) = 1 := by
    rw [hc]
    norm_num only [Nat.cast_eq_one]
    simp [lowSeq,Nat.dist]
    omega
  have hjump :
      c (highSeq h hh (Fin.last (h - 1))) (lowSeq h hh 0) = (h : ℝ) := by
    rw [hc]
    congr 1
    have hh1 : h - 1 ≠ 0 := by omega
    simp [highSeq,lowSeq,Nat.dist,hh1]
    omega
  have hend :
      c (lowSeq h hh (Fin.last (h - 2))) (RingGap.finish h hh) = 1 := by
    rw [hc]
    norm_num only [Nat.cast_eq_one]
    simp [lowSeq,RingGap.finish,Nat.dist]
    omega
  change TSPRealTours.pathCost c (highSeq h hh 0)
    (((List.finRange (h - 1)).map fun i => highSeq h hh i.succ) ++
      lowSeq h hh 0 :: (List.finRange (h - 2)).map (fun i => lowSeq h hh i.succ))
      (RingGap.finish h hh) = _
  rw [pathCost_append_cons]
  rw [pathCost_finRange c (highSeq h hh) hhigh (lowSeq h hh 0)]
  rw [pathCost_finRange c (lowSeq h hh) hlow (RingGap.finish h hh)]
  rw [hjump,hend]
  rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_sub (by omega : 2 ≤ h),
    Nat.cast_sub (by omega : 2 ≤ 3 * h)]
  push_cast
  ring

#print axioms path_length
#print axioms full_nodup
#print axioms full_mem
#print axioms path_cost

end RingUpper
