import StripGrid
import StripLower
import StripRelabel
import PathCharge

/-!
Each boundary vertex has an offset of less than one.
The objective changes by at most two times the sum of all offsets.
-/

namespace StripGap

open Finset TSPRealTours StretchRails CappedRails

variable {n h : ℕ} {W : ℝ}

private theorem map_cost (l : Fin n → Fin 3) (p : Fin n → ℕ) (hp : ∀ v, p v ≤ h)
    (a : Fin n) (xs : List (Fin n)) (z : Fin n) :
    let q : Fin n → City h := fun v => (l v,⟨p v,Nat.lt_succ_of_le (hp v)⟩)
    pathCost (rowCost W) (q a) (xs.map q) (q z) = pathCost (c W l p) a xs z := by
  intro q
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => rw [List.map_cons,pathCost,pathCost,ih b]; rfl

private theorem offset_cost (hW : 0 ≤ W) (l : Fin n → Fin 3) (p : Fin n → ℕ)
    (u v : Fin n) :
    c W l p u v ≤ dist (site h W l p u) (site h W l p v) + off h p u + off h p v := by
  have hm (a) := dist_site_le_off (h := h) hW l p a
  unfold c
  refine (dist_triangle4_right _ _ (site h W l p u) (site h W l p v)).trans ?_
  linarith [hm u,hm v]

/-- The lower bound includes the boundary offsets for a tour. -/
theorem tour_bound (hW : 0 ≤ W) (l : Fin n → Fin 3) (p : Fin n → ℕ)
    (hp : ∀ v, p v ≤ h) (hv : ∀ i j, j ≤ h → ∃ v, l v = i ∧ p v = j)
    {a : Fin n} {xs : List (Fin n)} (ht : IsTour a xs) :
    let D := fun u v => dist (site h W l p u) (site h W l p v)
    4*W*((h:ℝ)+1) ≤ (W+2)*(pathCost D a xs a + 2*boundaryCount h p) := by
  intro D
  let q : Fin n → City h := fun v => (l v,⟨p v,Nat.lt_succ_of_le (hp v)⟩)
  have hall (u : City h) : u ∈ q a :: xs.map q := by
    obtain ⟨v,hl,hp⟩ := hv u.1 u.2.val (by omega)
    rw [← List.map_cons]
    exact List.mem_map.mpr ⟨v,List.mem_cons.mpr (ht.2.2 v),Prod.ext hl (Fin.ext hp)⟩
  have hb := closed_lower hW _ _ hall
  rw [show pathCost (rowCost W) (q a) (xs.map q) (q a) = _ from map_cost l p hp a xs a] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (pathCost_le_add_boundaryCount p _ D a xs ht (offset_cost hW l p)) (by linarith))

/-- The lower bound includes the boundary offsets for an open path. -/
theorem path_bound (hW : 0 ≤ W) (l : Fin n → Fin 3) (p : Fin n → ℕ) (hp : ∀ v, p v ≤ h)
    (hv : ∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j)
    {a z : Fin n} {xs : List (Fin n)}
    (ha : l a = 0) (ha₀ : p a = 0) (hz : l z = 0) (hz₁ : p z = h)
    (hnd : (a :: (xs ++ [z])).Nodup) (hmem : ∀ v, v ∈ a :: (xs ++ [z])) :
    let D := fun u v => dist (site h W l p u) (site h W l p v)
    3*W*(h:ℝ) ≤ (W+2)*(pathCost D a xs z + 2*boundaryCount h p) := by
  intro D
  let q : Fin n → City h := fun v => (l v,⟨p v,Nat.lt_succ_of_le (hp v)⟩)
  have hall (u : City h) (hu : u.1 ≠ 2) : u ∈ q a :: (xs.map q ++ [q z]) := by
    obtain ⟨v,hl,hp⟩ := hv u.1 hu u.2.val (by omega)
    have hm : u ∈ (a :: (xs ++ [z])).map q :=
      List.mem_map.mpr ⟨v,hmem v,Prod.ext hl (Fin.ext hp)⟩
    simpa only [List.map_cons,List.map_append,List.map_nil] using hm
  have hb := open_lower hW (a := q a) (z := q z)
    (Prod.ext ha (Fin.ext ha₀)) (Prod.ext hz (Fin.ext hz₁)) hall
  rw [show pathCost (rowCost W) (q a) (xs.map q) (q z) = _ from map_cost l p hp a xs z] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hm := pathCost_mono (c W l p) (fun u v => D u v + (off h p u + off h p v))
    (fun u v => by simpa only [add_assoc] using offset_cost (h := h) hW l p u v) a xs z
  rw [pathCost_add,pathCost_potential] at hm
  have hs : ((a :: (xs ++ [z])).map (off h p)).sum ≤ (boundaryCount h p : ℝ) := by
    rw [← List.sum_toFinset _ hnd,show (a :: (xs ++ [z])).toFinset = univ by
      ext u; simpa using hmem u]
    exact sum_off_le_boundaryCount p
  simp only [List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_append,
    List.sum_nil,add_zero] at hs
  linarith [off_nonneg (h := h) p a,off_nonneg (h := h) p z]

/-- One potential bounds the unit edges for a tour and for a path. -/
theorem prices (hW : 0 ≤ W) (l : Fin n → Fin 3) (p : Fin n → ℕ)
    (hp : ∀ v, p v ≤ h) :
    let D := fun u v => dist (site h W l p u) (site h W l p v)
    ∃ φ : Fin n → ℝ, (∀ v, 0 ≤ φ v) ∧
      (∑ v, φ v) ≤ (2*W+1)*boundaryCount h p ∧
      ∀ u v, graphDist h l p u v = 1 → D u v ≤ 1 + φ u + φ v := by
  intro D
  let q := fun u => if p u = 0 ∨ p u = h then 2*W else 0
  refine ⟨fun u => q u + off h p u,
    fun u => add_nonneg (by unfold q; split <;> positivity) (off_nonneg p u),?_,?_⟩
  · rw [sum_add_distrib]
    unfold q
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hs := sum_off_le_boundaryCount (h := h) p
    unfold boundaryCount at *
    linarith
  · intro u v he
    have hu : c W l p u v ≤ 1 + q u + q v := unit_upper hW h l p hp he
    have hm (a) := dist_site_le_off (h := h) hW l p a
    unfold D
    refine (dist_triangle4_left (point W (l u) (p u : ℝ)) (point W (l v) (p v : ℝ)) _ _).trans ?_
    unfold c at hu
    dsimp only
    linarith [hm u,hm v]

#print axioms tour_bound
#print axioms path_bound
#print axioms prices

end StripGap
