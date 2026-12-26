import EqualPaths

/-!
# Integral covers by open walks

An integral cover can repeat vertices and use different lengths.
Use a smaller metric before the paths are joined. Its diameter
is an upper bound on the charge for each open end pair.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

variable {V : Type} {c D : V → V → ℝ}

private theorem cover_mono (h : ∀ i j, c i j ≤ D i j) (P : List (List V)) :
    (P.map (listCost c)).sum ≤ (P.map (listCost D)).sum := by
  have hl (l : List V) : listCost c l ≤ listCost D l := by
    induction l with
    | nil => exact le_rfl
    | cons i l ih =>
      cases l with
      | nil => exact le_rfl
      | cons j l => exact add_le_add (h i j) ih
  induction P with
  | nil => exact le_rfl
  | cons p P ih => exact add_le_add (hl p) ih

/-- Join a list of open walks. Repeated vertices are permitted.
The cost of each new step is at most the smaller diameter bound. -/
theorem cover_tour [DecidableEq V] {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hb : ∀ i j, c i j ≤ B) (hD : ∀ i j, c i j ≤ D i j)
    {P : List (List V)} (hcover : ∀ v, v ∈ P.flatten) (r : V) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (P.map (listCost D)).sum + (P.length : ℝ) * B := by
  have hr := hcover r
  have he : P ≠ [] := by intro h; simp [h] at hr
  obtain ⟨a,l,ha⟩ := List.exists_cons_of_ne_nil (show P.flatten ≠ [] by
    intro h; simp [h] at hr)
  have hp : IsTour a (DirectedProjection.projectedTour id a l) := by
    refine ⟨List.nodup_dedup _,by simp [DirectedProjection.projectedTour],fun v => ?_⟩
    by_cases hv : v = a
    · exact Or.inl hv
    have hh := hcover v
    rw [ha,List.mem_cons] at hh
    exact Or.inr (by simp [DirectedProjection.projectedTour,hv,hh.resolve_left hv])
  obtain ⟨q,hq,hc⟩ := SelectedCutTours.reanchor r a hp
  refine ⟨q,hq,(hc c).trans_le ?_⟩
  have hh : pathCost c a (DirectedProjection.projectedTour id a l) a ≤ pathCost c a l a :=
    DirectedProjection.projectedTour_cost id c ht a l
  obtain ⟨b,hh'⟩ := close_cost c a l
  have hsum := (pieces_cost hn hB hb P).2 he
  rw [ha] at hsum
  rw [hh'] at hh
  exact ((hh.trans (add_le_add le_rfl (hb b a))).trans hsum).trans
    (add_le_add (cover_mono hD P) le_rfl)

#print axioms cover_tour

/-- Only the projected walks must visit all the vertices.
Apply shortcuts in the price on the image. -/
theorem projected_cover [DecidableEq V] {W : Type} {w : W → W → ℝ} {B : ℝ}
    (p : W → V) (hB : 0 ≤ B) (hn : ∀ i j, 0 ≤ c i j)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) (hb : ∀ i j, c i j ≤ B)
    (hw : ∀ i j, c (p i) (p j) ≤ w i j)
    {P : List (List W)} (hP : ∀ v, ∃ i ∈ P.flatten, p i = v) (r : V) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (P.map (listCost w)).sum + (P.length : ℝ) * B := by
  have hc (v : V) : v ∈ (P.map (List.map p)).flatten := by
    rw [← List.map_flatten,List.mem_map]
    exact hP v
  have hm (l : List W) : listCost c (l.map p) = listCost (fun i j => c (p i) (p j)) l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases l with
      | nil => rfl
      | cons j l => exact congrArg (c (p i) (p j) + ·) ih
  obtain ⟨l,hl,he⟩ := cover_tour hB hn ht hb (fun i j => (le_refl (c i j))) hc r
  rw [List.length_map,List.map_map] at he
  have hh : listCost c ∘ List.map p = listCost (fun i j => c (p i) (p j)) := funext hm
  rw [hh] at he
  exact ⟨l,hl,he.trans (add_le_add (cover_mono hw P) le_rfl)⟩

#print axioms projected_cover

end
end RailBridge.Layers
