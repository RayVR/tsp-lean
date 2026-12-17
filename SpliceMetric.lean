import SpliceValue
import DirectedProjection
import RobustTwoOptWitness

namespace HalfCuts

open FractionalCuts TSPRealTours

def leftMap {A B : Type} : A ⊕ B → Option A
  | .inl a => some a
  | .inr _ => none

def rightMap {A B : Type} : A ⊕ B → Option B
  | .inl _ => none
  | .inr b => some b

def spliceCost {A B : Type}
    (c : Option A → Option A → ℝ) (d : Option B → Option B → ℝ)
    (u v : A ⊕ B) : ℝ :=
  c (leftMap u) (leftMap v) + d (rightMap u) (rightMap v)

theorem splice_cost_value
    {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {x : Option A → Option A → ℝ} {y : Option B → Option B → ℝ}
    (hx : SubtourFeasible x) (hy : SubtourFeasible y)
    (c : Option A → Option A → ℝ) (d : Option B → Option B → ℝ)
    (hc : ∀ u v, c u v = c v u) (hd : ∀ u v, d u v = d v u)
    (hc0 : ∀ u, c u u = 0) (hd0 : ∀ u, d u u = 0) :
    objective (spliceCost c d) (splice x y) = objective c x + objective d y := by
  rw [splice_value (spliceCost c d)]
  · rw [option_value hx c, option_value hy d]
    · simp only [spliceCost, leftMap, rightMap, hc0 none, hd0 none, add_zero,
        zero_add]
      have hxroot := root_mass hx
      have hyroot := root_mass hy
      let cx := ∑ a, c (some a) none * x (some a) none
      let dy := ∑ b, d (some b) none * y (some b) none
      have hinner (b : B) :
          (∑ a, (c (some a) none + d none (some b)) * x (some a) none) =
            cx + 2 * d none (some b) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, hxroot]
        simp [cx]
        ring
      simp_rw [hinner]
      have houter :
          (∑ b, (cx + 2 * d none (some b)) * (y (some b) none / 2)) =
            cx + dy := by
        calc
          _ = (∑ b, cx * (y (some b) none / 2)) + dy := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro b _
            simp [dy, hd none (some b)]
            ring
          _ = cx * ((∑ b, y (some b) none) / 2) + dy := by
            rw [← Finset.mul_sum, Finset.sum_div]
          _ = cx + dy := by rw [hyroot]; ring
      rw [houter]
      simp [cx, dy]
      ring
    · intro b
      exact hd none (some b)
    · intro a
      exact hc none (some a)
  · intro a b
    unfold spliceCost leftMap rightMap
    rw [hc none (some a), hd (some b) none]

private theorem option_list
    {A : Type} (l : List (Option A)) (hn : none ∉ l) :
    ∃ q : List A, l = q.map some := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons u l ih =>
      have hu : u ≠ none := by
        intro h
        apply hn
        simp [h]
      have htail : none ∉ l := by
        intro h
        exact hn (List.mem_cons_of_mem u h)
      rcases ih htail with ⟨q, rfl⟩
      cases u with
      | none => exact (hu rfl).elim
      | some a => exact ⟨a :: q, rfl⟩

private theorem pathCost_replicate
    {V : Type} (e : V → V → ℝ) (v z : V) (h0 : e v v = 0)
    (n : ℕ) : pathCost e v (List.replicate n v) z = e v z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, pathCost, h0, zero_add]
      exact ih

private theorem combined_isTour
    {A B : Type} [Fintype A] [Fintype B]
    (a : A) (as : List A) (b : B) (bs : List B)
    (hA : IsTour none ((a :: as).map some))
    (hB : IsTour none ((b :: bs).map some)) :
    IsTour (.inl a) (as.map Sum.inl ++ (b :: bs).map Sum.inr) := by
  have hAn : (a :: as).Nodup :=
    (List.nodup_map_iff (Option.some_injective A)).mp hA.1
  have hBn : (b :: bs).Nodup :=
    (List.nodup_map_iff (Option.some_injective B)).mp hB.1
  constructor
  · rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Nodup.map (f := Sum.inl) Sum.inl_injective hAn.tail
    · exact List.Nodup.map (f := Sum.inr) Sum.inr_injective hBn
    · intro u hu hv
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hv with ⟨y, hy, h⟩
      exact Sum.noConfusion h
  · constructor
    · simp [hAn.not_mem]
    · intro v
      cases v with
      | inl u =>
          rcases hA.2.2 (some u) with h | h
          · exact Option.noConfusion h
          · have hu : u = a ∨ u ∈ as := by simpa using h
            rcases hu with rfl | hu
            · exact Or.inl rfl
            · right
              exact List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
      | inr u =>
          right
          apply List.mem_append_right
          rcases hB.2.2 (some u) with h | h
          · exact Option.noConfusion h
          · have hu : u ∈ b :: bs := by simpa using h
            exact List.mem_map.mpr ⟨u, hu, rfl⟩

theorem splice_tour
    {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (c : Option A → Option A → ℝ) (d : Option B → Option B → ℝ)
    (hc0 : ∀ u, c u u = 0) (hd0 : ∀ u, d u u = 0)
    (l : List (Option A)) (r : List (Option B))
    (hl : IsTour none l) (hr : IsTour none r) :
    ∃ u p, IsTour u p ∧
      pathCost (spliceCost c d) u p u =
        pathCost c none l none + pathCost d none r none := by
  rcases option_list l hl.2.1 with ⟨la, rfl⟩
  rcases option_list r hr.2.1 with ⟨lb, rfl⟩
  have hla : la ≠ [] := by
    intro h
    subst h
    let a : A := Classical.choice inferInstance
    rcases hl.2.2 (some a) with h | h
    · exact Option.noConfusion h
    · simp at h
  have hlb : lb ≠ [] := by
    intro h
    subst h
    let b : B := Classical.choice inferInstance
    rcases hr.2.2 (some b) with h | h
    · exact Option.noConfusion h
    · simp at h
  rcases la with _ | ⟨a, as⟩
  · exact (hla rfl).elim
  rcases lb with _ | ⟨b, bs⟩
  · exact (hlb rfl).elim
  let p := as.map Sum.inl ++ (b :: bs).map Sum.inr
  refine ⟨.inl a, p, combined_isTour a as b bs hl hr, ?_⟩
  change pathCost (fun u v =>
      c (leftMap u) (leftMap v) + d (rightMap u) (rightMap v))
      (.inl a) p (.inl a) = _
  rw [pathCost_add]
  rw [← DirectedProjection.pathCost_map leftMap c, ← DirectedProjection.pathCost_map rightMap d]
  have hli : leftMap (A := A) (B := B) ∘ Sum.inl = some := by
    funext u
    rfl
  have hlr : leftMap (A := A) (B := B) ∘ Sum.inr = fun _ => none := by
    funext u
    rfl
  have hri : rightMap (A := A) (B := B) ∘ Sum.inl = fun _ => none := by
    funext u
    rfl
  have hrr : rightMap (A := A) (B := B) ∘ Sum.inr = some := by
    funext u
    rfl
  simp only [p, List.map_append, List.map_map, hli, hlr, hri, hrr,
    List.map_const', List.length_map, leftMap, rightMap, List.length_cons,
    List.replicate_succ]
  simp only [List.map_cons]
  rw [RobustTwoOptWitness.pathCost_split c (some a) none (some a)
      (as.map some) (List.replicate bs.length none)]
  rw [pathCost_replicate c none (some a) (hc0 none)]
  rw [RobustTwoOptWitness.pathCost_split d none (some b) none
      (List.replicate as.length none) (bs.map some)]
  rw [pathCost_replicate d none (some b) (hd0 none)]
  simp only [pathCost]
  ring

#print axioms splice_cost_value
#print axioms splice_tour

end HalfCuts
