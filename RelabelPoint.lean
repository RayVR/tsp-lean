import HalfRounding
import DirectedProjection

namespace HalfCuts

open Finset FractionalCuts TSPRealTours

theorem objective_relabel
    {V W : Type} [Fintype V] [Fintype W]
    (e : W ≃ V) (c x : V → V → ℝ) :
    objective (fun u v => c (e u) (e v)) (fun u v => x (e u) (e v)) =
      objective c x := by
  calc
    _ = 1 / 2 * ∑ u : W, ∑ v : W, c (e u) (e v) * x (e u) (e v) := rfl
    _ = 1 / 2 * ∑ u : V, ∑ v : W, c u (e v) * x u (e v) := by
      congr 1
      exact Equiv.sum_comp e fun u => ∑ v : W, c u (e v) * x u (e v)
    _ = 1 / 2 * ∑ u : V, ∑ v : V, c u v * x u v := by
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      exact Equiv.sum_comp e fun v => c u v * x u v
    _ = objective c x := rfl

private theorem cutWeight_relabel
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) (x : V → V → ℝ) (S : Finset W) :
    cutWeight (fun u v => x (e u) (e v)) S =
      cutWeight x (S.map e.toEmbedding) := by
  have hcomp : Sᶜ.map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
    ext v
    simp [Finset.mem_map_equiv]
  unfold cutWeight crossWeight
  calc
    _ = ∑ u ∈ S.map e.toEmbedding,
        ∑ v ∈ Sᶜ.map e.toEmbedding, x u v := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_map]
      rfl
    _ = _ := by rw [hcomp]

private theorem subtourFeasible_relabel
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) {x : V → V → ℝ} (hx : SubtourFeasible x) :
    SubtourFeasible (fun u v => x (e u) (e v)) := by
  constructor
  · intro u v
    exact hx.symm (e u) (e v)
  · intro u
    exact hx.diag_zero (e u)
  · intro u v
    exact hx.nonneg (e u) (e v)
  · intro u
    change cutWeight (fun u v => x (e u) (e v)) {u} = 2
    rw [cutWeight_relabel]
    rw [Finset.map_singleton]
    exact hx.degree_two (e u)
  · intro S hS hp
    rw [cutWeight_relabel]
    apply hx.subtour
    · rcases hS with ⟨u, hu⟩
      exact ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
    · intro h
      apply hp
      apply Finset.eq_univ_of_forall
      intro u
      have : e u ∈ S.map e.toEmbedding := by simp [h]
      simp [Finset.mem_map_equiv] at this ⊢
      exact this

private theorem inside_relabel
    {V W : Type} [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) (S : Finset W) (a b : W) :
    inside (S.map e.toEmbedding) (e a) (e b) = inside S a b := by
  simp [inside, Finset.mem_map_equiv]

private theorem rhs_relabel
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) (L : List (Finset W)) (h : W → ℕ) (b : ℕ) :
    rhs (L.map fun S => S.map e.toEmbedding) (fun v => h (e.symm v)) b =
      rhs L h b := by
  unfold rhs
  rw [Equiv.sum_comp e.symm]
  simp only [List.map_map, Function.comp_apply, Finset.card_map]
  have hcards :
      List.map ((fun S => S.card - 1) ∘ fun S => S.map e.toEmbedding) L =
        List.map (fun S => S.card - 1) L := by simp
  rw [hcards]
  rw [Fintype.card_congr e.symm]

private theorem large_relabel
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) (S : Finset W) (hS : large S) :
    large (S.map e.toEmbedding) := by
  constructor
  · simpa using hS.1
  · simpa [Finset.card_compl, Fintype.card_congr e.symm] using hS.2

theorem feasible_relabel
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) {x : V → V → ℝ} (hx : Feasible x) :
    Feasible (fun u v => x (e u) (e v)) := by
  apply (rounded_iff (subtourFeasible_relabel e hx.1)).mpr
  intro L h b hlarge
  let K := L.map fun S => S.map e.toEmbedding
  let g := fun v => h (e.symm v)
  have hK : ∀ S ∈ K, large S := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨T, hT, rfl⟩
    exact large_relabel e T (hlarge T hT)
  have hmain := (rounded_iff hx.1).mp hx K g b hK
  rw [rhs_relabel,← objective_relabel e] at hmain
  simpa [K,g,coeff,Function.comp_def,inside_relabel] using hmain

theorem tour_relabel
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) (c : V → V → ℝ) (r : V) (t : ℝ)
    (h : ∃ l, IsTour r l ∧ pathCost c r l r = t) :
    ∃ l, IsTour (e.symm r) l ∧
      pathCost (fun u v => c (e u) (e v)) (e.symm r) l (e.symm r) = t := by
  rcases h with ⟨l, hl, hc⟩
  refine ⟨l.map e.symm, ?_, ?_⟩
  · constructor
    · exact List.Nodup.map (f := e.symm) e.symm.injective hl.1
    · constructor
      · simpa using hl.2.1
      · intro w
        rcases hl.2.2 (e w) with h | h
        · exact Or.inl (e.injective (by simpa using h))
        · right
          exact List.mem_map.mpr ⟨e w, h, by simp⟩
  · rw [← DirectedProjection.pathCost_map e c]
    simpa using hc

#print axioms objective_relabel
#print axioms feasible_relabel
#print axioms tour_relabel

end HalfCuts
