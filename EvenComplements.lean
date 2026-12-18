import DirectedWalk
import TourArcs
import TourHull

/-!
# Even complements

Three edge colors give three complementary doubled-support graphs. If each
complement has a connected Euler orientation, its fixed Euler shortcut is a
tour. The average of the three tour points costs at most four thirds of the
initial point for each symmetric metric.
-/

namespace EvenComplements

open Finset FractionalCuts TSPRealTours SelectedCutTours
open DirectedGap

noncomputable section

/-- The edge copies with color different from `i`. -/
abbrev Complement {E : Type} (color : E → Fin 3) (i : Fin 3) :=
  {e : E // color e ≠ i}

private theorem source_surjective {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [Nontrivial V]
    (g : E → V × V) (hspan : Spanning g (fun _ ↦ 1))
    (τ : Equiv.Perm E) (hτ : ∀ e, (g (τ e)).1 = (g e).2) :
    Function.Surjective (fun e ↦ (g e).1) := by
  intro v
  obtain ⟨w, hw⟩ := exists_ne v
  let f : V → Bool := fun u ↦ decide (u = v)
  have hf : ∃ u z, f u ≠ f z := by
    refine ⟨v, w, ?_⟩
    simp [f, hw]
  by_contra hn
  push_neg at hn
  have hzero : variation g (fun _ ↦ 1) f = 0 := by
    unfold variation
    apply sum_eq_zero
    intro e _
    have hs : (g e).1 ≠ v := hn e
    have ht : (g e).2 ≠ v := by
      rw [← hτ e]
      exact hn (τ e)
    simp [f, hs, ht]
  have htwo := hspan.2 f hf
  rw [hzero] at htwo
  omega

private theorem edge_tour {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (τ : Equiv.Perm E)
    (hconn : ∀ x : E → Bool, (∀ e, x (τ e) = x e) → ∀ e f, x e = x f) :
    ∃ a l, IsTour a l ∧
      (arcs a l a).toFinset = univ.image (fun e ↦ (e, τ e)) := by
  let G : Finset (E × E) := univ.image (fun e ↦ (e, τ e))
  have hfst : Set.InjOn Prod.fst (↑G : Set (E × E)) := by
    intro a ha b hb hab
    obtain ⟨e, _, rfl⟩ := mem_image.mp ha
    obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    simp only [Prod.fst] at hab
    subst f
    rfl
  have hsnd : Set.InjOn Prod.snd (↑G : Set (E × E)) := by
    intro a ha b hb hab
    obtain ⟨e, _, rfl⟩ := mem_image.mp ha
    obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    simp only [Prod.snd] at hab
    exact Prod.ext (τ.injective hab) hab
  have hfstImage : G.image Prod.fst = univ := by
    ext e
    simp [G]
  have hsndImage : G.image Prod.snd = univ := by
    ext e
    simp only [mem_image, mem_univ, iff_true]
    obtain ⟨a, ha⟩ := τ.surjective e
    refine ⟨(a, τ a), ?_, ha⟩
    simp [G]
  have hconnected : ∀ x : E → Bool,
      (∀ e ∈ G, x e.1 = x e.2) → ∀ e f, x e = x f := by
    intro x hx
    apply hconn x
    intro e
    exact (hx (e, τ e) (by simp [G])).symm
  let a : E := Classical.choice inferInstance
  obtain ⟨l, htour, harcs⟩ := TourDecomposition.exists_isTour_of_arcFinset
    G hfst hsnd hfstImage hsndImage hconnected a
  exact ⟨a, l, htour, by simpa [G] using harcs⟩

private def shortcut {V W : Type} [DecidableEq V]
    (p : W → V) (a : W) (z : List W) : List V :=
  ((z.map p).filter fun v ↦ v ≠ p a).dedup

private theorem shortcut_isTour {V W : Type} [DecidableEq V]
    (p : W → V) (hp : Function.Surjective p)
    {a : W} {z : List W} (htour : IsTour a z) :
    IsTour (p a) (shortcut p a z) := by
  refine ⟨List.nodup_dedup _, by simp [shortcut], fun v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hp v
  by_cases hpa : p u = p a
  · exact Or.inl hpa
  · have hua : u ≠ a := fun h ↦ hpa (congrArg p h)
    apply Or.inr
    apply List.mem_dedup.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨u, (htour.2.2 u).resolve_left hua, rfl⟩, ?_⟩
    simpa using hpa

private lemma pathCost_insert_le {V : Type} (c : V → V → ℝ)
    (htriangle : ∀ x y z, c x z ≤ c x y + c y z)
    (x y z : V) (l : List V) :
    pathCost c x l z ≤ c x y + pathCost c y l z := by
  cases l with
  | nil => exact htriangle x y z
  | cons w l =>
      simp only [pathCost]
      linarith [htriangle x y w]

private lemma pathCost_le_of_sublist {V : Type} (c : V → V → ℝ)
    (htriangle : ∀ x y z, c x z ≤ c x y + c y z)
    {l₁ l₂ : List V} (hsub : l₁.Sublist l₂) (x z : V) :
    pathCost c x l₁ z ≤ pathCost c x l₂ z := by
  induction hsub generalizing x with
  | slnil => rfl
  | cons y hsub ih =>
      exact (pathCost_insert_le c htriangle x y z _).trans
        (add_le_add_left (ih y) _)
  | cons₂ y hsub ih =>
      simp only [pathCost]
      exact add_le_add_left (ih y) _

private theorem shortcut_cost {V W : Type} [DecidableEq V]
    (p : W → V) {a : W} {z : List W} :
    ∀ c : V → V → ℝ, (∀ u v w, c u w ≤ c u v + c v w) →
      pathCost c (p a) (shortcut p a z) (p a) ≤
        pathCost (fun u v ↦ c (p u) (p v)) a z a := by
  intro c htriangle
  have hsub : shortcut p a z |>.Sublist (z.map p) :=
    (List.dedup_sublist _).trans List.filter_sublist
  calc
    pathCost c (p a) (shortcut p a z) (p a) ≤
        pathCost c (p a) (z.map p) (p a) :=
      pathCost_le_of_sublist c htriangle hsub _ _
    _ = _ := DirectedProjection.pathCost_map p c a z a

private theorem reroot {V : Type} (r a : V) {l : List V} (ht : IsTour a l) :
    ∃ m, IsTour r m ∧ ∀ c : V → V → ℝ,
      pathCost c r m r = pathCost c a l a := by
  rcases ht.2.2 r with h | h
  · subst r
    exact ⟨l, ht, fun _ ↦ rfl⟩
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem h
    refine ⟨q ++ a :: p, rotate_isTour a r p q ht, fun c ↦ ?_⟩
    exact (rotate_cost c a r p q).symm

/-- A spanning Euler orientation has one fixed metric shortcut at each anchor. -/
private theorem fixed_spanning_tour {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nontrivial V] [Nonempty E]
    (r : V) (g : E → V × V) (hspan : Spanning g (fun _ ↦ 1)) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ,
      (∀ u v w, c u w ≤ c u v + c v w) →
      pathCost c r l r ≤ ∑ e, c (g e).1 (g e).2 := by
  obtain ⟨τ, hτ, hconn⟩ := directed_euler g hspan
  obtain ⟨a, z, htour, harcs⟩ := edge_tour τ hconn
  let p : E → V := fun e ↦ (g e).1
  have hp : Function.Surjective p := source_surjective g hspan τ hτ
  have hs := shortcut_isTour p hp htour
  obtain ⟨l, hl, hroot⟩ := reroot r (p a) hs
  refine ⟨l, hl, fun c htriangle ↦ ?_⟩
  rw [hroot c]
  refine (shortcut_cost p c htriangle).trans ?_
  have hpath := TourDecomposition.sum_arcs_eq_pathCost
    (fun e f : E ↦ c (p e) (p f)) a z htour
  apply le_of_eq
  calc
    pathCost (fun e f : E ↦ c (p e) (p f)) a z a =
        ∑ q ∈ univ.image (fun e ↦ (e, τ e)), c (p q.1) (p q.2) := by
      rw [← hpath, harcs]
    _ = ∑ e, c (p e) (p (τ e)) := by
      rw [sum_image]
      intro e _ f _ hef
      exact congrArg Prod.fst hef
    _ = ∑ e, c (g e).1 (g e).2 := by
      apply sum_congr rfl
      intro e _
      simp only [p]
      rw [hτ e]

/-- Two ordered pairs have the same unordered endpoints. -/
def SameEnds {V : Type} (a b : V × V) : Prop :=
  a = b ∨ a = b.swap

private theorem sameEnds_cost {V : Type} {a b : V × V}
    (h : SameEnds a b) {c : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) : c a.1 a.2 = c b.1 b.2 := by
  rcases h with rfl | rfl
  · rfl
  · simpa using hc b.2 b.1

/-- Connected even complements give one fixed tour-hull point with ratio `4/3`.

The `Spanning` hypotheses give even degrees and connected complements.
Each complement can use a different Euler orientation.
-/
theorem even_complements {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (hn : 3 ≤ Fintype.card V)
    (ends : E → V × V) (color : E → Fin 3)
    (orient : ∀ i, Complement color i → V × V)
    (hne : ∀ i, Nonempty (Complement color i))
    (horient : ∀ i e, SameEnds (orient i e) (ends e.1))
    (hspan : ∀ i, Spanning (orient i) (fun _ ↦ 1))
    (x : V → V → ℝ)
    (hdouble : ∀ a b, ∑ e, edgeInd (ends e).1 (ends e).2 a b = 2 * x a b) :
    ∃ r z, z ∈ convexHull ℝ (TourHull.points r) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        objective c z ≤ (4 / 3 : ℝ) * objective c x := by
  have hcard : 0 < Fintype.card V := by omega
  letI : Nonempty V := Fintype.card_pos_iff.mp hcard
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r : V := Classical.choice inferInstance
  have htours : ∀ i : Fin 3, ∃ l, IsTour r l ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        pathCost c r l r ≤ ∑ e : Complement color i, c (ends e.1).1 (ends e.1).2 := by
    intro i
    letI : Nonempty (Complement color i) := hne i
    obtain ⟨l, hl, hcost⟩ := fixed_spanning_tour r (orient i) (hspan i)
    refine ⟨l, hl, fun c hc htriangle ↦ (hcost c htriangle).trans_eq ?_⟩
    apply sum_congr rfl
    intro e _
    exact sameEnds_cost (horient i e) hc
  choose l hl hcost using htours
  choose z hz hvalue using fun i ↦ TourHull.mem_of_tour hn (hl i)
  let avg : (V → V → ℝ) := ∑ i : Fin 3, (1 / 3 : ℝ) • z i
  refine ⟨r, avg, ?_, ?_⟩
  · apply (convex_convexHull ℝ (TourHull.points r)).sum_mem
    · intro i _
      norm_num
    · norm_num
    · intro i _
      exact subset_convexHull ℝ _ (hz i)
  intro c hc htriangle
  have htourCost (i : Fin 3) :
      objective c (z i) ≤ ∑ e : Complement color i, c (ends e.1).1 (ends e.1).2 := by
    rw [hvalue i c hc]
    exact hcost i c hc htriangle
  have hcomplements :
      (∑ i : Fin 3, ∑ e : Complement color i, c (ends e.1).1 (ends e.1).2) =
        2 * ∑ e : E, c (ends e).1 (ends e).2 := by
    have hsub (i : Fin 3) :
        (∑ e : Complement color i, c (ends e.1).1 (ends e.1).2) =
          ∑ e ∈ univ.filter (fun e ↦ color e ≠ i), c (ends e).1 (ends e).2 := by
      symm
      exact Finset.sum_subtype _ (fun _ ↦ by simp) _
    simp_rw [hsub]
    simp_rw [sum_filter]
    rw [sum_comm]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    have hval : (color e).val = 0 ∨ (color e).val = 1 ∨ (color e).val = 2 := by omega
    rcases hval with h | h | h
    · have heq : color e = 0 := Fin.ext h
      simp [heq, Fin.sum_univ_succ, two_mul]
    · have heq : color e = 1 := Fin.ext h
      simp [heq, Fin.sum_univ_succ, two_mul]
    · have heq : color e = 2 := Fin.ext h
      simp [heq, Fin.sum_univ_succ, two_mul]
  have hedgeCost :
      (∑ e : E, c (ends e).1 (ends e).2) = 2 * objective c x := by
    calc
      (∑ e : E, c (ends e).1 (ends e).2) =
          ∑ e : E, objective c (edgeInd (ends e).1 (ends e).2) := by
        apply sum_congr rfl
        intro e _
        rw [FractionalCuts.objective_edgeInd hc]
      _ = ∑ e : E, objective (edgeInd (ends e).1 (ends e).2) c := by
        apply sum_congr rfl
        intro e _
        rw [CutObjectives.objective_comm]
      _ = objective (fun a b ↦ ∑ e : E, edgeInd (ends e).1 (ends e).2 a b) c := by
        rw [CutObjectives.objective_sum]
      _ = objective (fun a b ↦ 2 * x a b) c := by
        congr 1
        funext a b
        exact hdouble a b
      _ = 2 * objective x c := CutObjectives.objective_mul c x 2
      _ = 2 * objective c x := by rw [CutObjectives.objective_comm]
  have havg : objective c avg = (1 / 3 : ℝ) * ∑ i : Fin 3, objective c (z i) := by
    rw [CutObjectives.objective_comm]
    change objective (fun u v ↦ ∑ i : Fin 3, (1 / 3 : ℝ) * z i u v) c = _
    rw [CutObjectives.objective_sum]
    simp_rw [CutObjectives.objective_mul]
    rw [← mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [CutObjectives.objective_comm]
  rw [havg]
  calc
    (1 / 3 : ℝ) * ∑ i : Fin 3, objective c (z i) ≤
        (1 / 3 : ℝ) *
          ∑ i : Fin 3, ∑ e : Complement color i, c (ends e.1).1 (ends e.1).2 := by
      gcongr with i
      exact htourCost i
    _ = (4 / 3 : ℝ) * objective c x := by rw [hcomplements, hedgeCost]; ring

#print axioms even_complements

end
end EvenComplements
