import RealTourExchange
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace GraphicTour

open TSPRealTours

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V}

noncomputable def distance (G : SimpleGraph V) (u v : V) : ℝ := G.dist u v

omit [DecidableEq V] in
private lemma pathCost_insert_le (d : V → V → ℝ)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (x y z : V) (l : List V) :
    pathCost d x l z ≤ d x y + pathCost d y l z := by
  cases l with
  | nil => exact htriangle x y z
  | cons w l =>
      simp only [pathCost]
      linarith [htriangle x y w]

omit [DecidableEq V] in
private lemma pathCost_le_of_sublist (d : V → V → ℝ)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    {l₁ l₂ : List V} (hsub : l₁.Sublist l₂) (x z : V) :
    pathCost d x l₁ z ≤ pathCost d x l₂ z := by
  induction hsub generalizing x with
  | slnil => rfl
  | cons y hsub ih =>
      exact (pathCost_insert_le d htriangle x y z _).trans
        (add_le_add_left (ih y) _)
  | cons₂ y hsub ih =>
      simp only [pathCost]
      exact add_le_add_left (ih y) _

omit [DecidableEq V] in
private lemma support_cost {u v z : V} (p : G.Walk u v) :
    pathCost (distance G) u p.support z = p.length + distance G v z := by
  induction p with
  | nil => simp [distance, pathCost, SimpleGraph.Walk.support_nil, SimpleGraph.dist_self]
  | @cons u v w huv p ih =>
      have ihTail :
          pathCost (distance G) v p.support.tail z = p.length + distance G w z := by
        rw [p.support_eq_cons, pathCost] at ih
        simpa [distance, SimpleGraph.dist_self] using ih
      rw [SimpleGraph.Walk.support_cons, p.support_eq_cons]
      simp only [pathCost, SimpleGraph.Walk.length]
      rw [ihTail]
      have hdist : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
      simp [distance, SimpleGraph.dist_self, hdist]
      ring

def walkTour {r : V} (p : G.Walk r r) : List V :=
  (p.support.filter fun v => v ≠ r).dedup

theorem walkTour_isTour {r : V} (p : G.Walk r r)
    (hcover : ∀ v, v ∈ p.support) : IsTour r (walkTour p) := by
  constructor
  · exact List.nodup_dedup _
  constructor
  · simp [walkTour]
  · intro v
    by_cases hvr : v = r
    · exact Or.inl hvr
    · exact Or.inr (by simp [walkTour, hvr, hcover v])

theorem walkTour_cost_le (hconn : G.Connected) {r : V} (p : G.Walk r r) :
    pathCost (distance G) r (walkTour p) r ≤ p.length := by
  have hsub : walkTour p |>.Sublist p.support :=
    (List.dedup_sublist _).trans List.filter_sublist
  calc
    pathCost (distance G) r (walkTour p) r
        ≤ pathCost (distance G) r p.support r :=
      pathCost_le_of_sublist (distance G) (fun x y z => by
        change (G.dist x z : ℝ) ≤ G.dist x y + G.dist y z
        exact_mod_cast hconn.dist_triangle) hsub r r
    _ = p.length := by
      rw [support_cost]
      simp [distance, SimpleGraph.dist_self]

theorem walk_to_tour (hconn : G.Connected) {r : V} (p : G.Walk r r)
    (hcover : ∀ v, v ∈ p.support) :
    ∃ l, IsTour r l ∧ pathCost (distance G) r l r ≤ p.length :=
  ⟨walkTour p, walkTour_isTour p hcover, walkTour_cost_le hconn p⟩

noncomputable def shortest (hconn : G.Connected) (u v : V) : G.Walk u v :=
  Classical.choose (hconn.exists_walk_length_eq_dist u v)

omit [DecidableEq V] in
lemma shortest_length (hconn : G.Connected) (u v : V) :
    (shortest hconn u v).length = G.dist u v :=
  Classical.choose_spec (hconn.exists_walk_length_eq_dist u v)

noncomputable def route (hconn : G.Connected) (u : V) : List V → (z : V) → G.Walk u z
  | [], z => shortest hconn u z
  | v :: l, z => (shortest hconn u v).append (route hconn v l z)

omit [DecidableEq V] in
lemma route_length (hconn : G.Connected) (u z : V) (l : List V) :
    ((route hconn u l z).length : ℝ) = pathCost (distance G) u l z := by
  induction l generalizing u with
  | nil => simp [route, shortest_length, pathCost, distance]
  | cons v l ih =>
      simp [route, SimpleGraph.Walk.length_append, shortest_length, pathCost, distance, ih]

omit [DecidableEq V] in
lemma route_support (hconn : G.Connected) (u z x : V) (l : List V)
    (hx : x = u ∨ x ∈ l) : x ∈ (route hconn u l z).support := by
  induction l generalizing u with
  | nil =>
      have hxu : x = u := by simpa using hx
      subst x
      exact (route hconn u [] z).start_mem_support
  | cons v l ih =>
      rw [route, SimpleGraph.Walk.mem_support_append_iff]
      rcases hx with hxu | hx
      · subst x
        exact Or.inl (shortest hconn u v).start_mem_support
      · simp only [List.mem_cons] at hx
        rcases hx with hxv | hxl
        · subst x
          exact Or.inr (ih v (Or.inl rfl))
        · exact Or.inr (ih v (Or.inr hxl))

noncomputable def tourWalk (hconn : G.Connected) (r : V) (l : List V) : G.Walk r r :=
  route hconn r l r

omit [DecidableEq V] in
theorem tourWalk_support (hconn : G.Connected) {r : V} {l : List V}
    (htour : IsTour r l) (v : V) : v ∈ (tourWalk hconn r l).support := by
  exact route_support hconn r r v l (htour.2.2 v)

omit [DecidableEq V] in
theorem tourWalk_length (hconn : G.Connected) (r : V) (l : List V) :
    ((tourWalk hconn r l).length : ℝ) = pathCost (distance G) r l r :=
  route_length hconn r r l

omit [DecidableEq V] in
theorem tour_to_walk (hconn : G.Connected) {r : V} {l : List V}
    (htour : IsTour r l) :
    ∃ p : G.Walk r r,
      (∀ v, v ∈ p.support) ∧
        (p.length : ℝ) = pathCost (distance G) r l r :=
  ⟨tourWalk hconn r l, tourWalk_support hconn htour, tourWalk_length hconn r l⟩

theorem walk_length_lower_bound (hconn : G.Connected) (L : ℝ)
    (htourLower : ∀ r l, IsTour r l → L ≤ pathCost (distance G) r l r)
    {r : V} (p : G.Walk r r) (hcover : ∀ v, v ∈ p.support) :
    L ≤ p.length := by
  rcases walk_to_tour hconn p hcover with ⟨l, htour, hcost⟩
  exact (htourLower r l htour).trans hcost

theorem walk_optimum_of_tour (hconn : G.Connected) (L : ℝ)
    (htourLower : ∀ r l, IsTour r l → L ≤ pathCost (distance G) r l r)
    {r : V} {l : List V} (htour : IsTour r l)
    (hcost : pathCost (distance G) r l r = L) :
    ∃ p : G.Walk r r,
      (∀ v, v ∈ p.support) ∧
        (p.length : ℝ) = L ∧
        ∀ {s : V} (q : G.Walk s s), (∀ v, v ∈ q.support) → L ≤ q.length := by
  rcases tour_to_walk hconn htour with ⟨p, hpcover, hplength⟩
  refine ⟨p, hpcover, hplength.trans hcost, ?_⟩
  intro s q hqcover
  exact walk_length_lower_bound hconn L htourLower q hqcover

/-- An optimal path in the graph metric and a shortest covering walk have equal costs. -/
theorem path_walk_optimum (hconn : G.Connected) {s t : V} (hne : s ≠ t) {L : ℝ}
    (hbest : IsLeast {b : ℝ | ∃ l, (s :: (l ++ [t])).Nodup ∧
      (∀ v, v ∈ s :: (l ++ [t])) ∧ pathCost (distance G) s l t = b} L) :
    IsLeast {b : ℝ | ∃ p : G.Walk s t, (∀ v, v ∈ p.support) ∧ (p.length : ℝ) = b} L := by
  obtain ⟨l,_,hall,hvalue⟩ := hbest.1
  refine ⟨⟨route hconn s l t, ?_, (route_length hconn s t l).trans hvalue⟩, ?_⟩
  · intro v
    have hv := hall v
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hv
    by_cases he : v = t
    · subst v
      exact (route hconn s l t).end_mem_support
    exact route_support hconn s t v l (by tauto)
  rintro _ ⟨p,hp,rfl⟩
  let a := (p.support.filter (fun v => v ≠ s ∧ v ≠ t)).dedup
  have ha : (s :: (a ++ [t])).Nodup := by
    simp [a, List.nodup_append, hne, List.disjoint_singleton, List.nodup_dedup]
  have hc (v : V) : v ∈ s :: (a ++ [t]) := by
    by_cases hv : v = s
    · simp [hv]
    by_cases ht : v = t
    · simp [ht]
    simp [a,hv,ht,hp]
  have hle := hbest.2 (show pathCost (distance G) s a t ∈ _ from ⟨a,ha,hc,rfl⟩)
  have hsub : a.Sublist p.support := (List.dedup_sublist _).trans List.filter_sublist
  refine hle.trans ((pathCost_le_of_sublist (distance G) ?_ hsub s t).trans ?_)
  · intro x y z
    change (G.dist x z : ℝ) ≤ G.dist x y + G.dist y z
    exact_mod_cast hconn.dist_triangle
  · rw [support_cost]
    simp [distance, SimpleGraph.dist_self]

#print axioms path_walk_optimum
#print axioms walk_to_tour
#print axioms tour_to_walk
#print axioms walk_length_lower_bound
#print axioms walk_optimum_of_tour

end GraphicTour
