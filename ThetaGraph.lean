import ThetaMetric
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Three-rail graph metric

This file gives a connected simple graph on three rails.
The graph distance between two different vertices is the maximum of `1` and the
three-rail distance.
-/

namespace ThetaGraph

private def natDist {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) (u v : V) : ℕ :=
  if lane u = lane v then Nat.dist (pos u) (pos v)
  else min (pos u + pos v) (2 * h - pos u - pos v)

private theorem natDist_cast {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (u v : V) :
    (natDist h lane pos u v : ℝ) = ThetaMetric.dist h lane pos u v := by
  by_cases huv : lane u = lane v
  · simp [natDist, ThetaMetric.dist, huv]
  · have hu : pos u ≤ h := hpos u
    have hv : pos v ≤ h := hpos v
    have hsub1 : pos u ≤ 2 * h := by omega
    have hsub2 : pos v ≤ 2 * h - pos u := by omega
    simp only [natDist, ThetaMetric.dist, huv, ↓reduceIte, Nat.cast_min, Nat.cast_add]
    congr 1
    rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1]
    push_cast
    rfl

private theorem natDist_self {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) (u : V) :
    natDist h lane pos u u = 0 := by
  simp [natDist]

private theorem natDist_triangle {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (u v w : V) :
    natDist h lane pos u w ≤ natDist h lane pos u v + natDist h lane pos v w := by
  have htri := ThetaMetric.dist_triangle h lane pos hpos u v w
  rw [← natDist_cast h lane pos hpos u w,
    ← natDist_cast h lane pos hpos u v,
    ← natDist_cast h lane pos hpos v w] at htri
  exact_mod_cast htri

private def thetaGraph {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ ThetaMetric.dist h lane pos u v ≤ 1
  symm u v huv := ⟨huv.1.symm, by simpa [ThetaMetric.dist_symm h lane pos u v] using huv.2⟩
  loopless u hu := hu.1 rfl

private theorem adj_iff_natDist {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) {u v : V} :
    (thetaGraph h lane pos).Adj u v ↔ u ≠ v ∧ natDist h lane pos u v ≤ 1 := by
  simp only [thetaGraph, ← natDist_cast h lane pos hpos u v]
  exact ⟨fun ⟨hne, hle⟩ => ⟨hne, by exact_mod_cast hle⟩,
    fun ⟨hne, hle⟩ => ⟨hne, by exact_mod_cast hle⟩⟩

private theorem natDist_le_walk_length {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) {u v : V} (p : (thetaGraph h lane pos).Walk u v) :
    natDist h lane pos u v ≤ p.length := by
  induction p with
  | nil => simp [natDist_self]
  | @cons x y z hadj q ih =>
    have hxy : natDist h lane pos x y ≤ 1 :=
      ((adj_iff_natDist h lane pos hpos).mp hadj).2
    have htri := natDist_triangle h lane pos hpos x y z
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem exists_step {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h)
    (hcover : ∀ u : V, ∀ j, j ≤ h → ∃ v, lane v = lane u ∧ pos v = j)
    {u v : V} (hd : 2 ≤ natDist h lane pos u v) :
    ∃ w : V, (thetaGraph h lane pos).Adj u w ∧
      natDist h lane pos w v = natDist h lane pos u v - 1 := by
  have hu : pos u ≤ h := hpos u
  have hv : pos v ≤ h := hpos v
  by_cases hlane : lane u = lane v
  · by_cases hlt : pos u < pos v
    · obtain ⟨w, hwlane, hwpos⟩ := hcover u (pos u + 1) (by omega)
      refine ⟨w, (adj_iff_natDist h lane pos hpos).mpr ⟨?_, ?_⟩, ?_⟩
      · intro heq
        subst heq
        omega
      · simp [natDist, hwlane, hwpos, Nat.dist]
      · simp [natDist, hlane, hwlane, hwpos, Nat.dist]
        omega
    · have hgt : pos v + 2 ≤ pos u := by
        simp [natDist, hlane, Nat.dist] at hd
        omega
      obtain ⟨w, hwlane, hwpos⟩ := hcover u (pos u - 1) (by omega)
      refine ⟨w, (adj_iff_natDist h lane pos hpos).mpr ⟨?_, ?_⟩, ?_⟩
      · intro heq
        subst heq
        omega
      · simp [natDist, hwlane, hwpos, Nat.dist]
        omega
      · simp [natDist, hlane, hwlane, hwpos, Nat.dist]
        omega
  · by_cases hleft : pos u + pos v ≤ 2 * h - pos u - pos v
    · by_cases hu0 : 0 < pos u
      · obtain ⟨w, hwlane, hwpos⟩ := hcover u (pos u - 1) (by omega)
        have hwl : lane w ≠ lane v := by
          rw [hwlane]
          exact hlane
        refine ⟨w, (adj_iff_natDist h lane pos hpos).mpr ⟨?_, ?_⟩, ?_⟩
        · intro heq
          subst heq
          omega
        · simp [natDist, hwlane, hwpos, Nat.dist]
          omega
        · simp [natDist, hlane, hwl, hwpos]
          omega
      · have hposv : 2 ≤ pos v := by
          simp [natDist, hlane] at hd
          omega
        obtain ⟨w, hwlane, hwpos⟩ := hcover v 1 (by omega)
        have huw : lane u ≠ lane w := by
          rw [hwlane]
          exact hlane
        refine ⟨w, (adj_iff_natDist h lane pos hpos).mpr ⟨?_, ?_⟩, ?_⟩
        · intro heq
          subst heq
          exact hlane hwlane
        · simp [natDist, huw, hwpos]
          omega
        · simp [natDist, hlane, hwlane, hwpos, Nat.dist]
          omega
    · by_cases huh : pos u < h
      · obtain ⟨w, hwlane, hwpos⟩ := hcover u (pos u + 1) (by omega)
        have hwl : lane w ≠ lane v := by
          rw [hwlane]
          exact hlane
        refine ⟨w, (adj_iff_natDist h lane pos hpos).mpr ⟨?_, ?_⟩, ?_⟩
        · intro heq
          subst heq
          omega
        · simp [natDist, hwlane, hwpos, Nat.dist]
        · simp [natDist, hlane, hwl, hwpos]
          omega
      · have hposv : pos v + 2 ≤ h := by
          simp [natDist, hlane] at hd
          omega
        obtain ⟨w, hwlane, hwpos⟩ := hcover v (h - 1) (by omega)
        have huw : lane u ≠ lane w := by
          rw [hwlane]
          exact hlane
        refine ⟨w, (adj_iff_natDist h lane pos hpos).mpr ⟨?_, ?_⟩, ?_⟩
        · intro heq
          subst heq
          exact hlane hwlane
        · simp [natDist, huw, hwpos]
          omega
        · simp [natDist, hlane, hwlane, hwpos, Nat.dist]
          omega

private theorem exists_walk_le {V : Type} [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h)
    (hcover : ∀ u : V, ∀ j, j ≤ h → ∃ v, lane v = lane u ∧ pos v = j) :
    ∀ d : ℕ, ∀ u v : V, natDist h lane pos u v = d →
      ∃ p : (thetaGraph h lane pos).Walk u v,
        p.length ≤ if u = v then 0 else max 1 d := by
  intro d
  induction d with
  | zero =>
    intro u v hd
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · have hadj : (thetaGraph h lane pos).Adj u v :=
        (adj_iff_natDist h lane pos hpos).mpr ⟨huv, by omega⟩
      exact ⟨hadj.toWalk, by simp [huv]⟩
  | succ d ih =>
    intro u v hd
    have huv : u ≠ v := by
      intro heq
      subst heq
      rw [natDist_self] at hd
      omega
    cases d with
    | zero =>
      have hadj : (thetaGraph h lane pos).Adj u v :=
        (adj_iff_natDist h lane pos hpos).mpr ⟨huv, by omega⟩
      exact ⟨hadj.toWalk, by simp [huv]⟩
    | succ k =>
      have hd2 : 2 ≤ natDist h lane pos u v := by omega
      obtain ⟨w, hadj, hwv⟩ := exists_step h lane pos hpos hcover hd2
      obtain ⟨q, hq⟩ := ih w v (by omega)
      have hwne : w ≠ v := by
        intro heq
        subst heq
        rw [natDist_self] at hwv
        omega
      refine ⟨SimpleGraph.Walk.cons hadj q, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, huv, hwne, ↓reduceIte] at hq ⊢
      omega

private theorem exists_graph_relative {V : Type} [Fintype V] [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (hnonempty : Nonempty V)
    (hcover : ∀ u : V, ∀ j, j ≤ h → ∃ v, lane v = lane u ∧ pos v = j) :
    ∃ G : SimpleGraph V, G.Connected ∧
      ∀ u v : V, (G.dist u v : ℝ) =
        if u = v then (0 : ℝ) else max 1 (ThetaMetric.dist h lane pos u v) := by
  let G := thetaGraph h lane pos
  have hpre : G.Preconnected := by
    intro u v
    obtain ⟨p, _⟩ := exists_walk_le h lane pos hpos hcover
      (natDist h lane pos u v) u v rfl
    exact ⟨p⟩
  have hconn : G.Connected := ⟨hpre⟩
  refine ⟨G, hconn, ?_⟩
  intro u v
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.dist_self]
  · obtain ⟨p, hp⟩ := exists_walk_le h lane pos hpos hcover
      (natDist h lane pos u v) u v rfl
    have hle : G.dist u v ≤ max 1 (natDist h lane pos u v) :=
      le_trans (SimpleGraph.dist_le p) (by simpa [huv] using hp)
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u v
    have hge1 : 1 ≤ G.dist u v := hconn.pos_dist_of_ne huv
    have hged : natDist h lane pos u v ≤ G.dist u v :=
      hq ▸ natDist_le_walk_length h lane pos hpos q
    have hge : max 1 (natDist h lane pos u v) ≤ G.dist u v := max_le hge1 hged
    have heq : G.dist u v = max 1 (natDist h lane pos u v) := le_antisymm hle hge
    rw [if_neg huv, heq, Nat.cast_max, Nat.cast_one, natDist_cast h lane pos hpos u v]

/-- There is a connected simple graph with the graph distance of `ThetaMetric.dist`. -/
theorem exists_graph {V : Type} [Fintype V] [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h)
    (hcover : ∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, lane v = i ∧ pos v = j) :
    ∃ G : SimpleGraph V, G.Connected ∧
      ∀ u v : V, (G.dist u v : ℝ) =
        if u = v then (0 : ℝ) else max 1 (ThetaMetric.dist h lane pos u v) := by
  have hnonempty : Nonempty V := by
    obtain ⟨v, _, _⟩ := hcover 0 0 (Nat.zero_le h)
    exact ⟨v⟩
  exact exists_graph_relative h lane pos hpos hnonempty (fun u => hcover (lane u))

private def collapseLane {V : Type} (lane : V → Fin 3) (v : V) : Fin 3 :=
  if lane v = 2 then 0 else lane v

private theorem natDist_collapse {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (hempty : ∀ v, lane v = 2 → pos v = 0 ∨ pos v = h)
    (u v : V) :
    natDist h (collapseLane lane) pos u v = natDist h lane pos u v := by
  have hup := hpos u
  have hvp := hpos v
  by_cases hu : lane u = 2
  · rcases hempty u hu with hu0 | huh
    · generalize hvEq : lane v = iv
      fin_cases iv <;>
        simp [collapseLane, natDist, hu, hvEq, hu0, Nat.dist]
      all_goals omega
    · generalize hvEq : lane v = iv
      fin_cases iv <;>
        simp [collapseLane, natDist, hu, hvEq, huh, Nat.dist]
      all_goals omega
  · by_cases hv : lane v = 2
    · rcases hempty v hv with hv0 | hvh
      · generalize huEq : lane u = iu
        fin_cases iu <;>
          simp [collapseLane, natDist, huEq, hv, hv0, Nat.dist]
        all_goals omega
      · generalize huEq : lane u = iu
        fin_cases iu <;>
          simp [collapseLane, natDist, huEq, hv, hvh, Nat.dist]
        all_goals omega
    · simp [collapseLane, natDist, hu, hv]

private theorem dist_collapse {V : Type} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h) (hempty : ∀ v, lane v = 2 → pos v = 0 ∨ pos v = h)
    (u v : V) :
    ThetaMetric.dist h (collapseLane lane) pos u v = ThetaMetric.dist h lane pos u v := by
  rw [← natDist_cast h (collapseLane lane) pos hpos,
    ← natDist_cast h lane pos hpos, natDist_collapse h lane pos hpos hempty]

/-- Two complete rails and hub vertices on the third rail realize the same graph metric. -/
theorem exists_graph_two {V : Type} [Fintype V] [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ v, pos v ≤ h)
    (hcover : ∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, lane v = i ∧ pos v = j)
    (hempty : ∀ v, lane v = 2 → pos v = 0 ∨ pos v = h) :
    ∃ G : SimpleGraph V, G.Connected ∧
      ∀ u v : V, (G.dist u v : ℝ) =
        if u = v then (0 : ℝ) else max 1 (ThetaMetric.dist h lane pos u v) := by
  let lane' := collapseLane lane
  have hnonempty : Nonempty V := by
    obtain ⟨v, _, _⟩ := hcover 0 (by decide) 0 (Nat.zero_le h)
    exact ⟨v⟩
  have hrelative : ∀ u : V, ∀ j, j ≤ h → ∃ v, lane' v = lane' u ∧ pos v = j := by
    intro u j hj
    by_cases hu : lane u = 2
    · obtain ⟨v, hv, hp⟩ := hcover 0 (by decide) j hj
      exact ⟨v, by simp [lane', collapseLane, hu, hv], hp⟩
    · obtain ⟨v, hv, hp⟩ := hcover (lane u) hu j hj
      exact ⟨v, by simp [lane', collapseLane, hu, hv], hp⟩
  rcases exists_graph_relative h lane' pos hpos hnonempty hrelative with
    ⟨G, hconn, hdist⟩
  refine ⟨G, hconn, ?_⟩
  intro u v
  rw [hdist, show ThetaMetric.dist h lane' pos u v = ThetaMetric.dist h lane pos u v from
    dist_collapse h lane pos hpos hempty u v]

#print axioms exists_graph
#print axioms exists_graph_two

end ThetaGraph
