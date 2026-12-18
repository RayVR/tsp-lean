import ZigzagConnector
import PathSubtour
import CutObjectives

/-!
# The three-rail subtour point

Each rail edge has weight one. Each edge in the two endpoint triangles
has weight one half.
-/

namespace RailMixture

open Finset FractionalCuts CutObjectives TSPRealTours
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The first vertex of a nonempty rail. -/
def H (r : V) (L : Fin 3 → List V) (i : Fin 3) : V := (L i).headD r

/-- The last vertex of a nonempty rail. -/
def D (r : V) (L : Fin 3 → List V) (i : Fin 3) : V := (L i).getLast?.getD r

/-- The cost represented by the three-rail subtour point. -/
def railValue (r : V) (c : V → V → ℝ) (L : Fin 3 → List V) : ℝ :=
  (∑ i, line c (L i)) +
    (c (H r L 0) (H r L 1) + c (H r L 0) (H r L 2) + c (H r L 1) (H r L 2) +
      c (D r L 0) (D r L 1) + c (D r L 0) (D r L 2) + c (D r L 1) (D r L 2)) / 2

private def pathPart (L : Fin 3 → List V) (u v : V) : ℝ :=
  ∑ i, PathSubtour.listWeight (L i) u v

private def capPart (r : V) (L : Fin 3 → List V) (u v : V) : ℝ :=
  (PathSubtour.edgeWeight (H r L 0) (H r L 1) u v +
    PathSubtour.edgeWeight (H r L 0) (H r L 2) u v +
    PathSubtour.edgeWeight (H r L 1) (H r L 2) u v +
    PathSubtour.edgeWeight (D r L 0) (D r L 1) u v +
    PathSubtour.edgeWeight (D r L 0) (D r L 2) u v +
    PathSubtour.edgeWeight (D r L 1) (D r L 2) u v) / 2

private def point (r : V) (L : Fin 3 → List V) : V → V → ℝ :=
  pathPart L + capPart r L

private def component (L : Fin 3 → List V) (v : V) : Fin 3 :=
  if h : ∃ i, v ∈ L i then Classical.choose h else 0

omit [Fintype V] [DecidableEq V] in
private theorem rail_nodup {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (i : Fin 3) : (L i).Nodup := by
  fin_cases i <;> simp only [List.nodup_append] at hall ⊢ <;> tauto

omit [Fintype V] [DecidableEq V] in
private theorem rails_disjoint {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) {i j : Fin 3} (hij : i ≠ j)
    {v : V} (hi : v ∈ L i) : v ∉ L j := by
  simp only [List.nodup_append] at hall
  fin_cases i <;> fin_cases j <;> simp_all [List.Disjoint] <;> aesop

omit [Fintype V] in
private theorem component_eq {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) {i : Fin 3} {v : V} (hv : v ∈ L i) :
    component L v = i := by
  have hex : ∃ j, v ∈ L j := ⟨i, hv⟩
  rw [component, dif_pos hex]
  by_contra hne
  exact rails_disjoint hall hne (Classical.choose_spec hex) hv

omit [Fintype V] in
private theorem mem_iff_component {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2)
    (i : Fin 3) (v : V) : v ∈ L i ↔ component L v = i := by
  constructor
  · exact component_eq hall
  · intro h
    have hv : ∃ j, v ∈ L j := by
      by_cases h0 : v ∈ L 0
      · exact ⟨0, h0⟩
      by_cases h1 : v ∈ L 1
      · exact ⟨1, h1⟩
      exact ⟨2, by simpa [h0, h1] using hcover v⟩
    obtain ⟨j, hj⟩ := hv
    have hc := component_eq hall hj
    have hji : j = i := hc.symm.trans h
    rwa [hji] at hj

omit [Fintype V] [DecidableEq V] in
private theorem rail_ne_nil {L : Fin 3 → List V} (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) : L i ≠ [] := by
  intro h
  have := hL i
  simp [h] at this

omit [Fintype V] [DecidableEq V] in
private theorem H_eq_head (r : V) (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) : H r L i = (L i).head (rail_ne_nil hL i) := by
  obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil (rail_ne_nil hL i)
  simp [H, h]

omit [Fintype V] [DecidableEq V] in
private theorem D_eq_last (r : V) (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) : D r L i = (L i).getLast (rail_ne_nil hL i) := by
  rw [D, List.getLast?_eq_getLast_of_ne_nil (rail_ne_nil hL i)]
  simp

omit [Fintype V] [DecidableEq V] in
private theorem H_mem (r : V) (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) : H r L i ∈ L i := by
  rw [H_eq_head r L hL]
  exact List.head_mem _

omit [Fintype V] [DecidableEq V] in
private theorem D_mem (r : V) (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) : D r L i ∈ L i := by
  rw [D_eq_last r L hL]
  exact List.getLast_mem _

omit [Fintype V] [DecidableEq V] in
private theorem H_ne_D (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) : H r L i ≠ D r L i := by
  rw [H_eq_head r L hL, D_eq_last r L hL]
  intro h
  have hn := rail_nodup hall i
  have hlen := hL i
  cases hLi : L i with
  | nil => simp [hLi] at hlen
  | cons a t =>
      cases t with
      | nil => simp [hLi] at hlen
      | cons b t =>
          simp only [hLi, List.head_cons] at h
          have ha : a ∉ b :: t := (List.nodup_cons.mp (hLi ▸ hn)).1
          exact ha (h ▸ List.getLast_mem (List.cons_ne_nil b t))

omit [Fintype V] [DecidableEq V] in
private theorem endpoints_ne (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (hL : ∀ i, 2 ≤ (L i).length)
    {i j : Fin 3} (hij : i ≠ j) (s t : Bool) :
    (if s then H r L i else D r L i) ≠ (if t then H r L j else D r L j) := by
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte, if_true] <;>
    intro h
  · exact rails_disjoint hall hij (D_mem r L hL i) (h ▸ D_mem r L hL j)
  · exact rails_disjoint hall hij (D_mem r L hL i) (h ▸ H_mem r L hL j)
  · exact rails_disjoint hall hij (H_mem r L hL i) (h ▸ D_mem r L hL j)
  · exact rails_disjoint hall hij (H_mem r L hL i) (h ▸ H_mem r L hL j)

private theorem edgeWeight_row {u v x : V} (huv : u ≠ v) :
    ∑ y, PathSubtour.edgeWeight u v x y =
      if x = u then 1 else if x = v then 1 else 0 := by
  by_cases hxu : x = u
  · subst x
    rw [Finset.sum_eq_single v]
    · simp [PathSubtour.edgeWeight, huv]
    · intro y _ hyv
      simp [PathSubtour.edgeWeight, hyv, huv]
    · simp
  by_cases hxv : x = v
  · subst x
    rw [Finset.sum_eq_single u]
    · simp [PathSubtour.edgeWeight, huv, Ne.symm huv]
    · intro y _ hyu
      simp [PathSubtour.edgeWeight, hyu, huv, Ne.symm huv]
    · simp
  rw [Finset.sum_eq_zero]
  · simp [hxu, hxv]
  · intro y _
    simp [PathSubtour.edgeWeight, hxu, hxv]

private theorem objective_edgeWeight {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a)
    {u v : V} (huv : u ≠ v) : objective c (PathSubtour.edgeWeight u v) = c u v := by
  have heq : PathSubtour.edgeWeight u v = edgeInd u v := by
    funext a b
    unfold PathSubtour.edgeWeight edgeInd
    have hvu := Ne.symm huv
    by_cases h1 : a = u ∧ b = v <;> by_cases h2 : a = v ∧ b = u <;>
      simp [h1, h2] <;> simp_all
  rw [heq]
  exact objective_edgeInd hc u v

omit [DecidableEq V] in
private theorem objective_point_add (c x y : V → V → ℝ) :
    objective c (x + y) = objective c x + objective c y := by
  unfold objective
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq V] in
private theorem objective_point_smul (c x : V → V → ℝ) (t : ℝ) :
    objective c (fun u v => t * x u v) = t * objective c x := by
  unfold objective
  simp_rw [show ∀ u v, c u v * (t * x u v) = t * (c u v * x u v) by
    intro u v; ring]
  simp only [← Finset.mul_sum]
  ring

private theorem objective_listWeight {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a) :
    ∀ K : List V, K.Nodup → objective c (PathSubtour.listWeight K) = line c K
  | [], _ => by simp [PathSubtour.listWeight, line, objective]
  | [_], _ => by simp [PathSubtour.listWeight, line, objective]
  | a :: b :: K, hn => by
      have hab : a ≠ b := by
        intro h
        subst b
        exact (List.nodup_cons.mp hn).1 List.mem_cons_self
      rw [show PathSubtour.listWeight (a :: b :: K) =
        PathSubtour.edgeWeight a b + PathSubtour.listWeight (b :: K) from rfl]
      rw [objective_point_add, objective_edgeWeight hc hab,
        objective_listWeight hc (b :: K) (List.nodup_cons.mp hn).2]
      rfl

private theorem objective_pathPart {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a)
    {L : Fin 3 → List V} (hall : (L 0 ++ L 1 ++ L 2).Nodup) :
    objective c (pathPart L) = ∑ i, line c (L i) := by
  calc
    objective c (pathPart L) = ∑ i, objective c (PathSubtour.listWeight (L i)) := by
      unfold pathPart objective
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      calc
        (∑ u : V, ∑ v : V, ∑ i : Fin 3,
            c u v * PathSubtour.listWeight (L i) u v) =
            ∑ u : V, ∑ i : Fin 3, ∑ v : V,
              c u v * PathSubtour.listWeight (L i) u v := by
                exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ i : Fin 3, ∑ u : V, ∑ v : V,
              c u v * PathSubtour.listWeight (L i) u v := Finset.sum_comm
    _ = ∑ i, line c (L i) := by
      exact Finset.sum_congr rfl fun i _ => objective_listWeight hc (L i) (rail_nodup hall i)

private theorem objective_capPart {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a)
    (r : V) (L : Fin 3 → List V) (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hL : ∀ i, 2 ≤ (L i).length) :
    objective c (capPart r L) =
      (c (H r L 0) (H r L 1) + c (H r L 0) (H r L 2) + c (H r L 1) (H r L 2) +
        c (D r L 0) (D r L 1) + c (D r L 0) (D r L 2) + c (D r L 1) (D r L 2)) / 2 := by
  let eHH01 := PathSubtour.edgeWeight (H r L 0) (H r L 1)
  let eHH02 := PathSubtour.edgeWeight (H r L 0) (H r L 2)
  let eHH12 := PathSubtour.edgeWeight (H r L 1) (H r L 2)
  let eDD01 := PathSubtour.edgeWeight (D r L 0) (D r L 1)
  let eDD02 := PathSubtour.edgeWeight (D r L 0) (D r L 2)
  let eDD12 := PathSubtour.edgeWeight (D r L 1) (D r L 2)
  have hform : capPart r L = fun u v => (1 / 2 : ℝ) *
      (((((eHH01 + eHH02) + eHH12) + eDD01) + eDD02) + eDD12) u v := by
    funext u v
    simp [capPart, eHH01, eHH02, eHH12, eDD01, eDD02, eDD12, Pi.add_apply]
    ring
  rw [hform, objective_point_smul]
  repeat' rw [objective_point_add]
  rw [show objective c eHH01 = c (H r L 0) (H r L 1) from
    objective_edgeWeight hc (endpoints_ne r L hall hL (by decide) true true)]
  rw [show objective c eHH02 = c (H r L 0) (H r L 2) from
    objective_edgeWeight hc (endpoints_ne r L hall hL (by decide) true true)]
  rw [show objective c eHH12 = c (H r L 1) (H r L 2) from
    objective_edgeWeight hc (endpoints_ne r L hall hL (by decide) true true)]
  rw [show objective c eDD01 = c (D r L 0) (D r L 1) from
    objective_edgeWeight hc (endpoints_ne r L hall hL (by decide) false false)]
  rw [show objective c eDD02 = c (D r L 0) (D r L 2) from
    objective_edgeWeight hc (endpoints_ne r L hall hL (by decide) false false)]
  rw [show objective c eDD12 = c (D r L 1) (D r L 2) from
    objective_edgeWeight hc (endpoints_ne r L hall hL (by decide) false false)]
  ring

omit [Fintype V] in
private theorem listWeight_chain : ∀ K : List V, K.Nodup →
    K.Chain' (fun u v => 1 ≤ PathSubtour.listWeight K u v)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: K, hn => by
      rw [List.chain'_cons]
      constructor
      · simp only [PathSubtour.listWeight]
        have hab : PathSubtour.edgeWeight a b a b = 1 := by
          simp [PathSubtour.edgeWeight]
        rw [hab]
        exact le_add_of_nonneg_right (PathSubtour.listWeight_nonneg (b :: K) a b)
      · have ih := listWeight_chain (b :: K) (List.nodup_cons.mp hn).2
        exact ih.imp fun u v huv => by
          dsimp only [PathSubtour.listWeight]
          exact huv.trans (le_add_of_nonneg_left (by
            unfold PathSubtour.edgeWeight
            split <;> norm_num))

private theorem listWeight_row (r u : V) : ∀ K : List V, K.Nodup → K ≠ [] →
    ∑ v, PathSubtour.listWeight K u v =
      (if u ∈ K then 2 else 0) - (if u = K.headD r then 1 else 0) -
        (if u = K.getLast?.getD r then 1 else 0)
  | [], _, hne => (hne rfl).elim
  | [a], _, _ => by
      by_cases h : u = a
      · subst u
        norm_num [PathSubtour.listWeight]
      · simp [PathSubtour.listWeight, h]
  | a :: b :: K, hn, _ => by
      have hab : a ≠ b := by
        intro h
        subst b
        exact (List.nodup_cons.mp hn).1 List.mem_cons_self
      have ha : a ∉ b :: K := (List.nodup_cons.mp hn).1
      have htail := listWeight_row r u (b :: K) (List.nodup_cons.mp hn).2 (by simp)
      simp only [PathSubtour.listWeight, Finset.sum_add_distrib, htail]
      rw [edgeWeight_row hab]
      by_cases hua : u = a
      · subst u
        simp [ha, hab]
        ring
      by_cases hut : u ∈ b :: K
      · have hlast_ne : u = (b :: K).getLast?.getD r ↔
            u = (a :: b :: K).getLast?.getD r := by simp
        simp [hua, hut, hlast_ne]
        ring
      · simp [hua, hut]
        ring

private theorem pathPart_row (r u : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2) (hL : ∀ i, 2 ≤ (L i).length) :
    ∑ v, pathPart L u v =
      2 - (if u = H r L (component L u) then 1 else 0) -
        (if u = D r L (component L u) then 1 else 0) := by
  unfold pathPart
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (component L u)]
  · rw [listWeight_row r u (L (component L u))
      (rail_nodup hall _) (rail_ne_nil hL _)]
    simp [H, D, mem_iff_component hall hcover]
  · intro i _ hi
    rw [Finset.sum_eq_zero]
    intro v _
    apply PathSubtour.listWeight_eq_zero_of_not_mem
    left
    rw [mem_iff_component hall hcover]
    exact Ne.symm hi
  · simp

private theorem capPart_row (r u : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hL : ∀ i, 2 ≤ (L i).length) :
    ∑ v, capPart r L u v =
      (if u = H r L (component L u) then 1 else 0) +
        (if u = D r L (component L u) then 1 else 0) := by
  have hHH01 : H r L 0 ≠ H r L 1 := endpoints_ne r L hall hL (by decide) true true
  have hHH02 : H r L 0 ≠ H r L 2 := endpoints_ne r L hall hL (by decide) true true
  have hHH12 : H r L 1 ≠ H r L 2 := endpoints_ne r L hall hL (by decide) true true
  have hDD01 : D r L 0 ≠ D r L 1 := endpoints_ne r L hall hL (by decide) false false
  have hDD02 : D r L 0 ≠ D r L 2 := endpoints_ne r L hall hL (by decide) false false
  have hDD12 : D r L 1 ≠ D r L 2 := endpoints_ne r L hall hL (by decide) false false
  have hHD01 : H r L 0 ≠ D r L 1 := endpoints_ne r L hall hL (by decide) true false
  have hHD02 : H r L 0 ≠ D r L 2 := endpoints_ne r L hall hL (by decide) true false
  have hHD10 : H r L 1 ≠ D r L 0 := endpoints_ne r L hall hL (by decide) true false
  have hHD12 : H r L 1 ≠ D r L 2 := endpoints_ne r L hall hL (by decide) true false
  have hHD20 : H r L 2 ≠ D r L 0 := endpoints_ne r L hall hL (by decide) true false
  have hHD21 : H r L 2 ≠ D r L 1 := endpoints_ne r L hall hL (by decide) true false
  unfold capPart
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib,
    edgeWeight_row hHH01, edgeWeight_row hHH02, edgeWeight_row hHH12,
    edgeWeight_row hDD01, edgeWeight_row hDD02, edgeWeight_row hDD12]
  generalize hk : component L u = k
  have hH_ne (i : Fin 3) (hik : i ≠ k) : u ≠ H r L i := by
    intro h
    apply hik
    calc
      i = component L (H r L i) := (component_eq hall (H_mem r L hL i)).symm
      _ = component L u := congrArg (component L) h.symm
      _ = k := hk
  have hD_ne (i : Fin 3) (hik : i ≠ k) : u ≠ D r L i := by
    intro h
    apply hik
    calc
      i = component L (D r L i) := (component_eq hall (D_mem r L hL i)).symm
      _ = component L u := congrArg (component L) h.symm
      _ = k := hk
  fin_cases k
  · have hH1 := hH_ne 1 (by decide)
    have hH2 := hH_ne 2 (by decide)
    have hD1 := hD_ne 1 (by decide)
    have hD2 := hD_ne 2 (by decide)
    have hHD0 := H_ne_D r L hall hL 0
    by_cases hH0 : u = H r L 0
    · by_cases hD0 : u = D r L 0
      · exact (H_ne_D r L hall hL 0 (hH0.symm.trans hD0)).elim
      · simp [hk, hH0, hD0, hH1, hH2, hD1, hD2, hHD0, hHH01, hHH02,
          hHD01, hHD02, Ne.symm hHD0]
    · by_cases hD0 : u = D r L 0 <;>
        simp [hk, hH0, hD0, hH1, hH2, hD1, hD2, hHD0, hHD10, hHD20,
          hDD01, hDD02, Ne.symm hHD0, Ne.symm hHD10, Ne.symm hHD20]
  · have hH0 := hH_ne 0 (by decide)
    have hH2 := hH_ne 2 (by decide)
    have hD0 := hD_ne 0 (by decide)
    have hD2 := hD_ne 2 (by decide)
    have hHD1 := H_ne_D r L hall hL 1
    by_cases hH1 : u = H r L 1
    · by_cases hD1 : u = D r L 1
      · exact (H_ne_D r L hall hL 1 (hH1.symm.trans hD1)).elim
      · simp [hk, hH0, hH1, hH2, hD0, hD1, hD2, hHD1, hHH01, hHH12,
          hHD10, hHD12, Ne.symm hHH01, Ne.symm hHD1]
    · by_cases hD1 : u = D r L 1 <;>
        simp [hk, hH0, hH1, hH2, hD0, hD1, hD2, hHD1, hHD01, hHD21,
          hDD01, hDD12, Ne.symm hHD1, Ne.symm hHD01, Ne.symm hHD21, Ne.symm hDD01]
  · have hH0 := hH_ne 0 (by decide)
    have hH1 := hH_ne 1 (by decide)
    have hD0 := hD_ne 0 (by decide)
    have hD1 := hD_ne 1 (by decide)
    have hHD2 := H_ne_D r L hall hL 2
    by_cases hH2 : u = H r L 2
    · by_cases hD2 : u = D r L 2
      · exact (H_ne_D r L hall hL 2 (hH2.symm.trans hD2)).elim
      · simp [hk, hH0, hH1, hH2, hD0, hD1, hD2, hHD2, hHH02, hHH12,
          hHD20, hHD21, Ne.symm hHH02, Ne.symm hHH12]
    · by_cases hD2 : u = D r L 2 <;>
        simp [hk, hH0, hH1, hH2, hD0, hD1, hD2, hHD2, hHD02, hHD12,
          hDD02, hDD12, Ne.symm hHD2, Ne.symm hHD02, Ne.symm hHD12, Ne.symm hDD02,
          Ne.symm hDD12]

omit [Fintype V] in
private theorem edgeWeight_nonneg (a b u v : V) :
    0 ≤ PathSubtour.edgeWeight a b u v := by
  unfold PathSubtour.edgeWeight
  split <;> norm_num

omit [Fintype V] in
private theorem edgeWeight_symm (a b u v : V) :
    PathSubtour.edgeWeight a b u v = PathSubtour.edgeWeight a b v u := by
  unfold PathSubtour.edgeWeight
  apply if_congr
  · tauto
  · rfl
  · rfl

omit [Fintype V] in
private theorem pathPart_nonneg (L : Fin 3 → List V) (u v : V) :
    0 ≤ pathPart L u v := by
  exact Finset.sum_nonneg fun i _ => PathSubtour.listWeight_nonneg (L i) u v

omit [Fintype V] in
private theorem pathPart_symm (L : Fin 3 → List V) (u v : V) :
    pathPart L u v = pathPart L v u := by
  exact Finset.sum_congr rfl fun i _ => PathSubtour.listWeight_symm (L i) u v

omit [Fintype V] in
private theorem pathPart_diag (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (u : V) : pathPart L u u = 0 := by
  unfold pathPart
  exact Finset.sum_eq_zero fun i _ => PathSubtour.listWeight_diag (L i) (rail_nodup hall i) u

omit [Fintype V] in
private theorem capPart_nonneg (r : V) (L : Fin 3 → List V) (u v : V) :
    0 ≤ capPart r L u v := by
  unfold capPart
  apply div_nonneg
  · repeat' apply add_nonneg
    all_goals exact edgeWeight_nonneg _ _ _ _
  · norm_num

omit [Fintype V] in
private theorem capPart_symm (r : V) (L : Fin 3 → List V) (u v : V) :
    capPart r L u v = capPart r L v u := by
  unfold capPart
  simp only [edgeWeight_symm]

omit [Fintype V] in
private theorem capPart_diag (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (hL : ∀ i, 2 ≤ (L i).length) (u : V) :
    capPart r L u u = 0 := by
  have hHH01 : H r L 0 ≠ H r L 1 := endpoints_ne r L hall hL (by decide) true true
  have hHH02 : H r L 0 ≠ H r L 2 := endpoints_ne r L hall hL (by decide) true true
  have hHH12 : H r L 1 ≠ H r L 2 := endpoints_ne r L hall hL (by decide) true true
  have hDD01 : D r L 0 ≠ D r L 1 := endpoints_ne r L hall hL (by decide) false false
  have hDD02 : D r L 0 ≠ D r L 2 := endpoints_ne r L hall hL (by decide) false false
  have hDD12 : D r L 1 ≠ D r L 2 := endpoints_ne r L hall hL (by decide) false false
  have edge_diag {a b : V} (hab : a ≠ b) : PathSubtour.edgeWeight a b u u = 0 := by
    unfold PathSubtour.edgeWeight
    rw [if_neg]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab rfl
  simp [capPart, edge_diag hHH01, edge_diag hHH02, edge_diag hHH12,
    edge_diag hDD01, edge_diag hDD02, edge_diag hDD12]

omit [Fintype V] in
private theorem point_nonneg (r : V) (L : Fin 3 → List V) (u v : V) :
    0 ≤ point r L u v := add_nonneg (pathPart_nonneg L u v) (capPart_nonneg r L u v)

omit [Fintype V] in
private theorem point_symm (r : V) (L : Fin 3 → List V) (u v : V) :
    point r L u v = point r L v u := by
  simp only [point, Pi.add_apply, pathPart_symm L u v, capPart_symm r L u v]

omit [Fintype V] in
private theorem point_diag (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (hL : ∀ i, 2 ≤ (L i).length) (u : V) :
    point r L u u = 0 := by
  simp [point, pathPart_diag L hall u, capPart_diag r L hall hL u]

private theorem point_row (r u : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2) (hL : ∀ i, 2 ≤ (L i).length) :
    ∑ v, point r L u v = 2 := by
  simp only [point, Pi.add_apply, Finset.sum_add_distrib]
  rw [pathPart_row r u L hall hcover hL, capPart_row r u L hall hL]
  ring

private theorem point_degree (r u : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2) (hL : ∀ i, 2 ≤ (L i).length) :
    degree (point r L) u = 2 := by
  simp only [degree, cutWeight, crossWeight, Finset.sum_singleton]
  calc
    ∑ v ∈ {u}ᶜ, point r L u v = ∑ v ∈ Finset.univ.erase u, point r L u v := by
      apply Finset.sum_congr
      · ext v
        simp [eq_comm]
      · simp
    _ = ∑ v, point r L u v := by
      rw [← Finset.add_sum_erase Finset.univ (fun v => point r L u v) (Finset.mem_univ u),
        point_diag r L hall hL u, zero_add]
    _ = 2 := point_row r u L hall hcover hL

omit [Fintype V] in
private theorem pathPart_chain (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (i : Fin 3) :
    (L i).Chain' (fun u v => 1 ≤ pathPart L u v) := by
  refine (listWeight_chain (L i) (rail_nodup hall i)).imp fun u v huv => huv.trans ?_
  unfold pathPart
  exact Finset.single_le_sum
    (fun j _ => PathSubtour.listWeight_nonneg (L j) u v) (Finset.mem_univ i)

omit [Fintype V] in
private theorem capPart_support (r : V) (L : Fin 3 → List V) {u v : V}
    (huv : capPart r L u v ≠ 0) : PathSubtour.IsEndpoint (H r L) (D r L) u := by
  by_contra hu
  simp only [PathSubtour.IsEndpoint, not_exists, not_or] at hu
  have hH : ∀ i, u ≠ H r L i := fun i h => (hu i).1 h
  have hD : ∀ i, u ≠ D r L i := fun i h => (hu i).2 h
  apply huv
  simp [capPart, PathSubtour.edgeWeight, hH, hD]

private theorem triangle_cut (g : Fin 3 → Bool) (hg : PathSubtour.Nonconstant g) :
    (if g 0 ≠ g 1 then (1 : ℝ) else 0) + (if g 0 ≠ g 2 then 1 else 0) +
      (if g 1 ≠ g 2 then 1 else 0) = 2 := by
  rcases hg with ⟨i, j, hij⟩
  fin_cases i <;> fin_cases j <;>
    cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2 <;> simp_all <;> norm_num

omit [DecidableEq V] in
private theorem cut_smul (t : ℝ) (x : V → V → ℝ) (f : V → Bool) :
    PathSubtour.cut (fun u v => t * x u v) f = t * PathSubtour.cut x f := by
  unfold PathSubtour.cut
  simp_rw [show ∀ u v, (if f u ≠ f v then t * x u v else 0) =
      t * (if f u ≠ f v then x u v else 0) by intro u v; split_ifs <;> simp]
  simp only [← Finset.mul_sum]
  ring

private theorem capPart_component_cut (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (hL : ∀ i, 2 ≤ (L i).length)
    (g : Fin 3 → Bool) (hg : PathSubtour.Nonconstant g) :
    2 ≤ PathSubtour.cut (capPart r L) (g ∘ component L) := by
  have hcH (i : Fin 3) : component L (H r L i) = i := component_eq hall (H_mem r L hL i)
  have hcD (i : Fin 3) : component L (D r L i) = i := component_eq hall (D_mem r L hL i)
  have hform : capPart r L = fun u v => (1 / 2 : ℝ) *
      (((((PathSubtour.edgeWeight (H r L 0) (H r L 1) +
        PathSubtour.edgeWeight (H r L 0) (H r L 2)) +
        PathSubtour.edgeWeight (H r L 1) (H r L 2)) +
        PathSubtour.edgeWeight (D r L 0) (D r L 1)) +
        PathSubtour.edgeWeight (D r L 0) (D r L 2)) +
        PathSubtour.edgeWeight (D r L 1) (D r L 2)) u v := by
    funext u v
    simp [capPart, Pi.add_apply]
    ring
  rw [hform, cut_smul]
  repeat' rw [PathSubtour.cut_add]
  simp only [PathSubtour.cut_edgeWeight, Function.comp_apply, hcH, hcD]
  rw [triangle_cut g hg]
  linarith [triangle_cut g hg]

theorem exists_point (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = railValue r c L := by
  let x := point r L
  have hx_symm : ∀ u v, x u v = x v u := point_symm r L
  have hx_diag : ∀ u, x u u = 0 := point_diag r L hall hL
  have hx_nonneg : ∀ u v, 0 ≤ x u v := point_nonneg r L
  have hx_degree : ∀ u, degree x u = 2 := fun u => point_degree r u L hall hcover hL
  have hcap_H (i : Fin 3) : ∑ v, capPart r L (H r L i) v = 1 := by
    rw [capPart_row r (H r L i) L hall hL, component_eq hall (H_mem r L hL i)]
    simp [H_ne_D r L hall hL i]
  have hcap_D (i : Fin 3) : ∑ v, capPart r L (D r L i) v = 1 := by
    rw [capPart_row r (D r L i) L hall hL, component_eq hall (D_mem r L hL i)]
    simp [H_ne_D r L hall hL i, Ne.symm (H_ne_D r L hall hL i)]
  have hpath_cut : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      2 ≤ PathSubtour.cut x f := by
    intro f hf
    exact PathSubtour.two_le_cut_add_of_paths
      (pathPart_nonneg L) (pathPart_symm L)
      (rail_ne_nil hL) (rail_nodup hall)
      (fun i => (H_eq_head r L hL i).symm)
      (fun i => (D_eq_last r L hL i).symm)
      (mem_iff_component hall hcover) (pathPart_chain L hall)
      (capPart_nonneg r L) (capPart_symm r L) (fun u v h => capPart_support r L h)
      hcap_H hcap_D (capPart_component_cut r L hall hL) (by decide) f hf
  have hx_subtour : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ cutWeight x S := by
    intro S hSne hSproper
    let f : V → Bool := fun u => decide (u ∈ S)
    obtain ⟨u, hu⟩ := hSne
    have hout : ∃ v, v ∉ S := by
      by_contra! h
      exact hSproper (Finset.eq_univ_of_forall h)
    obtain ⟨v, hv⟩ := hout
    have hf : PathSubtour.Nonconstant f := by
      exact ⟨u, v, by simp [f, hu, hv]⟩
    have hcut := hpath_cut f hf
    have heq : PathSubtour.cut x f = cutWeight x S := by
      rw [← objective_delta hx_symm S]
      unfold PathSubtour.cut objective
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [f, delta]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
    rwa [heq] at hcut
  refine ⟨x, ⟨hx_symm, hx_diag, hx_nonneg, hx_degree, hx_subtour⟩, ?_⟩
  intro c hc
  change objective c (point r L) = railValue r c L
  rw [show point r L = pathPart L + capPart r L from rfl, objective_point_add,
    objective_pathPart hc hall, objective_capPart hc r L hall hL]
  rfl

#print axioms RailMixture.exists_point

end

end RailMixture
