import ZigzagConnector
import PathSubtour
import CutObjectives

/-!
# Unit paths with cap edges

Each path has weight one. The cap edges have weight one half.
Each cut of complete paths needs four or more cap edges.
-/

namespace RailMixture

open Finset FractionalCuts CutObjectives TSPRealTours
open scoped BigOperators

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Nonempty I]

def H (r : V) (L : I → List V) (i : I) : V := (L i).headD r

def D (r : V) (L : I → List V) (i : I) : V := (L i).getLast?.getD r

/-- The endpoint for a specified incidence of a rail. -/
def tip (r : V) (L : I → List V) (p : I → Bool) (i : I) : V :=
  if p i then D r L i else H r L i

def railValue (r : V) (c : V → V → ℝ) (L : Fin 3 → List V) : ℝ :=
  (∑ i, line c (L i)) +
    (c (H r L 0) (H r L 1) + c (H r L 0) (H r L 2) + c (H r L 1) (H r L 2) +
      c (D r L 0) (D r L 1) + c (D r L 0) (D r L 2) + c (D r L 1) (D r L 2)) / 2

def cycleValue (r : V) (c : V → V → ℝ) (L : I → List V)
    (A B : Equiv.Perm I) : ℝ :=
  (∑ i, line c (L i)) +
    ((∑ i, c (H r L i) (H r L (A i))) +
      (∑ i, c (D r L i) (D r L (B i)))) / 2

/-- Each cap incidence selects its endpoint before contraction. -/
def portValue (r : V) (c : V → V → ℝ) (L : I → List V)
    (A B : Equiv.Perm I) (p q s t : I → Bool) : ℝ :=
  (∑ i, line c (L i)) +
    ((∑ i, c (tip r L p i) (tip r L q (A i))) +
      (∑ i, c (tip r L s i) (tip r L t (B i)))) / 2

private def pathPart (L : I → List V) (u v : V) : ℝ :=
  ∑ i, PathSubtour.listWeight (L i) u v

private def capPart (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool) (u v : V) : ℝ :=
  ((∑ i, PathSubtour.edgeWeight (tip r L p i) (tip r L q (A i)) u v) +
    (∑ i, PathSubtour.edgeWeight (tip r L s i) (tip r L t (B i)) u v)) / 2

private def point (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool) : V → V → ℝ :=
  pathPart L + capPart r L A B p q s t

omit [Fintype V] [DecidableEq V] in
theorem line_of_constant {X : Type} (c : V → V → ℝ) (hz : ∀ x, c x x = 0) (P : X → V) (v : V)
    (l : List X) (h : ∀ x ∈ l, P x = v) : line (fun x y => c (P x) (P y)) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [line, h x (by simp), h y (by simp), hz, zero_add]
      exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

def component (L : I → List V) (v : V) : I :=
  if h : ∃ i, v ∈ L i then Classical.choose h else Classical.choice inferInstance

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem rail_ne_nil {L : I → List V} {n : ℕ} (hL : ∀ i, n.succ ≤ (L i).length)
    (i : I) : L i ≠ [] := by
  intro h
  simpa [h] using hL i

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem H_eq_head (r : V) (L : I → List V) {n : ℕ} (hL : ∀ i, n.succ ≤ (L i).length)
    (i : I) : H r L i = (L i).head (rail_ne_nil hL i) := by
  obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil (rail_ne_nil hL i)
  simp [H, h]

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem D_eq_last (r : V) (L : I → List V) {n : ℕ} (hL : ∀ i, n.succ ≤ (L i).length)
    (i : I) : D r L i = (L i).getLast (rail_ne_nil hL i) := by
  rw [D, List.getLast?_eq_getLast_of_ne_nil (rail_ne_nil hL i)]
  simp

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
theorem H_mem (r : V) (L : I → List V) {n : ℕ} (hL : ∀ i, n.succ ≤ (L i).length)
    (i : I) : H r L i ∈ L i := by
  rw [H_eq_head r L hL]
  exact List.head_mem _

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
theorem D_mem (r : V) (L : I → List V) {n : ℕ} (hL : ∀ i, n.succ ≤ (L i).length)
    (i : I) : D r L i ∈ L i := by
  rw [D_eq_last r L hL]
  exact List.getLast_mem _

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
theorem tip_mem (r : V) (L : I → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (p : I → Bool) (i : I) : tip r L p i ∈ L i := by
  unfold tip
  split
  · exact D_mem r L hL i
  · exact H_mem r L hL i

omit [Fintype V] [DecidableEq I] in
theorem component_eq {L : I → List V}
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j)) {i : I} {v : V} (hv : v ∈ L i) :
    component L v = i := by
  have hex : ∃ j, v ∈ L j := ⟨i, hv⟩
  rw [component, dif_pos hex]
  by_contra hne
  exact hdisj _ _ hne (Classical.choose_spec hex) hv

omit [Fintype V] [DecidableEq I] in
private theorem mem_iff_component {L : I → List V}
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (i : I) (v : V) :
    v ∈ L i ↔ component L v = i := by
  constructor
  · exact component_eq hdisj
  · intro h
    obtain ⟨j, hj⟩ := hcover v
    have hc := component_eq hdisj hj
    rwa [hc.symm.trans h] at hj

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
theorem H_ne_D (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hL : ∀ i, 2 ≤ (L i).length) (i : I) : H r L i ≠ D r L i := by
  rw [H_eq_head r L hL, D_eq_last r L hL]
  intro h
  cases hLi : L i with
  | nil =>
      have hlen := hL i
      simp [hLi] at hlen
  | cons a t =>
      cases t with
      | nil => simpa [hLi] using hL i
      | cons b t =>
          simp only [hLi, List.head_cons] at h
          have ha : a ∉ b :: t := (List.nodup_cons.mp (hLi ▸ hall i)).1
          exact ha (h ▸ List.getLast_mem (List.cons_ne_nil b t))

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem endpoints_ne (r : V) (L : I → List V)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j)) (hL : ∀ i, 2 ≤ (L i).length)
    {i j : I} (hij : i ≠ j) (s t : I → Bool) :
    tip r L s i ≠ tip r L t j := by
  intro h
  exact hdisj _ _ hij (tip_mem r L hL s i) (h ▸ tip_mem r L hL t j)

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

omit [DecidableEq V] in
private theorem objective_add (c x y : V → V → ℝ) :
    objective c (x + y) = objective c x + objective c y := by
  unfold objective
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq V] in
private theorem objective_smul (c x : V → V → ℝ) (t : ℝ) :
    objective c (fun u v => t * x u v) = t * objective c x := by
  unfold objective
  simp_rw [show ∀ u v, c u v * (t * x u v) = t * (c u v * x u v) by
    intro u v; ring]
  simp only [← Finset.mul_sum]
  ring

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
      rw [objective_add, objective_edgeWeight hc hab,
        objective_listWeight hc (b :: K) (List.nodup_cons.mp hn).2]
      rfl

omit [DecidableEq I] [Nonempty I] in
private theorem objective_pathPart {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a)
    (L : I → List V) (hall : ∀ i, (L i).Nodup) :
    objective c (pathPart L) = ∑ i, line c (L i) := by
  calc
    objective c (pathPart L) = ∑ i, objective c (PathSubtour.listWeight (L i)) := by
      unfold pathPart objective
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      calc
        (∑ u : V, ∑ v : V, ∑ i : I,
            c u v * PathSubtour.listWeight (L i) u v) =
            ∑ u : V, ∑ i : I, ∑ v : V,
              c u v * PathSubtour.listWeight (L i) u v := by
                exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ i : I, ∑ u : V, ∑ v : V,
              c u v * PathSubtour.listWeight (L i) u v := Finset.sum_comm
    _ = ∑ i, line c (L i) :=
      Finset.sum_congr rfl fun i _ => objective_listWeight hc (L i) (hall i)

omit [DecidableEq V] [DecidableEq I] [Nonempty I] in
private theorem objective_sum (c : V → V → ℝ) (x : I → V → V → ℝ) :
    objective c (fun u v => ∑ i, x i u v) = ∑ i, objective c (x i) := by
  unfold objective
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  calc
    (∑ u : V, ∑ v : V, ∑ i : I, c u v * x i u v) =
        ∑ u : V, ∑ i : I, ∑ v : V, c u v * x i u v := by
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ i : I, ∑ u : V, ∑ v : V, c u v * x i u v := Finset.sum_comm

omit [DecidableEq I] [Nonempty I] in
private theorem objective_capPart {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a)
    (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) :
    objective c (capPart r L A B p q s t) =
      ((∑ i, c (tip r L p i) (tip r L q (A i))) +
        (∑ i, c (tip r L s i) (tip r L t (B i)))) / 2 := by
  let xH : I → V → V → ℝ := fun i =>
    PathSubtour.edgeWeight (tip r L p i) (tip r L q (A i))
  let xD : I → V → V → ℝ := fun i =>
    PathSubtour.edgeWeight (tip r L s i) (tip r L t (B i))
  have hform : capPart r L A B p q s t = fun u v => (1 / 2 : ℝ) *
      ((fun a b => ∑ i, xH i a b) + (fun a b => ∑ i, xD i a b)) u v := by
    funext u v
    simp [capPart, xH, xD, Pi.add_apply]
    ring
  rw [hform, objective_smul, objective_add, objective_sum, objective_sum]
  have hH : (∑ i, objective c (xH i)) = ∑ i, c (tip r L p i) (tip r L q (A i)) :=
    Finset.sum_congr rfl fun i _ =>
      objective_edgeWeight hc (endpoints_ne r L hdisj hL (Ne.symm (hA i)) p q)
  have hD : (∑ i, objective c (xD i)) = ∑ i, c (tip r L s i) (tip r L t (B i)) :=
    Finset.sum_congr rfl fun i _ =>
      objective_edgeWeight hc (endpoints_ne r L hdisj hL (Ne.symm (hB i)) s t)
  rw [hH, hD]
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
      · exact (listWeight_chain (b :: K) (List.nodup_cons.mp hn).2).imp fun u v huv =>
          huv.trans (le_add_of_nonneg_left (by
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

omit [DecidableEq I] in
private theorem pathPart_row (r u : V) (L : I → List V)
    (hall : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length) :
    ∑ v, pathPart L u v =
      2 - (if u = H r L (component L u) then 1 else 0) -
        (if u = D r L (component L u) then 1 else 0) := by
  unfold pathPart
  rw [Finset.sum_comm, Finset.sum_eq_single (component L u)]
  · rw [listWeight_row r u (L (component L u)) (hall _) (rail_ne_nil hL _)]
    simp [H, D, mem_iff_component hdisj hcover]
  · intro i _ hi
    rw [Finset.sum_eq_zero]
    intro v _
    apply PathSubtour.listWeight_eq_zero_of_not_mem
    left
    rw [mem_iff_component hdisj hcover]
    exact Ne.symm hi
  · simp

omit [Fintype V] [DecidableEq I] in
private theorem endpoint_sum (r : V) (L : I → List V)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length)
    (u : V) (head : Bool) :
    (∑ i, if u = (if head then H r L i else D r L i) then (1 : ℝ) else 0) =
      if u = (if head then H r L (component L u) else D r L (component L u))
      then 1 else 0 := by
  rw [Finset.sum_eq_single (component L u)]
  · intro i _ hi
    rw [if_neg]
    intro h
    apply hi
    have hm : component L
        (if head then H r L i else D r L i) = i := by
      cases head
      · exact component_eq hdisj (D_mem r L hL i)
      · exact component_eq hdisj (H_mem r L hL i)
    simpa [h] using hm.symm
  · simp

omit [DecidableEq I] in
private theorem capPart_row (r u : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (hbal : ∀ (i : I) (g : Bool → ℝ),
      g (p i) + g (q i) + g (s i) + g (t i) = 2 * (g false + g true))
    (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) :
    ∑ v, capPart r L A B p q s t u v =
      (if u = H r L (component L u) then 1 else 0) +
        (if u = D r L (component L u) then 1 else 0) := by
  let w := fun a : V => if u = a then (1 : ℝ) else 0
  have row {a b : V} (hab : a ≠ b) :
      ∑ v, PathSubtour.edgeWeight a b u v = w a + w b := by
    rw [edgeWeight_row hab]
    unfold w
    split_ifs with ha hb
    · exact (hab (ha.symm.trans hb)).elim
    all_goals ring
  have side (K : Equiv.Perm I) (hK : ∀ i, K i ≠ i) (x y : I → Bool) :
      (∑ v, ∑ i, PathSubtour.edgeWeight (tip r L x i) (tip r L y (K i)) u v) =
      (∑ i, w (tip r L x i)) + (∑ i, w (tip r L y i)) := by
    rw [sum_comm]
    have he (i : I) := row (endpoints_ne r L hdisj hL (Ne.symm (hK i)) x y)
    simp_rw [he, sum_add_distrib]
    rw [Equiv.sum_comp K (fun i => w (tip r L y i))]
  have hsum := sum_congr (s₁ := (univ : Finset I)) rfl
    (fun i _ => hbal i (fun b => w (if b then D r L i else H r L i)))
  simp only [Bool.false_eq_true, if_false, if_true, sum_add_distrib, ← mul_sum] at hsum
  have hH : (∑ i, w (H r L i)) = w (H r L (component L u)) := endpoint_sum r L hdisj hL u true
  have hD : (∑ i, w (D r L i)) = w (D r L (component L u)) := endpoint_sum r L hdisj hL u false
  unfold capPart
  rw [← sum_div, sum_add_distrib, side A hA p q, side B hB s t]
  rw [hH, hD] at hsum
  change _ = w (H r L (component L u)) + w (D r L (component L u))
  unfold tip
  linarith only [hsum]

omit [Fintype V] in
private theorem edgeWeight_nonneg (a b u v : V) :
    0 ≤ PathSubtour.edgeWeight a b u v := by
  unfold PathSubtour.edgeWeight
  split <;> norm_num

omit [Fintype V] in
private theorem edgeWeight_symm (a b u v : V) :
    PathSubtour.edgeWeight a b u v = PathSubtour.edgeWeight a b v u := by
  unfold PathSubtour.edgeWeight
  apply if_congr <;> tauto

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem pathPart_nonneg (L : I → List V) (u v : V) :
    0 ≤ pathPart L u v :=
  Finset.sum_nonneg fun i _ => PathSubtour.listWeight_nonneg (L i) u v

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem pathPart_symm (L : I → List V) (u v : V) :
    pathPart L u v = pathPart L v u :=
  Finset.sum_congr rfl fun i _ => PathSubtour.listWeight_symm (L i) u v

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem pathPart_diag (L : I → List V) (hall : ∀ i, (L i).Nodup) (u : V) :
    pathPart L u u = 0 := by
  unfold pathPart
  exact Finset.sum_eq_zero fun i _ => PathSubtour.listWeight_diag (L i) (hall i) u

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem capPart_nonneg (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (u v : V) : 0 ≤ capPart r L A B p q s t u v := by
  unfold capPart
  exact div_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ => edgeWeight_nonneg _ _ _ _)
    (Finset.sum_nonneg fun i _ => edgeWeight_nonneg _ _ _ _)) (by norm_num)

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem capPart_symm (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (u v : V) : capPart r L A B p q s t u v = capPart r L A B p q s t v u := by
  unfold capPart
  simp only [edgeWeight_symm]

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem capPart_diag (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) (u : V) : capPart r L A B p q s t u u = 0 := by
  have edge_diag {a b : V} (hab : a ≠ b) : PathSubtour.edgeWeight a b u u = 0 := by
    unfold PathSubtour.edgeWeight
    rw [if_neg]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab rfl
  unfold capPart
  have hH : (∑ i, PathSubtour.edgeWeight (tip r L p i) (tip r L q (A i)) u u) = 0 :=
    Finset.sum_eq_zero fun i _ => edge_diag
      (endpoints_ne r L hdisj hL (Ne.symm (hA i)) p q)
  have hD : (∑ i, PathSubtour.edgeWeight (tip r L s i) (tip r L t (B i)) u u) = 0 :=
    Finset.sum_eq_zero fun i _ => edge_diag
      (endpoints_ne r L hdisj hL (Ne.symm (hB i)) s t)
  rw [hH, hD]
  norm_num

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem point_nonneg (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool) (u v : V) :
    0 ≤ point r L A B p q s t u v :=
  add_nonneg (pathPart_nonneg L u v) (capPart_nonneg r L A B p q s t u v)

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem point_symm (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool) (u v : V) :
    point r L A B p q s t u v = point r L A B p q s t v u := by
  simp only [point, Pi.add_apply, pathPart_symm L u v, capPart_symm r L A B p q s t u v]

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem point_diag (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (hall : ∀ i, (L i).Nodup) (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) (u : V) : point r L A B p q s t u u = 0 := by
  simp [point, pathPart_diag L hall u, capPart_diag r L A B p q s t hA hB hdisj hL u]

omit [DecidableEq I] in
private theorem point_row (r u : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (hbal : ∀ (i : I) (g : Bool → ℝ),
      g (p i) + g (q i) + g (s i) + g (t i) = 2 * (g false + g true))
    (hall : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i) :
    ∑ v, point r L A B p q s t u v = 2 := by
  simp only [point, Pi.add_apply, Finset.sum_add_distrib]
  rw [pathPart_row r u L hall hdisj hcover hL, capPart_row r u L A B p q s t hbal hA hB hdisj hL]
  ring

omit [DecidableEq I] in
private theorem point_degree (r u : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (hbal : ∀ (i : I) (g : Bool → ℝ),
      g (p i) + g (q i) + g (s i) + g (t i) = 2 * (g false + g true))
    (hall : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i) :
    degree (point r L A B p q s t) u = 2 := by
  simp only [degree, cutWeight, crossWeight, Finset.sum_singleton]
  calc
    ∑ v ∈ {u}ᶜ, point r L A B p q s t u v =
        ∑ v ∈ Finset.univ.erase u, point r L A B p q s t u v := by
      apply Finset.sum_congr
      · ext v
        simp [eq_comm]
      · simp
    _ = ∑ v, point r L A B p q s t u v := by
      rw [← Finset.add_sum_erase Finset.univ (fun v => point r L A B p q s t u v)
        (Finset.mem_univ u), point_diag r L A B p q s t hall hA hB hdisj hL u, zero_add]
    _ = 2 := point_row r u L A B p q s t hbal hall hdisj hcover hL hA hB

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem pathPart_chain (L : I → List V) (hall : ∀ i, (L i).Nodup) (i : I) :
    (L i).Chain' (fun u v => 1 ≤ pathPart L u v) := by
  refine (listWeight_chain (L i) (hall i)).imp fun u v huv => huv.trans ?_
  unfold pathPart
  exact Finset.single_le_sum
    (fun j _ => PathSubtour.listWeight_nonneg (L j) u v) (Finset.mem_univ i)

omit [Fintype V] [DecidableEq I] [Nonempty I] in
private theorem capPart_support (r : V) (L : I → List V) (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    {u v : V} (huv : capPart r L A B p q s t u v ≠ 0) :
    PathSubtour.IsEndpoint (H r L) (D r L) u := by
  by_contra hu
  simp only [PathSubtour.IsEndpoint, not_exists, not_or] at hu
  have hH : ∀ i, u ≠ H r L i := fun i h => (hu i).1 h
  have hD : ∀ i, u ≠ D r L i := fun i h => (hu i).2 h
  apply huv
  have miss (z : I → Bool) (i : I) : u ≠ tip r L z i := by
    unfold tip
    split <;> [exact hD i; exact hH i]
  simp [capPart, PathSubtour.edgeWeight, miss]

omit [Fintype V] [DecidableEq V] [DecidableEq I] [Nonempty I] in
theorem transition_two (A : Equiv.Perm I) (g : I → Bool)
    (h : ∃ i, g i ≠ g (A i)) :
    2 ≤ ∑ i, if g i ≠ g (A i) then (1 : ℝ) else 0 := by
  let down : I → ℝ := fun i => if g i = true ∧ g (A i) = false then 1 else 0
  let up : I → ℝ := fun i => if g i = false ∧ g (A i) = true then 1 else 0
  have hpoint (i : I) :
      down i - up i = (if g i = true then 1 else 0) -
        (if g (A i) = true then 1 else 0) := by
    cases gi : g i <;> cases gAi : g (A i) <;> simp [down, up, gi, gAi]
  have hbalance : (∑ i, down i) = ∑ i, up i := by
    have hzero : (∑ i, (down i - up i)) = 0 := by
      simp_rw [hpoint]
      rw [Finset.sum_sub_distrib]
      rw [Equiv.sum_comp A (fun i => if g i = true then (1 : ℝ) else 0)]
      ring
    rw [Finset.sum_sub_distrib] at hzero
    linarith
  obtain ⟨i, hi⟩ := h
  have hdown : 1 ≤ ∑ j, down j := by
    by_cases gi : g i = true
    · calc
        1 = down i := by simp [down, gi, show g (A i) = false by cases h : g (A i) <;> simp_all]
        _ ≤ ∑ j, down j := Finset.single_le_sum
          (fun j _ => by simp only [down]; split <;> norm_num) (Finset.mem_univ i)
    rw [hbalance]
    calc
      1 = up i := by simp [up, gi, show g (A i) = true by cases h : g (A i) <;> simp_all]
      _ ≤ ∑ j, up j := Finset.single_le_sum
        (fun j _ => by simp only [up]; split <;> norm_num) (Finset.mem_univ i)
  have htrans : (∑ i, if g i ≠ g (A i) then (1 : ℝ) else 0) =
      (∑ i, down i) + ∑ i, up i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases gi : g i <;> cases gAi : g (A i) <;> simp [down, up, gi, gAi]
  rw [htrans, hbalance]
  linarith

omit [Fintype V] [DecidableEq V] [DecidableEq I] [Nonempty I] in
theorem two_cycle_cut (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (g : I → Bool) (hg : PathSubtour.Nonconstant g) :
    4 ≤ (∑ i, if g i ≠ g (A i) then (1 : ℝ) else 0) +
      ∑ i, if g i ≠ g (B i) then (1 : ℝ) else 0 := by
  obtain ⟨i, hi, hAi⟩ := hcycleA g hg
  obtain ⟨j, hj, hBj⟩ := hcycleB g hg
  have hAt := transition_two A g ⟨i, by simp [hi, hAi]⟩
  have hBt := transition_two B g ⟨j, by simp [hj, hBj]⟩
  linarith

omit [DecidableEq V] in
private theorem cut_smul (t : ℝ) (x : V → V → ℝ) (f : V → Bool) :
    PathSubtour.cut (fun u v => t * x u v) f = t * PathSubtour.cut x f := by
  unfold PathSubtour.cut
  simp_rw [show ∀ u v, (if f u ≠ f v then t * x u v else 0) =
      t * (if f u ≠ f v then x u v else 0) by intro u v; split_ifs <;> simp]
  simp only [← Finset.mul_sum]
  ring

omit [DecidableEq I] in
private theorem capPart_component_cut (r : V) (L : I → List V)
    (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length)
    (hfour : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (∑ i, if g i ≠ g (A i) then (1 : ℝ) else 0) +
        ∑ i, if g i ≠ g (B i) then (1 : ℝ) else 0)
    (g : I → Bool) (hg : PathSubtour.Nonconstant g) :
    2 ≤ PathSubtour.cut (capPart r L A B p q s t) (g ∘ component L) := by
  have htip (z : I → Bool) (i : I) : component L (tip r L z i) = i :=
    component_eq hdisj (tip_mem r L hL z i)
  have hform : capPart r L A B p q s t = fun u v => (1 / 2 : ℝ) *
      ((∑ i, PathSubtour.edgeWeight (tip r L p i) (tip r L q (A i)) u v) +
        ∑ i, PathSubtour.edgeWeight (tip r L s i) (tip r L t (B i)) u v) := by
    funext u v
    simp [capPart]
    ring
  rw [hform, cut_smul]
  have hadd : (fun u v =>
      (∑ i, PathSubtour.edgeWeight (tip r L p i) (tip r L q (A i)) u v) +
        ∑ i, PathSubtour.edgeWeight (tip r L s i) (tip r L t (B i)) u v) =
      (fun u v => ∑ i, PathSubtour.edgeWeight (tip r L p i) (tip r L q (A i)) u v) +
        (fun u v => ∑ i, PathSubtour.edgeWeight (tip r L s i) (tip r L t (B i)) u v) := by
    rfl
  rw [hadd, PathSubtour.cut_add, PathSubtour.cut_sum, PathSubtour.cut_sum]
  simp only [PathSubtour.cut_edgeWeight, Function.comp_apply, htip]
  linarith only [hfour g hg]

/-- Four edges on each label cut and two incidences at each endpoint give a subtour point. -/
theorem exists_port_point (r : V) (L : I → List V)
    (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (A B : Equiv.Perm I)
    (p q s t : I → Bool)
    (hbal : ∀ (i : I) (g : Bool → ℝ),
      g (p i) + g (q i) + g (s i) + g (t i) = 2 * (g false + g true))
    (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (hfour : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (∑ i, if g i ≠ g (A i) then (1 : ℝ) else 0) +
        ∑ i, if g i ≠ g (B i) then (1 : ℝ) else 0) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = portValue r c L A B p q s t := by
  let x := point r L A B p q s t
  have hx_symm : ∀ u v, x u v = x v u := point_symm r L A B p q s t
  have hx_diag : ∀ u, x u u = 0 := point_diag r L A B p q s t hall hA hB hdisj hL
  have hx_nonneg : ∀ u v, 0 ≤ x u v := point_nonneg r L A B p q s t
  have hx_degree : ∀ u, degree x u = 2 := fun u =>
    point_degree r u L A B p q s t hbal hall hdisj hcover hL hA hB
  have hcap_H (i : I) : ∑ v, capPart r L A B p q s t (H r L i) v = 1 := by
    rw [capPart_row r (H r L i) L A B p q s t hbal hA hB hdisj hL,
      component_eq hdisj (H_mem r L hL i)]
    simp [H_ne_D r L hall hL i]
  have hcap_D (i : I) : ∑ v, capPart r L A B p q s t (D r L i) v = 1 := by
    rw [capPart_row r (D r L i) L A B p q s t hbal hA hB hdisj hL,
      component_eq hdisj (D_mem r L hL i)]
    simp [H_ne_D r L hall hL i, Ne.symm (H_ne_D r L hall hL i)]
  let i : I := Classical.choice inferInstance
  letI : Nontrivial I := ⟨⟨i, A i, Ne.symm (hA i)⟩⟩
  have hcard : 2 ≤ Fintype.card I :=
    Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hpath_cut : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      2 ≤ PathSubtour.cut x f := by
    intro f hf
    have hcompH : ∀ j, component L (H r L j) = j := fun j =>
      component_eq hdisj (H_mem r L hL j)
    have hcompD : ∀ j, component L (D r L j) = j := fun j =>
      component_eq hdisj (D_mem r L hL j)
    have hcharge := PathSubtour.sum_pathCharge_le_cut_of_paths
      (pathPart_nonneg L) (pathPart_symm L)
      (rail_ne_nil hL) hall
      (fun j => (H_eq_head r L hL j).symm)
      (fun j => (D_eq_last r L hL j).symm)
      (mem_iff_component hdisj hcover) (pathPart_chain L hall) f
    exact PathSubtour.two_le_cut_add_of_two_le_card
      hcompH hcompD
      (capPart_nonneg r L A B p q s t) (capPart_symm r L A B p q s t)
      (fun u v huv => capPart_support r L A B p q s t huv)
      (fun u hu => by
        rcases hu with ⟨j, huH | huD⟩
        · subst u
          exact le_of_eq (hcap_H j)
        · subst u
          exact le_of_eq (hcap_D j))
      (capPart_component_cut r L A B p q s t hdisj hL hfour)
      hcard hcharge hf
  have hx_subtour : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      2 ≤ cutWeight x S := by
    intro S hSne hSproper
    let f : V → Bool := fun u => decide (u ∈ S)
    obtain ⟨u, hu⟩ := hSne
    have hout : ∃ v, v ∉ S := by
      by_contra hn
      push_neg at hn
      apply hSproper
      ext w
      simp [hn w]
    obtain ⟨v, hv⟩ := hout
    have hf : PathSubtour.Nonconstant f := ⟨u, v, by simp [f, hu, hv]⟩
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
  change objective c (point r L A B p q s t) = portValue r c L A B p q s t
  rw [show point r L A B p q s t = pathPart L + capPart r L A B p q s t from rfl,
    objective_add, objective_pathPart hc L hall,
    objective_capPart hc r L A B p q s t hA hB hdisj hL]
  rfl

/-- Two arbitrary cycles on the first and last vertices give a subtour point. -/
theorem exists_cycle_point (r : V) (L : I → List V)
    (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (A B : Equiv.Perm I)
    (hA : ∀ i, A i ≠ i) (hB : ∀ i, B i ≠ i)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = cycleValue r c L A B := by
  exact exists_port_point r L hall hdisj hcover hL A B
    (fun _ => false) (fun _ => false) (fun _ => true) (fun _ => true)
    (by intros; ring) hA hB (two_cycle_cut A B hcycleA hcycleB)

omit [Fintype V] [DecidableEq V] in
theorem three_rail_nodup {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (i : Fin 3) : (L i).Nodup := by
  fin_cases i <;> simp only [List.nodup_append] at hall ⊢ <;> tauto

omit [Fintype V] [DecidableEq V] in
theorem three_rails_disjoint {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) {i j : Fin 3} (hij : i ≠ j) :
    (L i).Disjoint (L j) := by
  simp only [List.nodup_append] at hall
  fin_cases i <;> fin_cases j <;> simp_all [List.Disjoint] <;> aesop

omit [Fintype V] [DecidableEq V] in
theorem three_cover {L : Fin 3 → List V}
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2) (v : V) : ∃ i, v ∈ L i := by
  have hv := hcover v
  simp only [List.mem_append] at hv
  rcases hv with (h0 | h1) | h2
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

omit [Fintype V] [DecidableEq V] in
theorem triangle_value (r : V) (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (L : Fin 3 → List V) :
    cycleValue r c L (Equiv.addRight 1) (Equiv.addRight 1) = railValue r c L := by
  unfold cycleValue railValue
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  have hA0 : Equiv.addRight (1 : Fin 3) 0 = 1 := by decide
  have hA1 : Equiv.addRight (1 : Fin 3) 1 = 2 := by decide
  have hA2 : Equiv.addRight (1 : Fin 3) 2 = 0 := by decide
  rw [hA0, hA1, hA2, hc (H r L 2) (H r L 0), hc (D r L 2) (D r L 0)]
  ring

omit [DecidableEq I] [Nonempty I] in
theorem cycle_exit (A : Equiv.Perm I)
    (hr : ∀ i j, ∃ t : Fin (Fintype.card I), A^[t.val] i = j)
    (g : I → Bool) (hg : PathSubtour.Nonconstant g) :
    ∃ i, g i = true ∧ g (A i) = false := by
  by_contra! h
  have step (i : I) (hi : g i = true) (k : ℕ) : g (A^[k] i) = true := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simpa using h _ ih
  have reach (i j : I) (hi : g i = true) : g j = true := by
    obtain ⟨t, rfl⟩ := hr i j
    exact step i hi t.val
  obtain ⟨i,j,hne⟩ := hg
  apply hne
  cases hi : g i with
  | true => exact (reach i j hi).symm
  | false =>
    cases hj : g j with
    | false => rfl
    | true => exact (Bool.false_ne_true (hi.symm.trans (reach j i hj))).elim

/-- Two triangle caps give the three-rail point. -/
theorem exists_point (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = railValue r c L := by
  let A : Equiv.Perm (Fin 3) := Equiv.addRight 1
  have hA : ∀ i, A i ≠ i := by decide
  have hcycle := cycle_exit A (by decide)
  obtain ⟨x, hx, hobj⟩ := exists_cycle_point r L
    (three_rail_nodup hall) (fun _ _ hij => three_rails_disjoint hall hij)
    (three_cover hcover) hL A A hA hA hcycle hcycle
  exact ⟨x, hx, fun c hc => (hobj c hc).trans (triangle_value r c hc L)⟩

#print axioms RailMixture.exists_port_point
#print axioms RailMixture.exists_cycle_point
#print axioms RailMixture.exists_point

end

end RailMixture
