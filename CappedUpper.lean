import CappedRails
import RealTourExchange
import Mathlib.Data.List.ChainOfFn

/-!
An explicit tour traverses three capped rails and uses one long closing edge.
-/

namespace CappedRails

open TSPRealTours

/-- The capped-rail cost adds one for a lane change. -/
def cost (h : ℕ) (u v : City h) : ℝ :=
  ThetaMetric.dist h Prod.fst (fun x ↦ x.2.val) u v +
    if u.1 = v.1 then 0 else 1

/-- The tour starts at the bottom of rail zero. -/
def root (h : ℕ) : City h := (0, 0)

/-- Rail zero, without its bottom endpoint. -/
def rail0 (h : ℕ) : List (City h) :=
  (List.finRange h).map fun i ↦ (0, i.succ)

/-- Rail one in descending order. -/
def rail1 (h : ℕ) : List (City h) :=
  (List.finRange (h + 1)).reverse.map fun i ↦ (1, i)

/-- Rail two, without its top endpoint. -/
def rail2 (h : ℕ) : List (City h) :=
  (List.finRange h).map fun i ↦ (2, i.castSucc)

/-- The explicit capped-rail tour, without its root. -/
def tour (h : ℕ) : List (City h) :=
  rail0 h ++ (2, Fin.last h) :: (rail1 h ++ rail2 h)

/-- The three rail blocks have linear size. -/
theorem rail_lengths (h : ℕ) :
    (rail0 h).length = h ∧ (rail1 h).length = h + 1 ∧
      (rail2 h).length = h := by
  simp [rail0, rail1, rail2]

/-- The list contains each vertex other than the root. -/
theorem tour_length (h : ℕ) : (tour h).length = 3 * h + 2 := by
  simp [tour, rail0, rail1, rail2]
  omega

/-- The explicit list is a Hamiltonian tour. -/
theorem tour_isTour (h : ℕ) : IsTour (root h) (tour h) := by
  classical
  unfold IsTour
  refine ⟨?_, ?_, ?_⟩
  · have hn0 : (rail0 h).Nodup := by
      exact (List.nodup_finRange h).map_on fun i _ j _ hij ↦ by
        apply Fin.ext
        have heq := congrArg (fun x : City h ↦ x.2.val) hij
        simp at heq
        omega
    have hn1 : (rail1 h).Nodup := by
      have hr : (List.finRange (h + 1)).reverse.Nodup :=
        List.nodup_reverse.mpr (List.nodup_finRange (h + 1))
      exact hr.map_on fun i _ j _ hij ↦
        Fin.ext (congrArg (fun x : City h ↦ x.2.val) hij)
    have hn2 : (rail2 h).Nodup := by
      exact (List.nodup_finRange h).map_on fun i _ j _ hij ↦
        Fin.ext (congrArg (fun x : City h ↦ x.2.val) hij)
    rw [tour, List.nodup_append]
    refine ⟨hn0, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, ⟨hn1, hn2, ?_⟩⟩
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
          have := congrArg (fun x : City h ↦ x.1.val) hi
          norm_num at this
        · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
          have heq := congrArg (fun x : City h ↦ x.2.val) hi
          simp [Fin.last] at heq
          omega
      · intro x hx hy
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hy
        have := congrArg (fun x : City h ↦ x.1.val) hj
        norm_num at this
    · intro x hx hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_cons.mp hy with hy | hy
      · have := congrArg (fun x : City h ↦ x.1.val) hy
        norm_num at this
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨j, _, hj⟩ := List.mem_map.mp hy
          have := congrArg (fun x : City h ↦ x.1.val) hj
          norm_num at this
        · obtain ⟨j, _, hj⟩ := List.mem_map.mp hy
          have := congrArg (fun x : City h ↦ x.1.val) hj
          norm_num at this
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
      have heq := congrArg (fun x : City h ↦ x.2.val) hi
      simp [root] at heq
    · rcases List.mem_cons.mp hm with hm | hm
      · have := congrArg (fun x : City h ↦ x.1.val) hm
        norm_num [root] at this
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
          have := congrArg (fun x : City h ↦ x.1.val) hi
          norm_num [root] at this
        · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
          have := congrArg (fun x : City h ↦ x.1.val) hi
          norm_num [root] at this
  · rintro ⟨i, j⟩
    fin_cases i
    · by_cases hj : j = 0
      · left
        exact Prod.ext rfl hj
      · right
        simp only [tour, List.mem_append, List.mem_cons]
        left
        simp only [rail0, List.mem_map, List.mem_finRange]
        refine ⟨⟨j.val - 1, by omega⟩, by simp, ?_⟩
        refine Prod.ext rfl ?_
        apply Fin.ext
        simp only [Fin.val_succ]
        have hjval : j.val ≠ 0 := fun heq ↦ hj (Fin.ext heq)
        omega
    · right
      apply List.mem_append.mpr
      right
      apply List.mem_cons.mpr
      right
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨j, by simp [rail1]⟩
    · by_cases hj : j = Fin.last h
      · right
        simp [tour, hj]
      · right
        apply List.mem_append.mpr
        right
        apply List.mem_cons.mpr
        right
        apply List.mem_append.mpr
        right
        simp only [rail2, List.mem_map, List.mem_finRange]
        have hjlt : j.val < h := by
          have hjle := j.isLt
          have : j.val ≠ h := fun heq ↦ hj (Fin.ext heq)
          omega
        refine ⟨⟨j.val, hjlt⟩, by simp, ?_⟩
        exact Prod.ext rfl (Fin.ext rfl)

private theorem pathCost_one {W : Type} (c : W → W → ℝ)
    (x z : W) (l : List W)
    (hchain : (x :: (l ++ [z])).Chain' fun u v ↦ c u v = 1) :
    pathCost c x l z = l.length + 1 := by
  induction l generalizing x with
  | nil => simpa [pathCost] using hchain
  | cons y l ih =>
      rw [List.cons_append, List.chain'_cons] at hchain
      simp only [pathCost, hchain.1, ih y hchain.2]
      norm_num
      ring

private theorem same_step (h : ℕ) (i : Fin 3) {a b : Fin (h + 1)}
    (hd : Nat.dist a.val b.val = 1) : cost h (i, a) (i, b) = 1 := by
  simp [cost, ThetaMetric.dist_same, hd]

private theorem endpoint_cross (h : ℕ) {i j : Fin 3} (hij : i ≠ j)
    (z : Fin (h + 1)) (hz : z.val = 0 ∨ z.val = h) :
    cost h (i, z) (j, z) = 1 := by
  rw [cost, ThetaMetric.dist_cross _ _ _ (by simpa using hij)]
  rcases hz with hz | hz
  · simp [hz, hij]
  · simp [hz, hij]
    have hm := min_eq_right (show (0 : ℝ) ≤ 2 * (h : ℝ) by positivity)
    convert hm using 1
    all_goals ring

private theorem rail0_chain (h : ℕ) :
    (root h :: rail0 h).Chain' (fun u v ↦ cost h u v = 1) := by
  have heq : root h :: rail0 h =
      (List.finRange (h + 1)).map (fun i ↦ ((0, i) : City h)) := by
    rw [List.finRange_succ]
    simp [root, rail0, List.map_map, Function.comp_def]
  rw [heq, List.chain'_map, List.finRange, List.chain'_ofFn]
  intro i hi
  apply same_step
  simp only [Fin.val_succ]
  rw [Nat.dist]
  omega

private theorem rail1_chain (h : ℕ) :
    (rail1 h).Chain' (fun u v ↦ cost h u v = 1) := by
  rw [rail1, List.chain'_map, List.chain'_reverse]
  rw [List.finRange, List.chain'_ofFn]
  intro i hi
  apply same_step
  simp only [Function.flip_def]
  rw [Nat.dist]
  omega

private theorem rail2_chain (h : ℕ) :
    (rail2 h).Chain' (fun u v ↦ cost h u v = 1) := by
  rw [rail2, List.chain'_map]
  rw [List.finRange, List.chain'_ofFn]
  intro i hi
  apply same_step
  change Nat.dist i (i + 1) = 1
  rw [Nat.dist]
  omega

private theorem root_rail0_last (h : ℕ) :
    (root h :: rail0 h).getLast? = some (0, Fin.last h) := by
  have heq : root h :: rail0 h =
      (List.finRange (h + 1)).map (fun i ↦ ((0, i) : City h)) := by
    rw [List.finRange_succ]
    simp [root, rail0, List.map_map, Function.comp_def]
  rw [heq, List.getLast?_eq_getLast_of_ne_nil (by simp), List.getLast_map]
  simp only [List.finRange]
  rw [List.getLast_ofFn_succ]

private theorem rail1_head (h : ℕ) :
    (rail1 h).head? = some (1, Fin.last h) := by
  simp only [rail1, List.head?_map, List.head?_reverse]
  rw [List.getLast?_eq_getLast_of_ne_nil (by simp)]
  change some (1, (List.finRange (h + 1)).getLast _) = _
  simp only [List.finRange]
  rw [List.getLast_ofFn_succ]

private theorem rail1_last (h : ℕ) :
    (rail1 h).getLast? = some (1, 0) := by
  simp [rail1, List.getLast?_map, List.getLast?_reverse, List.finRange]

private theorem rail2_head (h : ℕ) (hh : 3 ≤ h) :
    (rail2 h).head? = some (2, 0) := by
  cases h with
  | zero => omega
  | succ n => simp [rail2, List.finRange]

private theorem route_chain (h : ℕ) (hh : 3 ≤ h) :
    (root h :: tour h).Chain' (fun u v ↦ cost h u v = 1) := by
  rw [tour]
  have heq : root h :: (rail0 h ++ (2, Fin.last h) :: (rail1 h ++ rail2 h)) =
      (((root h :: rail0 h) ++ [(2, Fin.last h)]) ++ rail1 h) ++ rail2 h := by
    simp
  rw [heq]
  rw [List.chain'_append]
  refine ⟨?_, rail2_chain h, ?_⟩
  · rw [List.chain'_append]
    refine ⟨?_, rail1_chain h, ?_⟩
    · rw [List.chain'_append]
      refine ⟨rail0_chain h, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst y
      rw [root_rail0_last h] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst x
      exact endpoint_cross h (by decide) _ (Or.inr rfl)
    · intro x hx y hy
      rw [List.getLast?_append] at hx
      simp only [List.getLast?_singleton, Option.some_or, Option.mem_def,
        Option.some.injEq] at hx
      rw [rail1_head h] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst x
      subst y
      exact endpoint_cross h (by decide) _ (Or.inr rfl)
  · intro x hx y hy
    rw [List.getLast?_append, List.getLast?_append] at hx
    rw [rail1_last h] at hx
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx
    rw [rail2_head h hh] at hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst x
    subst y
    exact endpoint_cross h (by decide) _ (Or.inl rfl)

/-- The explicit tour has cost `4*h + 2`. -/
theorem tour_cost (h : ℕ) (hh : 3 ≤ h) :
    pathCost (cost h) (root h) (tour h) (root h) = 4 * (h : ℝ) + 2 := by
  have hne : tour h ≠ [] := by simp [tour, rail0]
  have hpath :
      pathCost (cost h) (root h) (tour h) (root h) =
        ((tour h).length : ℝ) + cost h ((tour h).getLast hne) (root h) := by
    have hsplit := List.dropLast_append_getLast hne
    have hchain := route_chain h hh
    rw [← hsplit] at hchain
    have hlen : (tour h).dropLast.length + 1 = (tour h).length := by
      have hlen' := congrArg List.length hsplit
      simpa using hlen'
    have hlenR : ((tour h).dropLast.length : ℝ) + 1 = (tour h).length := by
      exact_mod_cast hlen
    calc
      pathCost (cost h) (root h) (tour h) (root h) =
          pathCost (cost h) (root h)
            ((tour h).dropLast ++ [(tour h).getLast hne]) (root h) := by rw [hsplit]
      _ = pathCost (cost h) (root h) (tour h).dropLast ((tour h).getLast hne) +
          cost h ((tour h).getLast hne) (root h) := pathCost_snoc _ _ _ _ _
      _ = ((tour h).dropLast.length : ℝ) + 1 +
          cost h ((tour h).getLast hne) (root h) := by
            rw [pathCost_one _ _ _ _ hchain]
      _ = ((tour h).length : ℝ) +
          cost h ((tour h).getLast hne) (root h) := by
            rw [hlenR]
  rw [hpath, tour_length]
  have hlast : (tour h).getLast hne =
      ((2, ⟨h - 1, by omega⟩) : City h) := by
    have hr2ne : rail2 h ≠ [] := by simp [rail2]; omega
    have hr2 : (rail2 h).getLast hr2ne =
        ((2, ⟨h - 1, by omega⟩) : City h) := by
      cases h with
      | zero => omega
      | succ n =>
          simp only [rail2, List.getLast_map, List.finRange]
          rw [List.getLast_ofFn_succ]
          exact Prod.ext rfl (Fin.ext (by simp))
    have htour : tour h =
        ((rail0 h ++ [(2, Fin.last h)]) ++ rail1 h) ++ rail2 h := by
      simp [tour]
    apply Option.some.inj
    rw [← List.getLast?_eq_getLast_of_ne_nil hne, htour, List.getLast?_append]
    have hr2opt : (rail2 h).getLast? =
        some ((2, ⟨h - 1, by omega⟩) : City h) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hr2ne, hr2]
    rw [hr2opt]
    simp
  rw [hlast]
  have hclose : cost h (2, ⟨h - 1, by omega⟩) (root h) = (h : ℝ) := by
    unfold cost root
    have hlane : (2 : Fin 3) ≠ 0 := by decide
    rw [ThetaMetric.dist_cross _ _ _ hlane]
    simp only [Fin.val_mk, Nat.cast_zero, Nat.cast_one, add_zero, sub_zero,
      if_neg hlane]
    rw [Nat.cast_sub (by omega : 1 ≤ h)]
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, sub_zero]
    have hz : (((0 : Fin (h + 1)).val : ℕ) : ℝ) = 0 := by norm_num
    rw [hz]
    simp only [add_zero, sub_zero]
    change min ((h : ℝ) - 1) (2 * (h : ℝ) - ((h : ℝ) - 1)) + 1 = h
    have hr : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    have hm : min ((h : ℝ) - 1) (2 * (h : ℝ) - ((h : ℝ) - 1)) = h - 1 := by
      rw [min_eq_left]
      linarith
    rw [hm]
    ring
  rw [hclose]
  push_cast
  ring

#print axioms tour_isTour
#print axioms tour_cost

end CappedRails
