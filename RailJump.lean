import RailPoint
import ForcedPairing
import ZigzagConnector

/-!
# Forced jumps on a cycle of rails

A full pairing joins each internal rail vertex across its adjacent edges.
At each endpoint, it connects the rail edge to the two incident cap edges.
-/

namespace RailMixture

open Finset FractionalCuts CutObjectives
open scoped BigOperators

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

/-- The second vertex of a rail. -/
def N (r : V) (L : I → List V) (i : I) : V :=
  ((L i).drop 1).headD r

/-- The penultimate vertex of a rail. -/
def P (r : V) (L : I → List V) (i : I) : V :=
  ((L i).reverse.drop 1).headD r

/-- The forced pairing cost for rails with cyclic endpoint caps. -/
def cycleJump (r : V) (c : V → V → ℝ) (L : I → List V)
    (A B : Equiv.Perm I) : ℝ :=
  (∑ i, skip c (L i)) +
    ((∑ i, (c (N r L i) (H r L (A i)) + c (N r L i) (H r L (A.symm i)))) +
      (∑ i, (c (P r L i) (D r L (B i)) + c (P r L i) (D r L (B.symm i))))) / 2

private def centerCost (c : V → V → ℝ) (T : V → V → V → ℝ) (v : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, c a b * T v a b

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
private theorem objective_joined (c : V → V → ℝ) (T : V → V → V → ℝ) :
    objective c (joined T) = ∑ v, centerCost c T v := by
  unfold objective joined centerCost
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ a, ∑ b, c a b * ∑ v, T v a b) =
        ∑ a, ∑ b, ∑ v, c a b * T v a b := by simp only [Finset.mul_sum]
    _ = ∑ a, ∑ v, ∑ b, c a b * T v a b := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ v, ∑ a, ∑ b, c a b * T v a b := Finset.sum_comm

omit [Fintype V] [Fintype I] [DecidableEq I] in
private theorem edgeInd_nonneg (a b u v : V) : 0 ≤ edgeInd a b u v := by
  simp only [edgeInd]
  split_ifs <;> norm_num

omit [Fintype V] [Fintype I] [DecidableEq I] in
private theorem line_edgeInd_nonneg (a b : V) : ∀ K : List V, 0 ≤ line (edgeInd a b) K
  | _ :: _ :: K => by
      simp only [line]
      exact add_nonneg (edgeInd_nonneg _ _ _ _) (line_edgeInd_nonneg a b (_ :: K))
  | [] => by simp [line]
  | [_] => by simp [line]

omit [Fintype V] [Fintype I] [DecidableEq I] in
private theorem one_le_line_edgeInd_append (a b : V) (K : List V) :
    ∀ R : List V, 1 ≤ line (edgeInd a b) (R ++ a :: b :: K)
  | [] => by
      simp only [List.nil_append, line]
      have h : 1 ≤ edgeInd a b a b := by
        by_cases hab : a = b <;> simp [edgeInd, hab]
      exact h.trans (le_add_of_nonneg_right (line_edgeInd_nonneg a b (b :: K)))
  | [d] => by
      simp only [List.cons_append, List.nil_append, line]
      exact (one_le_line_edgeInd_append a b K []).trans
        (le_add_of_nonneg_left (edgeInd_nonneg a b d a))
  | d :: e :: R => by
      simp only [List.cons_append, line]
      exact (one_le_line_edgeInd_append a b K (e :: R)).trans
        (le_add_of_nonneg_left (edgeInd_nonneg a b d e))

omit [DecidableEq I] in
private theorem chain_one
    (r : V) (L : I → List V) (A B : Equiv.Perm I) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = cycleValue r c L A B) (i : I) :
    (L i).Chain' fun a b => 1 ≤ x a b := by
  have hstep (R : List V) (a b : V) (K : List V)
      (hshape : L i = R ++ a :: b :: K) : 1 ≤ x a b := by
    have heq := hvalue (edgeInd a b) (edgeInd_symm a b)
    rw [objective_edge_value hx.symm] at heq
    rw [heq]
    unfold cycleValue
    have hline := one_le_line_edgeInd_append a b K R
    have hlines : line (edgeInd a b) (L i) ≤ ∑ j, line (edgeInd a b) (L j) :=
      single_le_sum (fun j _ => line_edgeInd_nonneg a b (L j)) (mem_univ i)
    rw [hshape] at hlines
    have hcaps : 0 ≤
        ((∑ j, edgeInd a b (H r L j) (H r L (A j))) +
          (∑ j, edgeInd a b (D r L j) (D r L (B j)))) / 2 := by
      exact div_nonneg (add_nonneg
        (sum_nonneg fun j _ => edgeInd_nonneg a b _ _)
        (sum_nonneg fun j _ => edgeInd_nonneg a b _ _)) (by norm_num)
    linarith
  have haux (R K : List V) (hshape : L i = R ++ K) :
      K.Chain' fun a b => 1 ≤ x a b := by
    induction K generalizing R with
    | nil => simp
    | cons a K ih =>
        cases K with
        | nil => simp
        | cons b K =>
            rw [List.chain'_cons]
            refine ⟨hstep R a b K hshape, ?_⟩
            apply ih (R ++ [a])
            simpa [List.append_assoc] using hshape
  exact haux [] (L i) (by simp)

omit [Fintype V] [Fintype I] [DecidableEq I] in
private theorem one_le_edgeInd_self (u v : V) : 1 ≤ edgeInd u v u v := by
  by_cases huv : u = v <;> simp [edgeInd, huv]

omit [DecidableEq I] in
private theorem head_half
    (r : V) (L : I → List V) (A B : Equiv.Perm I) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = cycleValue r c L A B) (i : I) :
    1 / 2 ≤ x (H r L i) (H r L (A i)) := by
  let u := H r L i
  let v := H r L (A i)
  have heq := hvalue (edgeInd u v) (edgeInd_symm u v)
  rw [objective_edge_value hx.symm] at heq
  rw [heq]
  unfold cycleValue
  have hline : 0 ≤ ∑ j, line (edgeInd u v) (L j) :=
    sum_nonneg fun j _ => line_edgeInd_nonneg u v (L j)
  have hhead : 1 ≤ ∑ j, edgeInd u v (H r L j) (H r L (A j)) := by
    calc
      1 ≤ edgeInd u v (H r L i) (H r L (A i)) := one_le_edgeInd_self u v
      _ ≤ ∑ j, edgeInd u v (H r L j) (H r L (A j)) :=
        single_le_sum (f := fun j => edgeInd u v (H r L j) (H r L (A j)))
          (fun j _ => edgeInd_nonneg u v _ _) (mem_univ i)
  have htail : 0 ≤ ∑ j, edgeInd u v (D r L j) (D r L (B j)) :=
    sum_nonneg fun j _ => edgeInd_nonneg u v _ _
  linarith

omit [DecidableEq I] in
private theorem last_half
    (r : V) (L : I → List V) (A B : Equiv.Perm I) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = cycleValue r c L A B) (i : I) :
    1 / 2 ≤ x (D r L i) (D r L (B i)) := by
  let u := D r L i
  let v := D r L (B i)
  have heq := hvalue (edgeInd u v) (edgeInd_symm u v)
  rw [objective_edge_value hx.symm] at heq
  rw [heq]
  unfold cycleValue
  have hline : 0 ≤ ∑ j, line (edgeInd u v) (L j) :=
    sum_nonneg fun j _ => line_edgeInd_nonneg u v (L j)
  have hhead : 0 ≤ ∑ j, edgeInd u v (H r L j) (H r L (A j)) :=
    sum_nonneg fun j _ => edgeInd_nonneg u v _ _
  have htail : 1 ≤ ∑ j, edgeInd u v (D r L j) (D r L (B j)) := by
    calc
      1 ≤ edgeInd u v (D r L i) (D r L (B i)) := one_le_edgeInd_self u v
      _ ≤ ∑ j, edgeInd u v (D r L j) (D r L (B j)) :=
        single_le_sum (f := fun j => edgeInd u v (D r L j) (D r L (B j)))
          (fun j _ => edgeInd_nonneg u v _ _) (mem_univ i)
  linarith

private theorem tail_center_sum
    {x : V → V → ℝ} {T : V → V → V → ℝ}
    (hx : SubtourFeasible x) (hT : Paired x T)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) :
    ∀ (a b : V) (K : List V) (d : V) (e : ℝ),
      (a :: b :: K).Nodup →
      (a :: b :: K).Chain' (fun u v => 1 ≤ x u v) →
      (b :: K).getLast? = some d → centerCost c T d = e →
      ((b :: K).map (centerCost c T)).sum = skip c (a :: b :: K) + e
  | a, b, [], d, e, _, _, hlast, hend => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst d
      simp [hend, skip]
  | a, b, d :: K, z, e, hn, hchain, hlast, hend => by
      have hab : 1 ≤ x b a := by
        rw [hx.symm]
        exact (List.chain'_cons.mp hchain).1
      have hbd : 1 ≤ x b d := (List.chain'_cons.mp (List.chain'_cons.mp hchain).2).1
      have had : a ≠ d := fun h => (List.nodup_cons.mp hn).1 (h ▸ by simp)
      have hcenter := hT.center_cost_two_units hx c hc had hab hbd
      change centerCost c T b = c a d at hcenter
      have hrec := tail_center_sum hx hT c hc b d K z e
        (List.nodup_cons.mp hn).2 (List.chain'_cons.mp hchain).2 hlast hend
      rw [List.map_cons, List.sum_cons, hcenter, hrec]
      simp only [skip]
      ring

omit [DecidableEq I] in
private theorem rail_center_sum
    (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) (A B : Equiv.Perm I)
    (hA : ∀ i, A i ≠ i) (hAinv : ∀ i, A i ≠ A.symm i)
    (hB : ∀ i, B i ≠ i) (hBinv : ∀ i, B i ≠ B.symm i)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = cycleValue r c L A B)
    {T : V → V → V → ℝ} (hT : Paired x T)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) (i : I) :
    ((L i).map (centerCost c T)).sum = skip c (L i) +
      (c (N r L i) (H r L (A i)) + c (N r L i) (H r L (A.symm i))) / 2 +
      (c (P r L i) (D r L (B i)) + c (P r L i) (D r L (B.symm i))) / 2 := by
  obtain ⟨a, b, K, hfront⟩ : ∃ a b K, L i = a :: b :: K := by
    cases hK : L i with
    | nil => simpa [hK] using hL i
    | cons a K =>
        cases K with
        | nil => simpa [hK] using hL i
        | cons b K => exact ⟨a, b, K, rfl⟩
  obtain ⟨d, p, R, hback⟩ : ∃ d p R, (L i).reverse = d :: p :: R := by
    have hi : 2 ≤ (L i).reverse.length := by simpa using hL i
    cases hK : (L i).reverse with
    | nil => simp [hK] at hi
    | cons d K =>
        cases K with
        | nil => simp [hK] at hi
        | cons p R => exact ⟨d, p, R, rfl⟩
  have hH : H r L i = a := by simp [H, hfront]
  have hN : N r L i = b := by simp [N, hfront]
  have hD : D r L i = d := by
    unfold D
    rw [List.getLast?_eq_head?_reverse, hback]
    rfl
  have hP : P r L i = p := by simp [P, hback]
  have hbMem : b ∈ L i := by simp [hfront]
  have hpMem : p ∈ L i := by rw [← List.mem_reverse, hback]; simp
  have hAi : i ≠ A i := Ne.symm (hA i)
  have hApre : i ≠ A.symm i := by
    intro h
    exact hA (A.symm i) ((A.apply_symm_apply i).trans h)
  have hBi : i ≠ B i := Ne.symm (hB i)
  have hBpre : i ≠ B.symm i := by
    intro h
    exact hB (B.symm i) ((B.apply_symm_apply i).trans h)
  have hbj : b ≠ H r L (A i) := fun h =>
    hdisj i (A i) hAi hbMem (h ▸ H_mem r L hL (A i))
  have hbk : b ≠ H r L (A.symm i) := fun h =>
    hdisj i (A.symm i) hApre hbMem (h ▸ H_mem r L hL (A.symm i))
  have hjkH : H r L (A i) ≠ H r L (A.symm i) := fun h =>
    hdisj (A i) (A.symm i) (hAinv i) (H_mem r L hL (A i))
      (h ▸ H_mem r L hL (A.symm i))
  have hpj : p ≠ D r L (B i) := fun h =>
    hdisj i (B i) hBi hpMem (h ▸ D_mem r L hL (B i))
  have hpk : p ≠ D r L (B.symm i) := fun h =>
    hdisj i (B.symm i) hBpre hpMem (h ▸ D_mem r L hL (B.symm i))
  have hjkD : D r L (B i) ≠ D r L (B.symm i) := fun h =>
    hdisj (B i) (B.symm i) (hBinv i) (D_mem r L hL (B i))
      (h ▸ D_mem r L hL (B.symm i))
  have hchain := chain_one r L A B hx hvalue i
  have hab : 1 ≤ x a b := by
    rw [hfront, List.chain'_cons] at hchain
    exact hchain.1
  have haj : 1 / 2 ≤ x a (H r L (A i)) := by
    rw [← hH]
    exact head_half r L A B hx hvalue i
  have hak : 1 / 2 ≤ x a (H r L (A.symm i)) := by
    rw [← hH, hx.symm]
    simpa using head_half r L A B hx hvalue (A.symm i)
  have hhead := hT.center_cost_one_two_halves hx c hc hbj hbk hjkH hab haj hak
  change centerCost c T a =
    (c b (H r L (A i)) + c b (H r L (A.symm i))) / 2 at hhead
  have hchainRev : (L i).reverse.Chain' (fun u v => 1 ≤ x u v) := by
    rw [List.chain'_reverse]
    exact (chain_one r L A B hx hvalue i).imp fun u v huv => by
      change 1 ≤ x v u
      rw [hx.symm]
      exact huv
  have hdp : 1 ≤ x d p := by
    rw [hback, List.chain'_cons] at hchainRev
    exact hchainRev.1
  have hdj : 1 / 2 ≤ x d (D r L (B i)) := by
    rw [← hD]
    exact last_half r L A B hx hvalue i
  have hdk : 1 / 2 ≤ x d (D r L (B.symm i)) := by
    rw [← hD, hx.symm]
    simpa using last_half r L A B hx hvalue (B.symm i)
  have hend := hT.center_cost_one_two_halves hx c hc hpj hpk hjkD hdp hdj hdk
  change centerCost c T d =
    (c p (D r L (B i)) + c p (D r L (B.symm i))) / 2 at hend
  have hlast : (b :: K).getLast? = some d := by
    have hget : (L i).getLast? = some d := by
      calc
        (L i).getLast? = (L i).reverse.head? := List.getLast?_eq_head?_reverse
        _ = some d := by rw [hback]; rfl
    rw [hfront] at hget
    simpa using hget
  have htail := tail_center_sum hx hT c hc a b K d
    ((c p (D r L (B i)) + c p (D r L (B.symm i))) / 2)
    (by simpa [hfront] using hall i)
    (by simpa [hfront] using chain_one r L A B hx hvalue i) hlast hend
  rw [hfront, List.map_cons, List.sum_cons, hhead, htail, hN, hP]
  ring

/-- Each full pairing of a cyclic rail point has the cycle-jump objective. -/
theorem paired_cycle_jump
    (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (A B : Equiv.Perm I) (hA : ∀ i, A i ≠ i)
    (hAinv : ∀ i, A i ≠ A.symm i) (hB : ∀ i, B i ≠ i)
    (hBinv : ∀ i, B i ≠ B.symm i)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ d : V → V → ℝ, (∀ a b, d a b = d b a) →
      objective d x = cycleValue r d L A B)
    {T : V → V → V → ℝ} (hT : Paired x T)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) :
    objective c (joined T) = cycleJump r c L A B := by
  let K := (univ : Finset I).toList.flatMap L
  have hpair : List.Pairwise (Function.onFun List.Disjoint L) (univ : Finset I).toList :=
    (Finset.nodup_toList (univ : Finset I)).pairwise_of_forall_ne fun i _ j _ hij =>
      hdisj i j hij
  have hK : K.Nodup := List.nodup_flatMap.mpr ⟨by simpa using hall, hpair⟩
  have hKfin : K.toFinset = (univ : Finset V) := by
    ext v
    simp only [List.mem_toFinset, mem_univ, iff_true, K, List.mem_flatMap]
    obtain ⟨i, hi⟩ := hcover v
    exact ⟨i, by simp, hi⟩
  have hflat (F : V → ℝ) :
      (K.map F).sum = ∑ i, ((L i).map F).sum := by
    have haux : ∀ R : List I,
        ((R.flatMap L).map F).sum = (R.map fun i => ((L i).map F).sum).sum := by
      intro R
      induction R with
      | nil => simp
      | cons i R ih => simp [List.map_append, List.sum_append, ih]
    rw [haux]
    symm
    convert List.sum_toFinset (fun i => ((L i).map F).sum)
      (Finset.nodup_toList (univ : Finset I)) using 1
    all_goals simp
  have hsum : ∑ v, centerCost c T v =
      ∑ i, ((L i).map (centerCost c T)).sum := by
    calc
      ∑ v, centerCost c T v = ∑ v ∈ K.toFinset, centerCost c T v := by rw [hKfin]
      _ = (K.map (centerCost c T)).sum := List.sum_toFinset _ hK
      _ = _ := hflat _
  rw [objective_joined, hsum]
  simp_rw [rail_center_sum r L hall hdisj hL A B hA hAinv hB hBinv
    hx hvalue hT c hc]
  unfold cycleJump
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div]
  ring

#print axioms paired_cycle_jump

end
end RailMixture
