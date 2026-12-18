import RailAverage
import RailPoint
import ForcedPairing

/-!
# Forced rail jumps

A full pairing of the three-rail point joins each internal rail vertex across
its two adjacent edges. At each endpoint, it connects the rail edge to the two
half-weight cap edges.
-/

namespace RailMixture

open Finset FractionalCuts CutObjectives
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def centerCost (c : V → V → ℝ) (T : V → V → V → ℝ) (v : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, c a b * T v a b

omit [DecidableEq V] in
private theorem objective_joined (c : V → V → ℝ) (T : V → V → V → ℝ) :
    objective c (joined T) = ∑ v, centerCost c T v := by
  unfold objective joined centerCost
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ a, ∑ b, c a b * ∑ v, T v a b) =
        ∑ a, ∑ b, ∑ v, c a b * T v a b := by simp only [Finset.mul_sum]
    _ = ∑ a, ∑ v, ∑ b, c a b * T v a b := by
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ v, ∑ a, ∑ b, c a b * T v a b := Finset.sum_comm

omit [Fintype V] in
private theorem edgeInd_nonneg (a b u v : V) : 0 ≤ edgeInd a b u v := by
  simp only [edgeInd]
  split_ifs <;> norm_num

omit [Fintype V] in
private theorem line_edgeInd_nonneg (a b : V) : ∀ K : List V, 0 ≤ line (edgeInd a b) K
  | _ :: _ :: K => by
      simp only [line]
      exact add_nonneg (edgeInd_nonneg _ _ _ _) (line_edgeInd_nonneg a b (_ :: K))
  | [] => by simp [line]
  | [_] => by simp [line]

omit [Fintype V] in
private theorem one_le_line_edgeInd (a b : V) (K : List V) :
    1 ≤ line (edgeInd a b) (a :: b :: K) := by
  simp only [line]
  have h : 1 ≤ edgeInd a b a b := by
    by_cases hab : a = b <;> simp [edgeInd, hab]
  exact h.trans (le_add_of_nonneg_right (line_edgeInd_nonneg a b (b :: K)))

omit [Fintype V] in
private theorem one_le_line_edgeInd_append (a b : V) (K : List V) :
    ∀ A : List V, 1 ≤ line (edgeInd a b) (A ++ a :: b :: K)
  | [] => one_le_line_edgeInd a b K
  | [d] => by
      simp only [List.cons_append, List.nil_append, line]
      exact (one_le_line_edgeInd a b K).trans
        (le_add_of_nonneg_left (edgeInd_nonneg a b d a))
  | d :: e :: A => by
      simp only [List.cons_append, line]
      exact (one_le_line_edgeInd_append a b K (e :: A)).trans
        (le_add_of_nonneg_left (edgeInd_nonneg a b d e))

private theorem chain_one
    (r : V) (L : Fin 3 → List V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = railValue r c L) (i : Fin 3) :
    (L i).Chain' fun a b ↦ 1 ≤ x a b := by
  have hstep (A : List V) (a b : V) (K : List V)
      (hshape : L i = A ++ a :: b :: K) : 1 ≤ x a b := by
    have heq := hvalue (edgeInd a b) (edgeInd_symm a b)
    rw [objective_edge_value hx.symm] at heq
    rw [heq]
    unfold railValue
    have hline := one_le_line_edgeInd_append a b K A
    have hcap : 0 ≤
        (edgeInd a b (H r L 0) (H r L 1) + edgeInd a b (H r L 0) (H r L 2) +
          edgeInd a b (H r L 1) (H r L 2) + edgeInd a b (D r L 0) (D r L 1) +
          edgeInd a b (D r L 0) (D r L 2) + edgeInd a b (D r L 1) (D r L 2)) / 2 := by
      have e1 := edgeInd_nonneg a b (H r L 0) (H r L 1)
      have e2 := edgeInd_nonneg a b (H r L 0) (H r L 2)
      have e3 := edgeInd_nonneg a b (H r L 1) (H r L 2)
      have e4 := edgeInd_nonneg a b (D r L 0) (D r L 1)
      have e5 := edgeInd_nonneg a b (D r L 0) (D r L 2)
      have e6 := edgeInd_nonneg a b (D r L 1) (D r L 2)
      positivity
    have hsum : line (edgeInd a b) (L i) ≤ ∑ j, line (edgeInd a b) (L j) :=
      single_le_sum (fun j _ ↦ line_edgeInd_nonneg a b (L j)) (mem_univ i)
    rw [hshape] at hsum
    linarith
  have haux (A K : List V) (hshape : L i = A ++ K) :
      K.Chain' fun a b ↦ 1 ≤ x a b := by
    induction K generalizing A with
    | nil => simp
    | cons a K ih =>
        cases K with
        | nil => simp
        | cons b K =>
            rw [List.chain'_cons]
            refine ⟨hstep A a b K hshape, ?_⟩
            apply ih (A ++ [a])
            simpa [List.append_assoc] using hshape
  exact haux [] (L i) (by simp)

private def capValue (r : V) (L : Fin 3 → List V) (c : V → V → ℝ) : ℝ :=
  c (H r L 0) (H r L 1) + c (H r L 0) (H r L 2) + c (H r L 1) (H r L 2) +
    c (D r L 0) (D r L 1) + c (D r L 0) (D r L 2) + c (D r L 1) (D r L 2)

private theorem cap_half_of_one
    (r : V) (L : Fin 3 → List V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = railValue r c L)
    (u v : V) (hone : 1 ≤ capValue r L (edgeInd u v)) :
    1 / 2 ≤ x u v := by
  have heq := hvalue (edgeInd u v) (edgeInd_symm u v)
  rw [objective_edge_value hx.symm] at heq
  rw [heq]
  unfold railValue
  have hline : 0 ≤ ∑ i, line (edgeInd u v) (L i) :=
    sum_nonneg fun i _ ↦ line_edgeInd_nonneg u v (L i)
  change 0 ≤ ∑ i, line (edgeInd u v) (L i) at hline
  change 1 ≤
    edgeInd u v (H r L 0) (H r L 1) + edgeInd u v (H r L 0) (H r L 2) +
      edgeInd u v (H r L 1) (H r L 2) + edgeInd u v (D r L 0) (D r L 1) +
      edgeInd u v (D r L 0) (D r L 2) + edgeInd u v (D r L 1) (D r L 2) at hone
  linarith

omit [Fintype V] in
private theorem one_le_edgeInd_self (u v : V) : 1 ≤ edgeInd u v u v := by
  by_cases huv : u = v <;> simp [edgeInd, huv]

private theorem head_half
    (r : V) (L : Fin 3 → List V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = railValue r c L)
    {i j : Fin 3} (hij : i ≠ j) : 1 / 2 ≤ x (H r L i) (H r L j) := by
  have pair (u v : V) (hone : 1 ≤ capValue r L (edgeInd u v)) : 1 / 2 ≤ x u v :=
    cap_half_of_one r L hx hvalue u v hone
  have hone01 : 1 ≤ capValue r L (edgeInd (H r L 0) (H r L 1)) := by
    unfold capValue
    have es := one_le_edgeInd_self (H r L 0) (H r L 1)
    have e2 := edgeInd_nonneg (H r L 0) (H r L 1) (H r L 0) (H r L 2)
    have e3 := edgeInd_nonneg (H r L 0) (H r L 1) (H r L 1) (H r L 2)
    have e4 := edgeInd_nonneg (H r L 0) (H r L 1) (D r L 0) (D r L 1)
    have e5 := edgeInd_nonneg (H r L 0) (H r L 1) (D r L 0) (D r L 2)
    have e6 := edgeInd_nonneg (H r L 0) (H r L 1) (D r L 1) (D r L 2)
    linarith
  have hone02 : 1 ≤ capValue r L (edgeInd (H r L 0) (H r L 2)) := by
    unfold capValue
    have es := one_le_edgeInd_self (H r L 0) (H r L 2)
    have e1 := edgeInd_nonneg (H r L 0) (H r L 2) (H r L 0) (H r L 1)
    have e3 := edgeInd_nonneg (H r L 0) (H r L 2) (H r L 1) (H r L 2)
    have e4 := edgeInd_nonneg (H r L 0) (H r L 2) (D r L 0) (D r L 1)
    have e5 := edgeInd_nonneg (H r L 0) (H r L 2) (D r L 0) (D r L 2)
    have e6 := edgeInd_nonneg (H r L 0) (H r L 2) (D r L 1) (D r L 2)
    linarith
  have hone12 : 1 ≤ capValue r L (edgeInd (H r L 1) (H r L 2)) := by
    unfold capValue
    have es := one_le_edgeInd_self (H r L 1) (H r L 2)
    have e1 := edgeInd_nonneg (H r L 1) (H r L 2) (H r L 0) (H r L 1)
    have e2 := edgeInd_nonneg (H r L 1) (H r L 2) (H r L 0) (H r L 2)
    have e4 := edgeInd_nonneg (H r L 1) (H r L 2) (D r L 0) (D r L 1)
    have e5 := edgeInd_nonneg (H r L 1) (H r L 2) (D r L 0) (D r L 2)
    have e6 := edgeInd_nonneg (H r L 1) (H r L 2) (D r L 1) (D r L 2)
    linarith
  have h01 := pair _ _ hone01
  have h02 := pair _ _ hone02
  have h12 := pair _ _ hone12
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · rw [hx.symm]; exact h01
  · exact (hij rfl).elim
  · exact h12
  · rw [hx.symm]; exact h02
  · rw [hx.symm]; exact h12
  · exact (hij rfl).elim

private theorem last_half
    (r : V) (L : Fin 3 → List V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = railValue r c L)
    {i j : Fin 3} (hij : i ≠ j) : 1 / 2 ≤ x (D r L i) (D r L j) := by
  have pair (u v : V) (hone : 1 ≤ capValue r L (edgeInd u v)) : 1 / 2 ≤ x u v :=
    cap_half_of_one r L hx hvalue u v hone
  have hone01 : 1 ≤ capValue r L (edgeInd (D r L 0) (D r L 1)) := by
    unfold capValue
    have es := one_le_edgeInd_self (D r L 0) (D r L 1)
    have e1 := edgeInd_nonneg (D r L 0) (D r L 1) (H r L 0) (H r L 1)
    have e2 := edgeInd_nonneg (D r L 0) (D r L 1) (H r L 0) (H r L 2)
    have e3 := edgeInd_nonneg (D r L 0) (D r L 1) (H r L 1) (H r L 2)
    have e5 := edgeInd_nonneg (D r L 0) (D r L 1) (D r L 0) (D r L 2)
    have e6 := edgeInd_nonneg (D r L 0) (D r L 1) (D r L 1) (D r L 2)
    linarith
  have hone02 : 1 ≤ capValue r L (edgeInd (D r L 0) (D r L 2)) := by
    unfold capValue
    have es := one_le_edgeInd_self (D r L 0) (D r L 2)
    have e1 := edgeInd_nonneg (D r L 0) (D r L 2) (H r L 0) (H r L 1)
    have e2 := edgeInd_nonneg (D r L 0) (D r L 2) (H r L 0) (H r L 2)
    have e3 := edgeInd_nonneg (D r L 0) (D r L 2) (H r L 1) (H r L 2)
    have e4 := edgeInd_nonneg (D r L 0) (D r L 2) (D r L 0) (D r L 1)
    have e6 := edgeInd_nonneg (D r L 0) (D r L 2) (D r L 1) (D r L 2)
    linarith
  have hone12 : 1 ≤ capValue r L (edgeInd (D r L 1) (D r L 2)) := by
    unfold capValue
    have es := one_le_edgeInd_self (D r L 1) (D r L 2)
    have e1 := edgeInd_nonneg (D r L 1) (D r L 2) (H r L 0) (H r L 1)
    have e2 := edgeInd_nonneg (D r L 1) (D r L 2) (H r L 0) (H r L 2)
    have e3 := edgeInd_nonneg (D r L 1) (D r L 2) (H r L 1) (H r L 2)
    have e4 := edgeInd_nonneg (D r L 1) (D r L 2) (D r L 0) (D r L 1)
    have e5 := edgeInd_nonneg (D r L 1) (D r L 2) (D r L 0) (D r L 2)
    linarith
  have h01 := pair _ _ hone01
  have h02 := pair _ _ hone02
  have h12 := pair _ _ hone12
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · rw [hx.symm]; exact h01
  · exact (hij rfl).elim
  · exact h12
  · rw [hx.symm]; exact h02
  · rw [hx.symm]; exact h12
  · exact (hij rfl).elim

omit [Fintype V] [DecidableEq V] in
private theorem jump_rail_nodup {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (i : Fin 3) : (L i).Nodup := by
  fin_cases i <;> simp only [List.nodup_append] at hall ⊢ <;> tauto

omit [Fintype V] [DecidableEq V] in
private theorem jump_rails_disjoint {L : Fin 3 → List V}
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) {i j : Fin 3} (hij : i ≠ j)
    {v : V} (hi : v ∈ L i) : v ∉ L j := by
  simp only [List.nodup_append] at hall
  fin_cases i <;> fin_cases j <;> simp_all [List.Disjoint] <;> aesop

omit [Fintype V] [DecidableEq V] in
private theorem jump_H_mem (r : V) (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) : H r L i ∈ L i := by
  have hne : L i ≠ [] := by
    intro h
    have hi := hL i
    simp [h] at hi
  obtain ⟨a, K, h⟩ := List.exists_cons_of_ne_nil hne
  simp [H, h]

omit [Fintype V] [DecidableEq V] in
private theorem jump_D_mem (r : V) (L : Fin 3 → List V) (hL : ∀ i, 2 ≤ (L i).length)
    (i : Fin 3) : D r L i ∈ L i := by
  have hne : L i ≠ [] := by
    intro h
    have hi := hL i
    simp [h] at hi
  unfold D
  rw [List.getLast?_eq_getLast_of_ne_nil hne]
  simp

private theorem tail_center_sum
    {x : V → V → ℝ} {T : V → V → V → ℝ}
    (hx : SubtourFeasible x) (hT : Paired x T)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) :
    ∀ (a b : V) (K : List V) (d : V) (e : ℝ),
      (a :: b :: K).Nodup →
      (a :: b :: K).Chain' (fun u v ↦ 1 ≤ x u v) →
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
      have had : a ≠ d := by
        exact fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ by simp)
      have hcenter := hT.center_cost_two_units hx c hc had hab hbd
      change centerCost c T b = c a d at hcenter
      have hrec := tail_center_sum hx hT c hc b d K z e
        (List.nodup_cons.mp hn).2 (List.chain'_cons.mp hchain).2 hlast hend
      rw [List.map_cons, List.sum_cons, hcenter, hrec]
      simp only [skip]
      ring

private theorem rail_center_sum
    (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup) (hL : ∀ i, 2 ≤ (L i).length)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = railValue r c L)
    {T : V → V → V → ℝ} (hT : Paired x T)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((L i).map (centerCost c T)).sum = skip c (L i) +
      (c (N r L i) (H r L j) + c (N r L i) (H r L k)) / 2 +
      (c (P r L i) (D r L j) + c (P r L i) (D r L k)) / 2 := by
  obtain ⟨a, b, K, hfront⟩ : ∃ a b K, L i = a :: b :: K := by
    cases hK : L i with
    | nil =>
        have hi := hL i
        simp [hK] at hi
    | cons a K =>
        cases K with
        | nil =>
            have hi := hL i
            simp [hK] at hi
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
  have haMem : a ∈ L i := by simp [hfront]
  have hbMem : b ∈ L i := by simp [hfront]
  have hpMem : p ∈ L i := by
    rw [← List.mem_reverse, hback]
    simp
  have hjMem := jump_H_mem r L hL j
  have hkMem := jump_H_mem r L hL k
  have hdjMem := jump_D_mem r L hL j
  have hdkMem := jump_D_mem r L hL k
  have hbj : b ≠ H r L j := fun h ↦ jump_rails_disjoint hall hij hbMem (h ▸ hjMem)
  have hbk : b ≠ H r L k := fun h ↦ jump_rails_disjoint hall hik hbMem (h ▸ hkMem)
  have hjkH : H r L j ≠ H r L k := fun h ↦
    jump_rails_disjoint hall hjk hjMem (h ▸ hkMem)
  have hpj : p ≠ D r L j := fun h ↦ jump_rails_disjoint hall hij hpMem (h ▸ hdjMem)
  have hpk : p ≠ D r L k := fun h ↦ jump_rails_disjoint hall hik hpMem (h ▸ hdkMem)
  have hjkD : D r L j ≠ D r L k := fun h ↦
    jump_rails_disjoint hall hjk hdjMem (h ▸ hdkMem)
  have hchain := chain_one r L hx hvalue i
  have hab : 1 ≤ x a b := by
    rw [hfront, List.chain'_cons] at hchain
    exact hchain.1
  have haj : 1 / 2 ≤ x a (H r L j) := by
    rw [← hH]
    exact head_half r L hx hvalue hij
  have hak : 1 / 2 ≤ x a (H r L k) := by
    rw [← hH]
    exact head_half r L hx hvalue hik
  have hhead := hT.center_cost_one_two_halves hx c hc hbj hbk hjkH hab haj hak
  change centerCost c T a =
    (c b (H r L j) + c b (H r L k)) / 2 at hhead
  have hchainRev : (L i).reverse.Chain' (fun u v ↦ 1 ≤ x u v) := by
    rw [List.chain'_reverse]
    exact (chain_one r L hx hvalue i).imp fun u v huv ↦ by
      change 1 ≤ x v u
      rw [hx.symm]
      exact huv
  have hdp : 1 ≤ x d p := by
    rw [hback, List.chain'_cons] at hchainRev
    exact hchainRev.1
  have hdj : 1 / 2 ≤ x d (D r L j) := by
    rw [← hD]
    exact last_half r L hx hvalue hij
  have hdk : 1 / 2 ≤ x d (D r L k) := by
    rw [← hD]
    exact last_half r L hx hvalue hik
  have hend := hT.center_cost_one_two_halves hx c hc hpj hpk hjkD hdp hdj hdk
  change centerCost c T d =
    (c p (D r L j) + c p (D r L k)) / 2 at hend
  have hlast : (b :: K).getLast? = some d := by
    have hget : (L i).getLast? = some d := by
      calc
        (L i).getLast? = (L i).reverse.head? := List.getLast?_eq_head?_reverse
        _ = some d := by rw [hback]; rfl
    rw [hfront] at hget
    simpa using hget
  have htail := tail_center_sum hx hT c hc a b K d
    ((c p (D r L j) + c p (D r L k)) / 2)
    (by simpa [hfront] using jump_rail_nodup hall i)
    (by simpa [hfront] using chain_one r L hx hvalue i) hlast hend
  rw [hfront, List.map_cons, List.sum_cons, hhead, htail, hN, hP]
  ring

omit [Fintype V] in
private theorem sum_toFinset_of_nodup (F : V → ℝ) :
    ∀ K : List V, K.Nodup → ∑ v ∈ K.toFinset, F v = (K.map F).sum
  | [], _ => by simp
  | a :: K, hn => by
      have ha := (List.nodup_cons.mp hn).1
      have ht := (List.nodup_cons.mp hn).2
      simp [ha, sum_toFinset_of_nodup F K ht]

/-- Each full pairing of the three-rail point has the jump objective. -/
theorem paired_jump
    (r : V) (L : Fin 3 → List V)
    (hall : (L 0 ++ L 1 ++ L 2).Nodup)
    (hcover : ∀ v : V, v ∈ L 0 ++ L 1 ++ L 2)
    (hL : ∀ i, 2 ≤ (L i).length)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = railValue r c L)
    {T : V → V → V → ℝ} (hT : Paired x T)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a) :
    objective c (joined T) = averageJump r c L := by
  have hsum : ∑ v, centerCost c T v =
      ((L 0).map (centerCost c T)).sum + ((L 1).map (centerCost c T)).sum +
        ((L 2).map (centerCost c T)).sum := by
    let K := L 0 ++ L 1 ++ L 2
    have hK : K.Nodup := hall
    have hfin : K.toFinset = (univ : Finset V) := by
      ext v
      simp only [List.mem_toFinset, mem_univ, iff_true]
      exact hcover v
    calc
      ∑ v, centerCost c T v = ∑ v ∈ K.toFinset, centerCost c T v := by
        rw [hfin]
      _ = (K.map (centerCost c T)).sum := sum_toFinset_of_nodup _ K hK
      _ = _ := by simp [K, List.map_append, add_assoc]
  have h0 := rail_center_sum r L hall hL hx hvalue hT c hc 0 1 2
    (by decide) (by decide) (by decide)
  have h1 := rail_center_sum r L hall hL hx hvalue hT c hc 1 0 2
    (by decide) (by decide) (by decide)
  have h2 := rail_center_sum r L hall hL hx hvalue hT c hc 2 0 1
    (by decide) (by decide) (by decide)
  rw [objective_joined, hsum, h0, h1, h2]
  unfold averageJump H D
  rw [Fin.sum_univ_three]
  ring

#print axioms paired_jump

end
end RailMixture
