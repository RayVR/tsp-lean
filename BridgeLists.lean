import BridgeDirection
import BridgeSplit

/-!
# Equal lists for the two directions of the caps

Six copies clear the denominators for the duplicate edges and the exchange
counts. The second list uses the reverse direction on each cap. The two
lists together have the mean of the two projections.
-/

namespace RailBridge.Subdivision.Triangles.BridgeSplit

open Finset CapRow TSPRealTours

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {n k : ℕ}
    {R : Equiv.Perm (I × Bool)} {S T : J → Finset (I × Bool)} {u : J → I → ℕ} {t : I → ℕ}

omit [Fintype I] in
private theorem six_copies (S : J → Finset (I × Bool)) (p) :
    copies (fun j : J × Fin 6 => S j.1) p = 6 * copies S p := by
  unfold copies
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : p ∈ S j <;> simp [h]

private theorem one_list (h : BridgeSplit R k S T u t) (hn : 2 ≤ n)
    (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2)) (q : I × Bool → ℕ)
    (hq : ∀ p, q p + 2 * copies T p = t p.1 + 2 * copies T (R.symm p)) :
    ∃ l : J × Fin 6 → List (City I (n+2)), (∀ j, IsTour r (l j)) ∧
      ∀ c, (∀ v w, c v w = c w v) → (∑ j, pathCost c r (l j) r) =
        3 * ((2*k : ℕ) : ℝ) * ((∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) +
        (∑ i, offset R c i (t i) (fun b => q (i,b))) + CapRow.excess R (fun p => 2 * copies T p) c := by
  have hu (i) : (∑ j : J × Fin 6, u j.1 i) = 6*(2*k) + 6*t i := by
    simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,← mul_sum,h.quota]
    omega
  refine direction hn hR r (k := 2*k) ?_ (fun j : J × Fin 6 => S j.1) (fun j => T j.1)
    (fun j => u j.1) t (fun p => 2 * copies T p) q (fun j => h.join j.1)
    (fun j => h.apart j.1) ?_ (fun j => h.parity j.1) hu ?_ hq ?_ ?_ ?_ ?_
  · rw [Fintype.card_prod,h.size,Fintype.card_fin]
    omega
  · intro j i
    have hp := h.parity j.1 (i,false)
    dsimp only at hp ⊢
    omega
  · intro p
    rw [six_copies]
    dsimp only
    omega
  · intro p
    have := h.balance p
    have := hq p
    omega
  · intro p
    rw [six_copies]
    exact ⟨3 * copies S p,by omega⟩
  · intro p
    rw [six_copies,six_copies]
    have := h.edges p
    omega
  intro p
  have he : spaces (fun j : J × Fin 6 => S j.1) (fun j => T j.1) (fun j => u j.1 (R p).1)
      p (R.symm p) = 6 * spaces S T (fun j => u j (R p).1) p (R.symm p) := by
    unfold spaces
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [six_copies,six_copies,he]
  have := (h.room p).1
  omega

theorem both_lists (h : BridgeSplit R k S T u t) (hn : 2 ≤ n)
    (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2)) :
    ∃ l : (J × Fin 6) ⊕ (J × Fin 6) → List (City I (n+2)), (∀ j, IsTour r (l j)) ∧
      ∀ c, (∀ v w, c v w = c w v) → (∑ j, pathCost c r (l j) r) =
        6 * k * (((∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) +
          ((∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R.symm p)) + c (inner n p) (tip _ (R.symm p))))) := by
  let q (p : I × Bool) := t p.1 + 2 * copies T (R.symm p) - 2 * copies T p
  let q' (p : I × Bool) := t p.1 + 2 * copies T p - 2 * copies T (R.symm p)
  have hq (p) : q p + 2 * copies T p = t p.1 + 2 * copies T (R.symm p) :=
    Nat.sub_add_cancel (h.balance p).1
  have hqr (p) : q' p + 2 * copies T (R.symm p) = t p.1 + 2 * copies T p :=
    Nat.sub_add_cancel (h.balance p).2
  have hsum (p) : q p + q' p = 2*t p.1 := by have := hq p; have := hqr p; omega
  have hr (p) : p.1 ≠ (R.symm p).1 := by simpa using (hR (R.symm p)).symm
  obtain ⟨l,hl,hc⟩ := h.one_list hn hR r q hq
  obtain ⟨l',hl',hc'⟩ := h.reverse.one_list hn hr r q' fun p => by
    simpa only [reverse_copies,Equiv.symm_symm,Equiv.symm_apply_apply] using hqr p
  refine ⟨Sum.elim l l',?_,fun c hs => ?_⟩
  · rintro (j|j)
    · exact hl j
    exact hl' j
  have hzero : (∑ i, offset R c i (t i) (fun b => q (i,b))) +
      (∑ i, offset R.symm c i (t i) (fun b => q' (i,b))) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => offset_add R R.symm c hs i _ fun b => hsum (i,b)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hc c hs,hc' c hs,reverse_copies,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [add_add_add_comm,excess_add R (fun p => 2 * copies T p),add_zero,add_add_add_comm,hzero,add_zero]
  ring

#print axioms both_lists

end RailBridge.Subdivision.Triangles.BridgeSplit
