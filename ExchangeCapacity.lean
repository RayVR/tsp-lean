import SpacedExchanges
import EndExchanges

/-!
# Enough unmarked rows for every exchange

At the lower end the single direct uses pay for all possible mergers.
The surplus also pays for the extra exchanges. The next position needs
the adjacent end step. A path of length three needs both end steps there.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset

variable {I : Type} {n k : ℕ} {R : Equiv.Perm (I × Bool)}

section
variable (d : CapRow R) (i : I)

theorem interior {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ n)
    (hu : d.u i = 1) (hl : a = 1 → d.y (i,false) = 0)
    (hr : a = n → d.y (i,true) = 0) : d.permits n i a := by
  refine ⟨by omega,hu,?_,?_,?_⟩
  · rw [straight,if_neg (by omega),if_neg (by omega)]
    split
    next he => rw [hl he]
    rw [if_neg (by omega),hu]
  · rw [straight,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),hu]
  rw [straight,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  split
  next he => rw [hr (by omega)]
  exact hu

end

variable (d : Fin (3*k) → CapRow R) (i : I) {t : ℕ}

/-- At each position select all the rows for the surplus. At position zero
reserve a distinct additional row for each possible merger. -/
theorem reserve (hR : ∀ p, p.1 ≠ (R p).1) (hjoin : ∀ j, (d j).connected)
    (hu : ∑ j, (d j).u i = 2*k + 2*t)
    (hx : ∀ b, ∑ j, (d j).x (i,b) = k + t)
    (hy : ∀ b, (∑ j, (d j).y (i,b)) + t = k)
    (he : ∀ s, 2 * ((univ.filter fun j => (d j).exposed i s).filter
      fun j => (d j).x (i,s) + (d j).y (i,s) = 2).card ≤
        (univ.filter fun j => (d j).exposed i s).card) :
    ∃ S : Fin (3*k) → Finset ℕ, (∀ j, Spaced (S j)) ∧
      (∀ j, ∀ a ∈ S j, (d j).permits n i a) ∧
      ∀ a < n+2, (univ.filter fun j => a ∈ S j).card =
        t + (if a = 0 then (univ.filter fun j => (d j).merges i).card else 0) := by
  classical
  let E (a) := univ.filter fun j => (d j).permits n i a
  let M := univ.filter fun j => (d j).merges i
  have hm : M.card + 2*t ≤ k := by
    have h (j) : (if (d j).merges i then 1 else 0) + (d j).u i ≤ 1 := by
      split
      next h => simp [h.1]
      simpa using (d j).unit i
    have he := sum_le_sum (s := univ) fun j _ => h j
    rw [sum_add_distrib,← card_filter,hu,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] at he
    unfold M
    omega
  obtain ⟨hlo,hhi,hboth⟩ := end_counts (n := n) d i hR hjoin hu hx hy he E
    (fun _ _ h => mem_filter.mpr ⟨mem_univ _,h⟩)
  have hint (a) (ha : 1 ≤ a) (hb : a ≤ n) :
      (if n = 1 then 3*t else 5*t) + M.card ≤ (E a).card := by
    have h (j) : (d j).u i + (if a = 1 ∧ (d j).merges i then 1 else 0) ≤
        (if (d j).permits n i a then 1 else 0) +
          (if a = 1 then (d j).y (i,false) else 0) +
          (if a = n then (d j).y (i,true) else 0) := by
      have hmid := (d j).interior i ha hb
      have := (d j).unit i
      by_cases hm' : a = 1 ∧ (d j).merges i
      · rw [if_pos hm',hm'.2.1,if_pos hm'.1,hm'.2.2.2.1]
        omega
      rw [if_neg hm']
      by_cases hp : (d j).permits n i a
      · rw [if_pos hp]
        omega
      rw [if_neg hp]
      by_contra! hlt
      apply hp
      apply hmid
      · omega
      · intro he
        rw [if_pos he] at hlt
        omega
      · intro he
        rw [if_pos he] at hlt
        omega
    have he := sum_le_sum (s := univ) fun j _ => h j
    simp only [sum_add_distrib,hu,← card_filter] at he
    have := hy true
    have := hy false
    by_cases hn' : n = 1
    · have heq : a = 1 := by omega
      unfold E M
      simp only [heq,hn',true_and,if_true] at he ⊢
      omega
    rw [if_neg hn']
    unfold E
    split_ifs at he <;> try simp only [sum_const_zero] at he
    all_goals omega
  obtain ⟨A,hA,hsep⟩ := spaced_rows n t (t+M.card) t E hlo hhi (fun _ => by unfold M; omega)
    (fun a ha hb => by have := hint a ha hb; split_ifs at this ⊢ <;> omega)
  refine ⟨fun j => (range (n+2)).filter fun a => j ∈ A a,hsep,?_,?_⟩
  · intro j a ha
    obtain ⟨ha,hj⟩ := mem_filter.mp ha
    exact (mem_filter.mp ((hA a (mem_range.mp ha)).1 hj)).2
  intro a ha
  simpa [mem_range,ha,M] using (hA a ha).2.trans
    (show _ = t + if a = 0 then M.card else 0 by split_ifs <;> omega)

#print axioms reserve

end RailBridge.Subdivision.Triangles.CapRow
