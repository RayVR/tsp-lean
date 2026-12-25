import BridgeSites
import PathExchangeTotals

/-!
# Different exchange counts at the two ends

A bridge uses a step at each end. The difference in bridge counts at a port
can change its exchange count. Use three copies so that each interior position
can absorb part of the difference. Reversal cancels the change.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset

variable {I J : Type} [DecidableEq I] {R : Equiv.Perm (I × Bool)} {n k : ℕ}

private theorem end_free (hn : 2 ≤ n) (d : CapRow R) (T : Finset (I × Bool))
    (i : I) (b : Bool) (hx : d.x (i,b) = 1) (hy : d.y (i,b) = 0)
    (ht : (i,b) ∉ ends R T) :
    d.freeAt T n i (if b then n+1 else 0) := by
  have h := d.balance (i,b)
  have hu : d.u i = 1 := by have := d.unit i; dsimp only at h; omega
  cases b <;> simp only [freeAt,permits,straight,hu,hx,hy,Bool.false_eq_true,if_true,if_false] <;>
    split_ifs <;> simp_all only [not_false_eq_true,forall_const,and_true,true_and,not_true_eq_false,
      IsEmpty.forall_iff, Nat.sub_zero] <;> omega

/-- The two end counts and the common count at the interior positions. -/
def demand (n t : ℕ) (q : Bool → ℕ) (a : ℕ) : ℕ :=
  if a = 0 then 3*q false else if a = n+1 then 3*q true else 5*t - q false - q true

variable [Fintype J]

theorem bridge_reserve (hn : 2 ≤ n) (d : J → CapRow R) (T : J → Finset (I × Bool))
    (i : I) (t : ℕ) (q : Bool → ℕ) (hu : ∑ j, (d j).u i = 6*k + 6*t)
    (ht : 2*t ≤ k) (hq : ∀ b, q b ≤ 2*t)
    (hx : ∀ b, ∑ j, (d j).x (i,b) = 3*k + 3*q b)
    (hy : ∀ b, (∑ j, ((d j).y (i,b) + if (i,b) ∈ ends R (T j) then 1 else 0)) + 3*t = 3*k) :
    ∃ S : J → Finset ℕ, (∀ j, Spaced (S j)) ∧ (∀ j, ∀ a ∈ S j, (d j).freeAt (T j) n i a) ∧
      ∀ a < n+2, (univ.filter fun j => a ∈ S j).card =
        demand n t q a + if a = 0 then (univ.filter fun j => (d j).merges i).card else 0 := by
  classical
  let E (a) := univ.filter fun j => (d j).freeAt (T j) n i a
  let M := univ.filter fun j => (d j).merges i
  have hend (b : Bool) : 3*q b + M.card ≤ (E (if b then n+1 else 0)).card := by
    have h (j) : (d j).x (i,b) + (if (d j).merges i then 1 else 0) ≤
        (if (d j).freeAt (T j) n i (if b then n+1 else 0) then 1 else 0) +
          ((d j).y (i,b) + if (i,b) ∈ ends R (T j) then 1 else 0) := by
      by_cases hm : (d j).merges i
      · have h₁ : (d j).y (i,b) = 1 := by cases b; exact hm.2.2.1; exact hm.2.2.2.2
        have h₀ : (d j).x (i,b) = 0 := by cases b; exact hm.2.1; exact hm.2.2.2.1
        rw [h₁,h₀,if_pos hm]
        omega
      rw [if_neg hm]
      have := (d j).direct (i,b)
      by_cases hf : (d j).freeAt (T j) n i (if b then n+1 else 0)
      · rw [if_pos hf]
        omega
      rw [if_neg hf]
      by_cases he : (i,b) ∈ ends R (T j)
      · rw [if_pos he]
        omega
      rw [if_neg he]
      by_cases hle : (d j).x (i,b) ≤ (d j).y (i,b)
      · omega
      exact (hf (end_free hn _ _ _ _ (by omega) (by omega) he)).elim
    have hs := sum_le_sum (s := univ) fun j _ => h j
    have hy' := hy b
    rw [sum_add_distrib] at hy'
    simp only [sum_add_distrib,hx,← card_filter] at hs
    rw [← card_filter] at hy'
    unfold M E
    omega
  have hint (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ n) :
      3*k + 9*t + M.card ≤ (E a).card := by
    let b := decide (a = n)
    have h (j) : (d j).u i + (if (d j).merges i then 1 else 0) ≤
        (if (d j).freeAt (T j) n i a then 1 else 0) +
          ((d j).y (i,b) + if (i,b) ∈ ends R (T j) then 1 else 0) := by
      by_cases hm : (d j).merges i
      · have h₁ : (d j).y (i,b) = 1 := by cases b; exact hm.2.2.1; exact hm.2.2.2.2
        rw [h₁,hm.1,if_pos hm]
        omega
      rw [if_neg hm]
      have := (d j).unit i
      by_cases hf : (d j).freeAt (T j) n i a
      · rw [if_pos hf]
        omega
      rw [if_neg hf]
      by_cases he : (i,b) ∈ ends R (T j)
      · rw [if_pos he]
        omega
      rw [if_neg he]
      by_cases h0 : (d j).u i = 0
      · omega
      by_cases h1 : (d j).y (i,b) ≠ 0
      · omega
      have hy : (d j).y (i,b) = 0 := by omega
      have hlo : a = 1 → b = false := fun h => decide_eq_false (by omega)
      have hhi : a = n → b = true := fun h => decide_eq_true h
      exfalso
      apply hf
      refine ⟨(d j).interior i ha ha' (by omega) (fun h => hlo h ▸ hy) (fun h => hhi h ▸ hy),?_,?_⟩
      · intro hm'
        by_cases h : a = 1
        · exact (he (by rw [hlo h]; exact hm')).elim
        omega
      intro hm'
      by_cases h : a = n
      · exact (he (by rw [hhi h]; exact hm')).elim
      omega
    have hs := sum_le_sum (s := univ) fun j _ => h j
    have hy' := hy b
    rw [sum_add_distrib] at hy'
    simp only [sum_add_distrib,hu,← card_filter] at hs
    rw [← card_filter] at hy'
    unfold M E
    omega
  obtain ⟨A,hA,hsep⟩ := spaced_rows n (5*t - q false - q true) (3*q false + M.card)
    (3*q true) E (hend false) (by have h := hend true; simp only [if_true] at h; omega)
    (fun h => by omega) (fun a ha hb => by
      have := hint a ha hb
      rw [if_neg (by omega)]
      have := hq true
      have := hq false
      omega)
  refine ⟨fun j => (range (n+2)).filter fun a => j ∈ A a,hsep,?_,?_⟩
  · intro j a ha
    obtain ⟨ha,hj⟩ := mem_filter.mp ha
    exact (mem_filter.mp ((hA a (mem_range.mp ha)).1 hj)).2
  intro a ha
  simp only [mem_filter,mem_range,ha,true_and,filter_mem_eq_inter,univ_inter,(hA a ha).2,demand]
  unfold M
  split_ifs <;> omega

#print axioms bridge_reserve

end RailBridge.Subdivision.Triangles.CapRow
