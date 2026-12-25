import SixColorRepairs
import PairedEdges
import EulerSwitchPrice

/-!
# Four odd incidences at each port in six rows

Use two balanced binary edge tables. At each label at least one
of them must change. The third table is the sum. The two colors
of each table give six rows with explicit edge counts.
-/

namespace RailBridge.Chords

open Finset Paired Pairs Subdivision.LineCore
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}
    {K T : Finset (I × Bool)} {x y : I × Bool → 𝔽}

private theorem repair_bit (b : Bool) (a c : 𝔽) (s t : ℕ)
    (hs : s = 2 ∨ s = 0) (ht : t = 2 ∨ t = 0) :
    ((if decide (a = 1) = b then 1 else s) + (if decide (c = 1) = b then 1 else t)) % 2 =
      if a + c = 1 then 1 else 0 := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> revert b a c <;> decide

/-- All six rows have equal weight. The tree is arbitrary.
A repair uses two copies of an edge. -/
theorem six_port_rows (hx : balanced R x) (hy : balanced R y)
    (hm : ∀ i, change R x (i,false) = 1 ∨ change R y (i,false) = 1)
    (hc : ∀ b, Connected (edge R) (color (fun p => decide (x p = 1)) b ∪ K))
    (ht : Connected (edge R) T) :
    ∃ f : Fin 3 × Bool → I × Bool → ℕ,
      (∀ j p, portBit R (f j) p = portBit R (f j) (p.1,false)) ∧
      (∀ i, portTotal R f i = 4) ∧
      (∀ j, Connected (edge R) (univ.filter fun p => 0 < f j p)) ∧
      (∀ j p, f j p ≤ 2) ∧
      ∀ p, (∑ j, f j p) ≤ 3 + 2 * ((if p ∈ T then 1 else 0) +
        2 * (if p ∈ K then 1 else 0)) := by
  let q := ![x,y,x+y]
  let c (i : Fin 3) (p) := decide (q i p = 1)
  have hz : balanced R (x+y) := by
    rw [balanced_iff,map_add,balanced_iff.mp hx,balanced_iff.mp hy,add_zero]
  have hq (i : Fin 3) : balanced R (q i) := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have he : ![c 0,c 1,fun p => c 0 p ^^ c 1 p] = c := by
    funext i p
    fin_cases i
    · rfl
    · rfl
    exact (show ∀ a b : 𝔽, (decide (a = 1) ^^ decide (b = 1)) = decide (a+b = 1)
      by decide) (x p) (y p)
  obtain ⟨F,hF,hcap⟩ := six_color_repairs (x := c 0)
    (connected_mono ht (subset_univ T)) hc ht (c 1)
  rw [he] at hF
  let A (j : Fin 3 × Bool) := color (c j.1) j.2
  let f (j) (p) : ℕ := if p ∈ A j then 1 else if p ∈ F j then 2 else 0
  have hb (j : Fin 3 × Bool) (p) : portBit R (f j) p =
      if change R (q j.1) p = 1 then 1 else 0 := by
    simp only [portBit,f,A,color,mem_filter,mem_univ,true_and,c,Pairs.change]
    apply repair_bit <;> split <;> simp
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · rintro j ⟨i,b⟩
    rw [hb,hb]
    cases b
    · rfl
    simp only [hq j.1 i]
  · intro i
    simp only [portTotal,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool,hb,
      show q 0 = x from rfl, show q 1 = y from rfl, show q 2 = x+y from rfl, change_add]
    exact (show ∀ a b : 𝔽, a = 1 ∨ b = 1 →
      ((if a = 1 then 1 else 0) + (if a = 1 then 1 else 0)) +
      ((if b = 1 then 1 else 0) + (if b = 1 then 1 else 0)) +
      ((if a+b = 1 then 1 else 0) + (if a+b = 1 then 1 else 0)) = (4:ℕ)
      by decide) _ _ (hm i)
  · intro j
    apply connected_mono (hF j)
    intro p hp
    have hh : p ∈ A j ∨ p ∈ F j := mem_union.mp hp
    simp only [mem_filter,mem_univ,true_and,f]
    split_ifs <;> first | decide | tauto
  · intro j p
    unfold f
    split_ifs <;> decide
  intro p
  have hu : (∑ j, if p ∈ A j then 1 else (0:ℕ)) = 3 := by
    rw [Fintype.sum_prod_type]
    have hh (i : Fin 3) : (∑ b : Bool, if p ∈ A (i,b) then 1 else (0:ℕ)) = 1 := by
      cases h : c i p <;> simp [Fintype.sum_bool,A,color,h]
    simp only [hh]
    simp
  calc
    _ ≤ ∑ j, ((if p ∈ A j then 1 else 0) + 2 * (if p ∈ F j then 1 else 0)) := by
      refine sum_le_sum fun j _ => ?_
      unfold f
      split_ifs <;> decide
    _ ≤ _ := by
      rw [sum_add_distrib,hu,← mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hcap p)) _

#print axioms six_port_rows

end
end RailBridge.Chords
