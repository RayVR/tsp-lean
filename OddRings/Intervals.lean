import OddRings.Bundles
import OddRings.Frame

/-!
# Cuts between the gaps

For each pair of positions, take the blocks from the first
position up to the second. The interval has odd order exactly
when the two positions have different parity.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type}

def wireAt (i : Fin 8) (j : Fin 3) : Wire E :=
  Fin.cases (.inr (.inl (j,false))) (fun t => .inr (.inr (.inr (t,j)))) i

def gap (E : Type) [DecidableEq E] (i : Fin 8) : Finset (Wire E) :=
  univ.image (wireAt i)

def between (i j t : Fin 8) : Bool := decide (i ≤ t) ^^ decide (j ≤ t)

def interval (V : Type) [DecidableEq V] [Fintype V] (i j : Fin 8) : Finset (V ⊕ Town) :=
  univ.filter fun x => Sum.elim (fun _ => false) (fun y => between i j y.1) x

private theorem unique {i l : Fin 8} {a b : Fin 3}
    (h : wireAt (E := E) i a = wireAt l b) : i = l ∧ a = b := by
  cases i using Fin.cases <;> cases l using Fin.cases <;> simp_all [wireAt]

variable [DecidableEq E] [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
private theorem gap_disjoint {i j : Fin 8} (h : i ≠ j) : Disjoint (gap E i) (gap E j) := by
  refine disjoint_left.mpr fun e he hd => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  obtain ⟨b,_,hb⟩ := mem_image.mp hd
  exact h (unique hb).1.symm

private theorem size (i j : Fin 8) : (interval V i j).card =
    9 * (∑ t, if between i j t then 1 else 0) := by
  rw [interval,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,mul_sum]
  simp [Site, apply_ite Finset.card]

variable [Fintype E]

private theorem interval_cut (g : E ⊕ Fin 3 → V × V) {i j : Fin 8} (h : i ≠ j) :
    border (ring g) (interval V i j) = gap E i ∪ gap E j := by
  have h₀ : between i j 0 = true ↔ i = 0 ∨ j = 0 := by
    simp [between]
    omega
  have h₇ : between i j 7 = false := by
    simp [between,show i ≤ 7 by omega,show j ≤ 7 by omega]
  have hm (t : Fin 7) : between i j t.castSucc ≠ between i j t.succ ↔
      i = t.succ ∨ j = t.succ := by
    exact (by decide +kernel : ∀ t : Fin 7, ∀ i j : Fin 8, i ≠ j →
      (between i j t.castSucc ≠ between i j t.succ ↔ i = t.succ ∨ j = t.succ)) t i j h
  ext e
  rw [mem_border,mem_union]
  rcases e with e|⟨a,_|_⟩|⟨s,e⟩|⟨t,a⟩
  · simp [ring,extend,interval,gap]
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [wireAt]
  · simp [ring,extend,interval,gap,pins,side,h₀]
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [wireAt]
  · simp [ring,extend,interval,gap,pins,side,h₇]
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [wireAt]
  · simp [ring,extend,interval,gap,road]
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [wireAt]
  · simp [ring,extend,interval,gap,road,← Bool.eq_iff_iff,hm]
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [wireAt,eq_comm]

def place (b : Bool) (i : Fin 4) : Fin 8 :=
  ⟨2*i.val + b.toNat,by cases b <;> simp <;> omega⟩

theorem four_gaps (g : E ⊕ Fin 3 → V × V) (b : Bool) :
    Gaps (ring g) univ (fun i => gap E (place b i)) := by
  constructor
  · intro i
    change (gap E (place b i)).card = 3
    rw [gap,card_image_of_injective]
    · simp
    · exact fun _ _ h => (unique h).2
  intro i j h
  have hn : place b i ≠ place b j := by simp [place,Fin.ext_iff]; omega
  refine ⟨gap_disjoint hn,interval V _ _,subset_univ _,?_,interval_cut _ hn⟩
  rw [size,Nat.even_iff]
  clear hn h
  revert b i j
  decide

theorem color_obstruction (g : E ⊕ Fin 3 → V × V) {k : Wire E → Fin 4}
    (hp : Proper (ring g) k) :
    ∃ S : Finset (V ⊕ Town), Even S.card ∧ (border (ring g) S).card = 6 ∧
      ∃ d, 4 ≤ (edges k d ∩ border (ring g) S).card := by
  have hn : place false 0 ≠ place true 0 := by decide
  have ho : Odd (interval V (place false 0) (place true 0)).card := by
    rw [size,Nat.odd_iff]
    decide
  obtain ⟨S,_,hS⟩ := four_on_six hp (four_gaps g false) (four_gaps g true) (gap_disjoint hn) ho
    (interval_cut g hn)
  exact ⟨S,hS⟩

#print axioms color_obstruction

end
end RailBridge.OddRing
