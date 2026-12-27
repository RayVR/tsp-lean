import SixBlocks.Tutte
import SixBlocks.Separation

/-!
# A two-factor with fixed colors at the ports

Give each city two seats. Each internal edge has a tip at each end.
A red link has one tip. A blue link has none.
-/

namespace RailBridge.SixBlock
open Finset Paired PairRank
open Uniform hiding tip
noncomputable section

inductive Chip (V E : Type)
  | seat : V → Bool → Chip V E
  | tip : V → E → Chip V E
  deriving DecidableEq

open Chip

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {x : E → Bool}
    {F : Finset (Finset (Chip V E))} {a : Finset (Chip V E)} {v : V} {e : E}

/-- A tip can use a local seat or the other tip of its edge. -/
def adjacent : Chip V E → Chip V E → Prop
  | seat _ _, seat _ _ => False
  | seat u _, tip w _ => u = w
  | tip u _, seat w _ => u = w
  | tip u i, tip w j => u ≠ w ∧ i = j

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem adjacent_symm ⦃m n : Chip V E⦄ (h : adjacent m n) : adjacent n m := by
  cases m <;> cases n <;> simp [adjacent,eq_comm] at h ⊢ <;> tauto

def pile (g : E → V × V) (S : Finset V) (x : E → Bool) (v : V) : Finset (Chip V E) :=
  insert (seat v false) (insert (seat v true)
    (((star g v).filter fun e => e ∈ inside g S ∨ x e = true).image (tip v)))

def board (g : E → V × V) (S : Finset V) (x : E → Bool) : Finset (Chip V E) :=
  S.biUnion (pile g S x)

@[simp] theorem seat_mem {b : Bool} :
    seat v b ∈ board g S x ↔ v ∈ S := by
  cases b <;> simp [board,pile]

@[simp] theorem tip_mem :
    tip v e ∈ board g S x ↔ v ∈ S ∧ e ∈ star g v ∧ (e ∈ inside g S ∨ x e = true) := by
  simp [board,pile,and_assoc]

omit [DecidableEq E] in
theorem sum_incidence (hl : ∀ e, (g e).1 ≠ (g e).2) (S : Finset V) (f : V → E → ℤ) :
    ∑ v ∈ S, ∑ e ∈ star g v, f v e =
      ∑ e ∈ inside g S, (f (g e).1 e + f (g e).2 e) + ∑ e ∈ border g S, f (pin g S e) e := by
  simp_rw [Paired.star,sum_filter]
  rw [sum_comm,inside,border,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have he := hl e
  have heq (v) :
      (if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then f v e else 0) =
        (if v = (g e).1 then f v e else 0) + (if v = (g e).2 then f v e else 0) := by
    by_cases h : v = (g e).1
    · simp [h,he,Ne.symm he]
    by_cases h' : v = (g e).2
    · simp [h',he,Ne.symm he]
    simp [h,h',Ne.symm h,Ne.symm h']
  simp_rw [heq]
  rw [sum_add_distrib]
  by_cases h₁ : (g e).1 ∈ S <;> by_cases h₂ : (g e).2 ∈ S <;> simp [h₁,h₂,pin]

theorem sum_board (hl : ∀ e, (g e).1 ≠ (g e).2) (S : Finset V) (x : E → Bool)
    (f : Chip V E → ℤ) :
    ∑ t ∈ board g S x, f t =
      (∑ v ∈ S, (f (seat v false) + f (seat v true))) +
      (∑ e ∈ inside g S, (f (tip (g e).1 e) + f (tip (g e).2 e))) +
      ∑ e ∈ border g S, (if x e then f (tip (pin g S e) e) else 0) := by
  have hd : (S : Set V).PairwiseDisjoint (pile g S x) := by
    intro u _ v _ h
    refine disjoint_left.mpr fun y hu hv => ?_
    cases y with
    | seat w b =>
      cases b <;> simp [pile] at hu hv <;> exact h (hu.symm.trans hv)
    | tip w e =>
      simp [pile] at hu hv
      exact h (hu.2.trans hv.2.symm)
  let w v e := if e ∈ inside g S ∨ x e = true then f (tip v e) else 0
  have hsum (v) : (∑ t ∈ pile g S x v, f t) =
      f (seat v false) + f (seat v true) + ∑ e ∈ star g v, w v e := by
    rw [pile,sum_insert (by simp),sum_insert (by simp),sum_image (by
      intro a _ b _ he; exact Chip.tip.inj he |>.2),sum_filter,add_assoc]
  rw [board,sum_biUnion hd]
  simp_rw [hsum]
  rw [sum_add_distrib,sum_incidence hl,← add_assoc]
  congr 1
  · congr 1
    exact sum_congr rfl fun e he => by simp only [w,he,true_or,if_true]
  · refine sum_congr rfl fun e he => ?_
    have hn : e ∉ inside g S := fun h =>
      mem_border.mp he (iff_of_true (mem_inside.mp h).1 (mem_inside.mp h).2)
    simp only [w,hn,false_or]

theorem board_even (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Even (∑ e ∈ border g S, (x e).toNat)) :
    (board g S x).card % 2 = 0 := by
  have he := sum_board hl S x (fun _ => 1)
  have ht (e) : (if x e then (1 : ℤ) else 0) = (x e).toNat := by cases x e <;> simp
  simp_rw [ht,← Nat.cast_sum] at he
  obtain ⟨m,hm⟩ := hx
  simp [hm] at he
  omega

#print axioms board_even

end
end RailBridge.SixBlock
