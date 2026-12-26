import CostCoupling

/-!
# Fixed state laws and simultaneous capacities

Each pair has a vector of loads. The scalar price test can select
a different coupling for each vector of nonnegative prices.
-/

namespace RailBridge.Interface
open Finset
open scoped Matrix
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    {p : I → ℝ} {q : J → ℝ} {l : X → I} {r : Y → J} {R : X → Y → Prop}

open Classical

variable {E : Type} [Fintype E] {use : X → Y → E → ℝ} {cap : E → ℝ}

/-- One law must meet all the simultaneous budgets. -/
def WithinCaps (p : I → ℝ) (q : J → ℝ) (l : X → I) (r : Y → J) (R : X → Y → Prop)
    (use : X → Y → E → ℝ) (cap : E → ℝ) : Prop :=
  ∃ z, Law p q l r R z ∧ ∀ e, (∑ t, z t * use t.val.1 t.val.2 e) ≤ cap e

/-- Edge prices can test a single law for all the budgets, with both state marginals fixed. -/
theorem withinCaps_iff :
    WithinCaps p q l r R use cap ↔
    ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      Pays p q l r R (fun x y => use x y ⬝ᵥ w) (cap ⬝ᵥ w) := by
  constructor
  · rintro ⟨z,hz,he⟩ w hw
    refine ⟨z,hz,?_⟩
    simp only [dotProduct,mul_sum,← mul_assoc]
    rw [sum_comm]
    exact sum_le_sum fun e _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (he e) (hw e)
  intro h
  let P := {t : X × Y // R t.1 t.2}
  let D := I ⊕ J ⊕ E
  let g : P ⊕ E → D → ℝ := Sum.elim
    (fun t => Sum.elim (fun i => if i = l t.val.1 then 1 else 0)
      (Sum.elim (fun j => if j = r t.val.2 then 1 else 0) (use t.val.1 t.val.2)))
    (fun e => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (fun k => if k = e then 1 else 0)))
  let b : Unit → D → ℝ := fun _ =>
    Sum.elim (fun i => -p i) (Sum.elim (fun j => -q j) (fun e => -cap e))
  have halt (d : D → ℝ) (hd : ∀ t, 0 ≤ g t ⬝ᵥ d) : ∃ k, b k ⬝ᵥ d ≤ 0 := by
    let w (e : E) := d (.inr (.inr e))
    have hw (e : E) : 0 ≤ w e := by
      simpa [D,g,dotProduct,Fintype.sum_sum_type,w,ite_mul] using hd (.inr e)
    have he := (h w hw).bound (fun i => -d (.inl i)) (fun j => -d (.inr (.inl j)))
      (fun x y hxy => by
        have hh := hd (.inl ⟨(x,y),hxy⟩)
        simp [D,g,dotProduct,Fintype.sum_sum_type,ite_mul] at hh
        dsimp only [w,dotProduct]
        linarith)
    refine ⟨(),?_⟩
    simp [D,b,dotProduct,Fintype.sum_sum_type,neg_mul,sum_neg_distrib]
    simp only [mean,dotProduct,w,mul_neg,sum_neg_distrib] at he
    linarith
  obtain ⟨a,v,ha,_,hv,he⟩ := MixedFarkas.mixed_alternative g b halt
  rw [Fintype.sum_unique] at hv
  let z (t : P) := a (.inl t)
  refine ⟨z,⟨fun t => ha (.inl t),?_⟩,?_⟩
  · intro u v'
    have hi (i : I) : (∑ t, if i = l t.val.1 then z t else 0) = p i := by
      have hi' := he (.inl i)
      simp [b,g,Fintype.sum_sum_type,hv,mul_ite] at hi'
      unfold z
      linarith
    have hj (j : J) : (∑ t, if j = r t.val.2 then z t else 0) = q j := by
      have hj' := he (.inr (.inl j))
      simp [b,g,Fintype.sum_sum_type,hv,mul_ite] at hj'
      unfold z
      linarith
    simp only [mean,← hi,← hj,mul_add,sum_add_distrib,sum_mul,ite_mul,zero_mul]
    congr 1
    · symm
      rw [sum_comm]
      simp [P]
    · symm
      rw [sum_comm]
      simp [P]
  intro e
  have hi := he (.inr (.inr e))
  simp [g,b,Fintype.sum_sum_type,hv,mul_ite] at hi
  unfold z
  linarith only [hi, ha (.inr e)]

#print axioms withinCaps_iff

end
end RailBridge.Interface
