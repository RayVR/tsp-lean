import SixBlocks.Repaired

/-!
# A new city on two edges

Subdivide the two edges at the same new city. Each half keeps its old
color. Each old city retains its degrees. The new city has degree four
and even degree in each color.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V D K : Type} [Fintype V] [Fintype D] [Fintype K]
    {g : D ⊕ K × Bool → V × V} {n : ℕ} {p : Fin n → D ⊕ K × Bool → Bool}
    {Z : Fin n × Bool → Finset (D ⊕ K × Bool)}

/-- Each index in K specifies two edges and one new city. -/
def pinch (g : D ⊕ K × Bool → V × V) : D ⊕ (K × Bool) × Bool → (V ⊕ K) × (V ⊕ K)
  | .inl e => (.inl (g (.inl e)).1,.inl (g (.inl e)).2)
  | .inr (u,b) => (.inl (side (g (.inr u)) b),.inr u.1)

def strands (x : D ⊕ K × Bool → Bool) : D ⊕ (K × Bool) × Bool → Bool
  | .inl e => x (.inl e)
  | .inr (u,_) => x (.inr u)

omit [Fintype V] [Fintype D] [Fintype K] in
theorem pinch_loopless (hl : ∀ e, (g e).1 ≠ (g e).2) : ∀ e, (pinch g e).1 ≠ (pinch g e).2 := by
  rintro (e|⟨u,b⟩)
  · simpa [pinch] using hl (.inl e)
  simp [pinch]

omit [Fintype V] in
theorem pinch_sum {A : Type} [AddCommMonoid A] (g : D ⊕ K × Bool → V × V)
    (x : D ⊕ K × Bool → Bool) (b : Bool) (f : V ⊕ K → A) :
    (∑ e ∈ color (strands x) b, (f (pinch g e).1 + f (pinch g e).2)) =
    (∑ e ∈ color x b, (f (.inl (g e).1) + f (.inl (g e).2))) +
     ∑ u : K × Bool, if x (.inr u) = b then f (.inr u.1) + f (.inr u.1) else 0 := by
  simp only [color,sum_filter,Fintype.sum_sum_type]
  rw [add_assoc]
  congr 1
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : x (.inr u) = b <;>
    simp [Fintype.sum_bool,h,pinch,strands,side,add_comm,add_left_comm,add_assoc]

omit [Fintype V] in
theorem pinch_even {x : D ⊕ K × Bool → Bool} {b : Bool} (he : EvenState g (color x b)) :
    EvenState (pinch g) (color (strands x) b) := by
  intro f
  rw [pinch_sum]
  simpa [zmod_two_double] using he (f ∘ Sum.inl)

theorem pinch_regular (hr : ∀ f : V → ℕ,
    (∑ e, (f (g e).1 + f (g e).2)) = 4 * ∑ v, f v) (f : V ⊕ K → ℕ) :
    (∑ e, (f (pinch g e).1 + f (pinch g e).2)) = 4 * ∑ v, f v := by
  have h := pinch_sum g (fun _ => true) true f
  have he : color (strands fun _ : D ⊕ K × Bool => true) true = univ := by
    ext e
    rcases e with e|⟨u,b⟩ <;> simp [strands,color]
  rw [he,show color (fun _ : D ⊕ K × Bool => true) true = univ by simp [color]] at h
  rw [h,hr (fun v => f (.inl v)),Fintype.sum_sum_type,mul_add]
  simp only [↓reduceIte,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  ring

#print axioms pinch_even
#print axioms pinch_regular

end
end RailBridge.SixBlock
