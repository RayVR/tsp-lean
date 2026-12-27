import LinkPaths.Turns
import QuarticWalkCost

/-!
# Replace edges by paths with common cities

The edge map records which path uses each segment.
The endpoint counts suffice for degree and parity.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V W E A : Type} [Fintype A] [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq W]
    {g : E → V × V} {h : A → (V ⊕ W) × (V ⊕ W)} {l : A → E}
    {z : A → Fin 3} {m : W → Fin 3}

/-- Each edge in the new graph belongs to one old edge.
A route has the original ends and even degree at each new city.
Labels constant along a route give the same value at all its cities. -/
structure Routes (g : E → V × V) (h : A → (V ⊕ W) × (V ⊕ W)) (l : A → E) : Prop where
  ends : ∀ v e, ((star h (.inl v)).filter fun a => l a = e).card =
    if e ∈ star g v then 1 else 0
  inner : ∀ w e, Even ((star h (.inr w)).filter fun a => l a = e).card
  path : ∀ e (f : V ⊕ W → Bool), (∀ a, l a = e → f (h a).1 = f (h a).2) →
    f (.inl (g e).1) = f (.inl (g e).2) ∧
      ∀ w a, a ∈ star h (.inr w) → l a = e → f (.inl (g e).1) = f (.inr w)

theorem Routes.old_degree (H : Routes g h l) (v : V) :
    (star h (.inl v)).card = (star g v).card := by
  rw [card_eq_sum_card_fiberwise (f := l) (t := univ) (fun _ _ => mem_univ _)]
  simp_rw [H.ends]
  rw [← card_filter,filter_mem_eq_inter,univ_inter]

variable [Fintype V] [Fintype W] [DecidableEq A]

theorem Routes.sum (H : Routes g h l)
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hl : ∀ a, (h a).1 ≠ (h a).2)
    (e : E) (f : V ⊕ W → ZMod 2) :
    (∑ a ∈ univ.filter (fun a => l a = e), (f (h a).1 + f (h a).2)) =
      f (.inl (g e).1) + f (.inl (g e).2) := by
  simp_rw [edge_sum_of_star hl f]
  rw [sum_comm,Fintype.sum_sum_type,edge_sum_of_star hg (fun v => f (.inl v))]
  have hs (v : V ⊕ W) :
      (∑ a ∈ univ.filter (fun a => l a = e), if a ∈ star h v then f v else 0) =
      ((star h v).filter fun a => l a = e).card • f v := by
    rw [← sum_filter,sum_const]
    congr 2
    ext
    simp [and_comm]
  simp_rw [hs,H.ends]
  have he (w) : ((star h (.inr w)).filter fun a => l a = e).card • f (.inr w) = 0 := by
    obtain ⟨n,hn⟩ := H.inner w e
    rw [hn,add_smul,zmod_two_double]
  simp_rw [he]
  rw [sum_const_zero,add_zero]
  apply sum_congr rfl
  intro v _
  split <;> simp

#print axioms Routes.old_degree
#print axioms Routes.sum

theorem Routes.even (H : Routes g h l)
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hl : ∀ a, (h a).1 ≠ (h a).2)
    {x : E → Bool} {b : Bool} (he : EvenState g (color x b)) :
    EvenState h (color (x ∘ l) b) := by
  intro f
  have Hs := sum_fiberwise_eq_sum_filter univ (color x b) l
    (fun a => f (h a).1 + f (h a).2)
  simp only [H.sum hg hl,mem_filter,mem_univ,true_and,color] at Hs
  exact Hs.symm.trans (he (fun v => f (.inl v)))

private theorem star_sum {B D : Type} [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
    {d : D → B × B} (hl : ∀ a, (d a).1 ≠ (d a).2) (f : B → ℕ) :
    (∑ a, (f (d a).1 + f (d a).2)) = ∑ v, (star d v).card * f v := by
  simp_rw [edge_sum_of_star hl f]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]

theorem Routes.regular (H : Routes g h l) (M : Turns h z m)
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hl : ∀ a, (h a).1 ≠ (h a).2)
    (hr : ∀ f : V → ℕ, (∑ e, (f (g e).1 + f (g e).2)) = 4 * ∑ v, f v)
    (f : V ⊕ W → ℕ) : (∑ a, (f (h a).1 + f (h a).2)) = 4 * ∑ v, f v := by
  rw [star_sum hl,Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add]
  simp_rw [H.old_degree,M.four]
  rw [← star_sum hg (fun v => f (.inl v)),hr (fun v => f (.inl v)),← mul_sum]

#print axioms Routes.even
#print axioms Routes.regular

end
end RailBridge.SixBlock
