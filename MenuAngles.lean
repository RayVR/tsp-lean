import MenuTrace

/-!
# Three choices of a mark at an internal vertex

In an even coloring a pair has equal colors if and only if its complement
has equal colors. Thus the first edge and the choice of partner suffice.
-/
namespace Petersen.Blocks
open Finset RailBridge.Paired RailBridge.Branch

def internalEven (x : Link → Bool) (i : Fin 8) : Prop :=
  Even (∑ j, (x (links i j)).toNat)

private theorem four_pairs (u v : Fin 4) (h : u ≠ v) :
    ∃ j : Fin 3, ∀ x : Fin 4 → Bool, Even (∑ k, (x k).toNat) →
      (x u = x v ↔ x 0 = x j.succ) := by
  have aux : ∀ p q : Fin 4, p ≠ q →
      ∃ j : Fin 3, ∀ a b c d : Bool, Even (a.toNat+b.toNat+c.toNat+d.toNat) →
        (![a,b,c,d] p = ![a,b,c,d] q ↔ a = ![a,b,c,d] j.succ) := by decide
  obtain ⟨j,hj⟩ := aux u v h
  refine ⟨j,fun x hx => ?_⟩
  rw [Fin.sum_univ_four] at hx
  have he : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  simpa only [he] using hj (x 0) (x 1) (x 2) (x 3) hx

theorem mark_choice (i : Fin 8) {u v : Link}
    (hu : u ∈ star piece (.inr i)) (hv : v ∈ star piece (.inr i)) (hne : u ≠ v) :
    ∃ j : Fin 3, ∀ x, internalEven x i →
      (x u = x v ↔ x (links i 0) = x (links i j.succ)) := by
  rw [← (links_star i).1] at hu hv
  obtain ⟨p,_,rfl⟩ := mem_image.mp hu
  obtain ⟨q,_,rfl⟩ := mem_image.mp hv
  obtain ⟨j,hj⟩ := four_pairs p q (mt (congrArg (links i)) hne)
  exact ⟨j,fun x hx => hj (fun k => x (links i k)) hx⟩

theorem mark_count {u v : Link} {y : Menu → Link → Bool}
    {i : Fin 8} {j : Fin 3} (he : ∀ m, internalEven (y m) i)
    (h : ∀ x, internalEven x i → (x u = x v ↔ x (links i 0) = x (links i j.succ))) :
    differences y u v = differences y (links i 0) (links i j.succ) := by
  unfold differences
  congr 1
  ext m
  simp only [mem_filter,mem_univ,true_and,ne_eq,h (y m) (he m)]

end Petersen.Blocks
