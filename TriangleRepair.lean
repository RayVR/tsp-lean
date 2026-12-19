import EightRank
import TriangleEightCut
import TriangleMean
import ParityRepairs

/-!
# Connected repairs on a graph of triangles

The repair adds double edges to each odd set.
The mean multiplicity of each edge is at most two thirds.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

theorem triangle_repairs
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k) :
    ParityRepairLaw (edge R)
      (fun x : Fin (3*k) × (I → Bool) =>
        univ.filter fun p => oddBit R (D x.1) x.2 p = true) law := by
  let S (x : Fin (3*k) × (I → Bool)) := univ.filter fun p => oddBit R (D x.1) x.2 p = true
  let A (x : Fin (3*k) × (I → Bool)) := univ.filter fun p => available R (D x.1) x.2 p = true
  have hc : Connected (edge R) univ := by
    intro z hz i j
    by_contra h
    have heq (p : I × Bool) : z p.1 = z (R p).1 := hz p (mem_univ _)
    have ht := eight_available htri hd hfreq h3 ⟨0,by omega⟩ (fun _ => false)
      z ⟨i,j,h⟩ (fun p _ => heq p)
    have he : (univ.filter fun p =>
        available R (D ⟨0,by omega⟩) (fun _ => false) p = true ∧ z p.1 ≠ z (R p).1) = ∅ := by
      ext p
      constructor
      · exact fun h => ((mem_filter.mp h).2.2 (heq p)).elim
      simp
    rw [he,card_empty] at ht
    omega
  have hhalf (p) : (∑ x, if p ∈ S x then law x else 0) = 1 / 2 := by
    simpa [S] using balanced_mean hk
      (fun x => oddBit R (D x.1) x.2 p) (fun x => odd_compl _ _ _ _)
  have havail (p) : (∑ x, law x * (if p ∈ A x then (1 : ℝ) else 0)) ≤ 1 / 3 := by
    simpa [A] using (available_mean hk hfreq R p Prod.snd (fun _ _ => rfl)).le
  have hn (x : Fin (3*k) × (I → Bool)) : 0 ≤ law x := by unfold law; positivity
  refine (parity_repairs_iff (edge R) S law hc hhalf).mp ⟨hn,total_law hk,
    eight_rank _ S A law hn havail (fun _ => 0) (by simp) ?_⟩
  intro x z hz hs
  simp only [A,filter_filter,edge,sum_const_zero,add_zero]
  exact eight_available htri hd hfreq h3 x.1 x.2 z hz
    (fun p hp => hs p (mem_filter.mpr ⟨mem_univ _,hp⟩))

#print axioms triangle_repairs

end
end CutParityLaw.Triangles
