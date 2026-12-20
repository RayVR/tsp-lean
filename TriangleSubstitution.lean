import ClosedRegular
import ClosedWalk
import TriangleDistinct
import TriangleRepair
import TriangleUniformPorts
import TriangleWiring

/-!
# Four thirds on a line graph with arbitrary shores at the labels

Each triangle represents one vertex of a cubic graph.
Its three labels are the incident edges.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
    {V E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    {R : Equiv.Perm (I × Bool)}

open FractionalCuts TSPRealTours Cycle

theorem triangle_feasible [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (ρ : I → Equiv.Perm (Fin 4)) (hs : ∀ i, RegularShore (g i) (a i)) :
    SubtourFeasible (graphPoint 4 (join g a (wire R ρ))) := by
  apply closed_regular (wire_total R ρ) hR _ hs
  intro z hn
  simpa only [crossing,lower,wire,card_filter] using four_of_min_cut htri h3 (by decide) z hn

theorem triangle_substitution {U : Type} [Fintype U] [DecidableEq U] [Nontrivial U]
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I)
    (ρ : I → Equiv.Perm (Fin 4)) (hs : ∀ i, Shore (g i) (a i))
    (b : (Σ i, V i) → U) (hb : Function.Surjective b) (r : U)
    (c : U → U → ℝ) (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0) (hmetric : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3) *
      objective c (graphPoint 4 (fun d =>
        (b (join g a (wire R ρ) d).1,b (join g a (wire R ρ) d).2))) := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,hk,D,hd,hfreq⟩ := exists_matching_cover R hR (four_of_min_cut htri h3 (by decide)) htri
  have hr := triangle_repairs htri h3 hk hd hfreq
  have hdist := distinct_marks hR htri h3 hsize hd
  choose t ht hbits using uniform_ports hk htri hd hfreq hdist
  let v (x : Fin (3*k) × (I → Bool)) (i : I) := reorderPattern (ρ i) (t i x)
  refine closed_tour (t := v) (wire_total R ρ) hr
    (fun i => ⟨corner 0,reorder_uniform (ht i) (ρ i),corner_valid 0⟩)
    ?_ hs b hb r c hsym hz hmetric
  intro x p
  simp only [wire,v,reorderPattern_parity,hbits,mem_filter,mem_univ,true_and]
  have hleft (q : I × Bool) :
      ports R (D x.1) x.2 q.1 (if q.2 then 2 else 0) = oddBit R (D x.1) x.2 q := by
    rcases q with ⟨i,_|_⟩ <;> rfl
  have hright (q : I × Bool) :
      ports R (D x.1) x.2 q.1 (if q.2 then 3 else 1) = oddBit R (D x.1) x.2 (R (R q)) := by
    rcases q with ⟨i,_|_⟩ <;> rfl
  simp only [hleft,hright,htri,iff_self,and_self]

#print axioms triangle_feasible
#print axioms triangle_substitution

end
end CutParityLaw.Triangles
