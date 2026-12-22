import StripeTable
import BlockVisits
import CableStar

/-!
# Two complementary 2-factors in a cubic network

The selected core edges have even degree at each vertex.
At an unselected edge, the two ends supply opposite colors.
This rule gives degree two in each color, even at a shared vertex.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {d : B × Fin 3 ≃ E × Bool} {A : Finset E}

def active (d : B × Fin 3 ≃ E × Bool) (A : Finset E) (b : B) (j : Fin 3) :=
  decide ((d (b,j)).1 ∈ A)

def strip (d : B × Fin 3 ≃ E × Bool) (A : Finset E) (b : B) :=
  ribbon (active d A b) (fun j => (d (b,j)).2)

def stripes (d : B × Fin 3 ≃ E × Bool) (A : Finset E) (a : B × Link) :=
  tone (strip d A a.1) a.2

omit [Fintype B] in
theorem strip_ok (hd : Distinct d) (he : ∀ b, Even (A ∩ star (cable d) b).card)
    (b : B) : stripeOK (active d A b) (fun j => (d (b,j)).2) (strip d A b) := by
  apply ribbon_ok
  have h := he b
  rw [cable_degree hd] at h
  refine h |> Eq.mp (congrArg Even ?_)
  apply sum_congr rfl
  intro j _
  by_cases hj : (d (b,j)).1 ∈ A <;> simp [active,hj]

omit [Fintype B] in
theorem stripe_side (hd : Distinct d) (he : ∀ b, Even (A ∩ star (cable d) b).card)
    (c : Bool) (e : E) (u : Bool) :
    sideCount d (fun a => if stripes d A a = c then 1 else 0) e u =
      if e ∈ A then 1 else if u = c then 2 else 0 := by
  obtain ⟨⟨b,j⟩,hb⟩ := d.surjective (e,u)
  have h := (strip_ok hd he b).2.2 j c
  rw [Fintype.sum_bool,add_comm] at h
  have h' : d.symm (e,u) = (b,j) := d.symm_apply_eq.mpr hb.symm
  simpa [sideCount,usesPort,stripes,active,h',hb] using h

theorem stripes_degree (hd : Distinct d) (he : ∀ b, Even (A ∩ star (cable d) b).card)
    (c : Bool) (v : E ⊕ (B × Fin 8)) :
    (color (stripes d A) c ∩ star (network d piece) v).card = 2 := by
  have hi : color (stripes d A) c ∩ star (network d piece) v =
      (star (network d piece) v).filter (fun a => stripes d A a = c) := by
    ext a
    simp [color,and_comm]
  rw [hi,card_eq_sum_ones,sum_filter]
  rcases v with e | ⟨b,i⟩
  · rw [shared_degree,stripe_side hd he,stripe_side hd he]
    by_cases h : e ∈ A <;> cases c <;> simp [h]
  · rw [star_inside,sum_image (Prod.mk_right_injective b).injOn]
    exact (strip_ok hd he b).2.1 i c

#print axioms strip_ok
#print axioms stripe_side
#print axioms stripes_degree

end
end Petersen.Blocks
