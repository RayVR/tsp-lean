import BlockProjection

/-!
# Visits to the shared vertices of a cubic network

Count traversals on each side of a shared vertex. A path between pieces
must use each side. A positive even count on each side requires two or more
visits to the shared vertex.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [DecidableEq E]
    {d : B × Fin 3 ≃ E × Bool} {x : B × Link → ℕ}

def usesPort (x : B × Link → ℕ) (v : B × Fin 3) : ℕ :=
  x (v.1,.inl (v.2,false)) + x (v.1,.inl (v.2,true))

def sideCount (d : B × Fin 3 ≃ E × Bool) (x : B × Link → ℕ) (e : E) (u : Bool) : ℕ :=
  usesPort x (d.symm (e,u))

theorem shared_degree (d : B × Fin 3 ≃ E × Bool) (x : B × Link → ℕ) (e : E) :
    (∑ a ∈ star (network d piece) (.inl e), x a) =
      sideCount d x e false + sideCount d x e true := by
  rw [piece_ports.star_outside, sum_image (piece_ports.lead_inj d e).injOn]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,lead,sideCount,usesPort]
  ac_rfl

theorem local_total (he : ∀ v, Even (∑ a ∈ star (network d piece) v, x a)) (b : B) :
    Even (∑ j : Fin 3, usesPort x (b,j)) := by
  apply port_even (fun l => x (b,l))
  intro i
  have h := he (.inr (b,i))
  rw [star_inside,sum_image (Prod.mk_right_injective b).injOn] at h
  exact h

omit [DecidableEq B] [DecidableEq E] in
/-- A passage between two pieces needs a positive count on each side. -/
theorem core_connected (hc : Connected (network d piece) (univ.filter fun a => 0 < x a))
    {U : Finset E} (hu : ∀ e, 0 < sideCount d x e false → 0 < sideCount d x e true → e ∈ U) :
    Connected (cable d) U := by
  intro z hz i j
  let f : E ⊕ (B × Fin 8) → Bool := Sum.elim
    (fun e => if 0 < sideCount d x e false then z (cable d e).1 else z (cable d e).2)
    (fun a => z a.1)
  have eq (e : E) (u : Bool) (hu' : 0 < sideCount d x e u) :
      f (.inl e) = z (d.symm (e,u)).1 := by
    cases u
    · exact if_pos hu'
    · dsimp [f]
      split
      · exact hz e (hu e ‹_› hu')
      · rfl
  suffices h : ∀ a ∈ univ.filter (fun a => 0 < x a),
      f (network d piece a).1 = f (network d piece a).2 from
    hc f h (.inr (i,0)) (.inr (j,0))
  rintro ⟨b,l⟩ ha
  obtain ⟨k,hk⟩ := piece_ports.end_in l
  change f (place d b (piece l).1) = f (place d b (piece l).2)
  rw [hk]
  rcases hp : (piece l).1 with p|p
  · have hm : l ∈ star piece (.inl p) := by simp [Paired.star,hp,hk]
    rw [piece_ports.ports] at hm
    obtain ⟨u,_,rfl⟩ := mem_image.mp hm
    have ha' := (mem_filter.mp ha).2
    have hh : 0 < usesPort x (b,p) := by
      cases u <;> simp only [usesPort] <;> omega
    have h := eq (d (b,p)).1 (d (b,p)).2 (by simpa [sideCount] using hh)
    simpa [place] using h
  · rfl

#print axioms shared_degree
#print axioms local_total
#print axioms core_connected

end
end Petersen.Blocks
