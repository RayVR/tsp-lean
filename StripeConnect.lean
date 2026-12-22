import StripeLift

/-!
# Connections between the two paths of adjacent pieces

At each shared vertex, each color has an edge on its own side.
For a selected connector, one more edge on the opposite side suffices.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.PairRank RailBridge.Branch
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {d : B × Fin 3 ≃ E × Bool} {A R : Finset E}

/-- The bit selects the same arm index at each connector. -/
def extra (d : B × Fin 3 ≃ E × Bool) (R : Finset E) (c v : Bool) : Finset (B × Link) :=
  R.image (fun e => lead d (fun j w => .inl (j,w)) e (!c,v))

theorem stripe_connect (hd : Distinct d) (he : ∀ b, Even (A ∩ star (cable d) b).card)
    (hc : Connected (cable d) (A ∪ R)) (c v : Bool) :
    Connected (network d piece) (color (stripes d A) c ∪ extra d R c v) := by
  intro f hf
  let z := fun b => f (.inr (b,3))
  have hi (b : B) (i : Fin 8) : f (.inr (b,i)) = z b := by
    apply (strip_ok hd he b).constant c (f ∘ place d b) _ i
    intro l hl
    exact hf (b,l) (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩))
  have via (e : E) (u : Bool) (h : u = c ∨ e ∈ A ∪ R) :
      f (.inl e) = z (d.symm (e,u)).1 := by
    have ha : ∃ w, lead d (fun j w => .inl (j,w)) e (u,w) ∈
        color (stripes d A) c ∪ extra d R c v := by
      by_cases hp : u = c ∨ e ∈ A
      · have hpos := stripe_side hd he c e u
        have hl : 0 < sideCount d (fun a => if stripes d A a = c then 1 else 0) e u := by
          rw [hpos]
          by_cases hA : e ∈ A
          · simp [hA]
          · simp [hA,hp.resolve_right hA]
        by_contra! hn
        have hx (w : Bool) : stripes d A (lead d (fun j w => .inl (j,w)) e (u,w)) ≠ c := by
          exact fun h' => hn w (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
        dsimp [lead] at hx
        simp [sideCount,usesPort,hx] at hl
      · rw [not_or] at hp
        have hr := (mem_union.mp (h.resolve_left hp.1)).resolve_left hp.2
        have hu : u = !c := (show ∀ a b : Bool, a ≠ b → a = !b by decide) u c hp.1
        exact ⟨v,mem_union_right _ (by rw [hu]; exact mem_image_of_mem _ hr)⟩
    obtain ⟨w,hw⟩ := ha
    have hfw := hf _ hw
    rcases hpair : d.symm (e,u) with ⟨b,j⟩
    have hh := (d.symm_apply_eq.mp hpair).symm
    obtain ⟨i,hk⟩ := piece_ports.end_in (.inl (j,w))
    simp only [lead,hpair,network,hk] at hfw
    rw [show (piece (.inl (j,w))).1 = .inl j from rfl] at hfw
    simpa [place,hh] using hfw.trans (hi b i)
  have hz := hc z (fun e h => (via e false (.inr h)).symm.trans (via e true (.inr h)))
  have h (s : E ⊕ B × Fin 8) : ∃ b, f s = z b := by
    rcases s with e|⟨b,i⟩
    · exact ⟨_,via e c (.inl rfl)⟩
    exact ⟨b,hi b i⟩
  intro s t
  obtain ⟨b,hb⟩ := h s
  obtain ⟨a,ha⟩ := h t
  exact hb.trans ((hz b a).trans ha.symm)

#print axioms stripe_connect

end
end Petersen.Blocks
