import TourAmplification.Sides

/-!
# Minimum crossings of two links

A closed walk with two crossings restricts to a spanning walk on each side.
A traversal from one terminal to the other crosses once at minimum.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


variable {U V E F : Type} [Fintype E] [Fintype F]
    {g : E → U × U} {h : F → V × V} {s : U} {t : V}
    {a : Bool → U} {b : Bool → V}
    {x w : E → ℝ} {y z : F → ℝ} {d : ℕ} {L R : ℝ}

variable {m : E ⊕ F ⊕ Bool → ℕ} {p : ℕ}

def links (m : E ⊕ F ⊕ Bool → ℕ) (i : Bool) := m (.inr (.inr i))

theorem stitch_price (m : E ⊕ F ⊕ Bool → ℕ) (c : Bool → ℝ) :
    price (patch w z c) m = price w (m ∘ Sum.inl) +
      price z (fun e => m (.inr (.inl e))) +
      c false * links m false + c true * links m true := by
  simp [price,patch,Fintype.sum_sum_type,Fintype.sum_bool,links,add_assoc,add_comm,add_left_comm]

theorem stitch_cross (m : E ⊕ F ⊕ Bool → ℕ) (u : U → Bool) (v : V → Bool) :
    crossing (stitch g h a b) m (Sum.elim u v) =
      crossing g (m ∘ Sum.inl) u + crossing h (fun e => m (.inr (.inl e))) v +
      (if u (a false) = v (b false) then 0 else links m false) +
      if u (a true) = v (b true) then 0 else links m true := by
  simp [crossing,patch,stitch,Fintype.sum_sum_type,Fintype.sum_bool,links,ite_not,
    add_assoc,add_comm,add_left_comm]

theorem stitch_count (hc : Spans (stitch g h a b) m)
    (he : Ends (stitch g h a b) m (.inl s) (.inr t) p) :
    0 < links m false + links m true ∧ (links m false + links m true) % 2 = p := by
  let f : U ⊕ V → Bool := Sum.elim (fun _ => false) (fun _ => true)
  simpa [f,stitch_cross,crossing_const] using
    And.intro (hc f ⟨.inl s,.inr t,by simp [f]⟩) (he f)

/-- On a cut inside one side, put all vertices of the opposite side
at the color of one port. Only the other link can then cross. -/
def PortCuts (g : E → U × U) (m : E → ℕ) (a : Bool → U) (s : U) (p : ℕ)
    (n : Bool → ℕ) : Prop :=
  ∀ (u : U → Bool) (i : Bool),
    let r := crossing g m u + if u (a false) = u (a true) then 0 else n (!i)
    (Nonconstant u → 0 < r) ∧ r % 2 = if u s = u (a i) then 0 else p

theorem stitch_ports (hc : Spans (stitch g h a b) m)
    (he : Ends (stitch g h a b) m (.inl s) (.inr t) p) :
    PortCuts g (m ∘ Sum.inl) a s p (links m) ∧
    PortCuts h (fun e => m (.inr (.inl e))) b t p (links m) := by
  constructor
  · intro u i
    let f := Sum.elim u (fun _ : V => u (a i))
    have hl (hu : Nonconstant u) : 0 < crossing (stitch g h a b) m f :=
      hc f (by obtain ⟨r,k,hn⟩ := hu; exact ⟨.inl r,.inl k,hn⟩)
    cases i <;> simpa [f,stitch_cross,crossing_const,eq_comm (a := u (a true)) (b := u (a false))]
      using And.intro hl (he f)
  · intro v i
    let f := Sum.elim (fun _ : U => v (b i)) v
    have hr (hv : Nonconstant v) : 0 < crossing (stitch g h a b) m f :=
      hc f (by obtain ⟨r,k,hn⟩ := hv; exact ⟨.inr r,.inr k,hn⟩)
    cases i <;> simpa [f,stitch_cross,crossing_const,eq_comm (b := v t),
      eq_comm (a := v (b true)) (b := v (b false))] using And.intro hr (he f)

variable {l : E → ℕ} {n : Bool → ℕ}

theorem PortCuts.same (hu : PortCuts g l a s p n) (i : Bool) (hi : n (!i) = 0) :
    Spans g l ∧ Ends g l s (a i) p := by
  constructor
  · intro u h
    simpa [hi] using (hu u i).1 h
  intro u
  simpa [hi] using (hu u i).2

theorem PortCuts.different (hu : PortCuts g l a s 0 n) (hi : n true = 1) :
    Spans g l ∧ Ends g l (a false) (a true) 1 := by
  have he (u) : (crossing g l u + if u (a false) = u (a true) then 0 else 1) % 2 = 0 := by
    simpa [hi] using (hu u false).2
  constructor
  · intro u h
    have h' := (hu u false).1 h
    have ha := he u
    simp only [Bool.not_false,hi] at h'
    split at ha <;> simp_all only [if_pos,if_neg] <;> omega
  intro u
  have ha := he u
  split <;> split at ha <;> first | omega | contradiction

#print axioms stitch_ports
#print axioms PortCuts.different

end
end TourAmplification
