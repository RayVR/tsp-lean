import TourAmplification.Mirror

/-!
# Assemble the two walks across two links

For the open walk, select one link. For the closed walk, use one
copy of each link or two copies of a single link.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


variable {U V E F : Type} [Fintype E] [Fintype F]
    {g : E → U × U} {h : F → V × V} {s : U} {t : V}
    {a : Bool → U} {b : Bool → V}
    {x w : E → ℝ} {y z : F → ℝ} {d : ℕ} {L R : ℝ}

theorem stitch_patch (l : E → ℕ) (r : F → ℕ) (p : Bool → ℕ)
    (u : U → Bool) (v : V → Bool) :
    crossing (stitch g h a b) (patch l r p) (Sum.elim u v) =
      crossing g l u + crossing h r v +
      (if u (a false) = v (b false) then 0 else p false) +
      if u (a true) = v (b true) then 0 else p true := stitch_cross _ _ _

theorem patch_price (l : E → ℕ) (r : F → ℕ) (p : Bool → ℕ) (c : Bool → ℝ) :
    price (patch w z c) (patch l r p) = price w l + price z r +
      c false * p false + c true * p true := stitch_price _ _

variable {l : E → ℕ} {r : F → ℕ}

theorem stitch_spans (hl : Spans g l) (hr : Spans h r) {p : Bool → ℕ}
    (hp : 0 < p false + p true) : Spans (stitch g h a b) (patch l r p) := by
  intro f hf
  rw [← elim_restrict f,stitch_patch]
  by_cases hu : Nonconstant (f ∘ Sum.inl)
  · have := hl _ hu
    omega
  by_cases hv : Nonconstant (f ∘ Sum.inr)
  · have := hr _ hv
    omega
  have hne (i : Bool) : (f ∘ Sum.inl) (a i) ≠ (f ∘ Sum.inr) (b i) := by
    intro he
    have ha (x : U) : f (.inl x) = f (.inl (a i)) := not_not.mp fun hn => hu ⟨x,a i,hn⟩
    have hb (y : V) : f (.inr y) = f (.inr (b i)) := not_not.mp fun hn => hv ⟨y,b i,hn⟩
    have hj (x : U ⊕ V) : f x = f (.inr (b i)) := by
      cases x with
      | inl x => exact (ha x).trans he
      | inr y => exact hb y
    obtain ⟨x,y,hxy⟩ := hf
    exact hxy ((hj _).trans (hj _).symm)
  rw [if_neg (hne _),if_neg (hne _)]
  omega

private theorem chain_bit (i j k l : Bool) :
    ((if i = j then 0 else 1) + (if l = k then 0 else 1) + (if j = k then 0 else 1)) % 2 =
      if i = l then 0 else 1 := by decide +revert

private theorem cycle_bit (i j k l : Bool) :
    ((if i = j then 0 else 1) + (if k = l then 0 else 1) +
      (if i = k then 0 else 1) + (if j = l then 0 else 1)) % 2 = 0 := by decide +revert

theorem stitch_open (i : Bool) (hl : Ends g l s (a i) 1) (hr : Ends h r t (b i) 1) :
    Ends (stitch g h a b) (patch l r fun j => if j = i then 1 else 0) (.inl s) (.inr t) 1 := by
  intro f
  rw [← elim_restrict f,stitch_patch,Sum.elim_inl,Sum.elim_inr]
  let u := f ∘ Sum.inl
  let v := f ∘ Sum.inr
  have hs := hl u
  have ht := hr v
  have hq := chain_bit (u s) (u (a i)) (v (b i)) (v t)
  dsimp only [u,v] at hs ht hq
  cases i <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,
    ite_self,add_zero] <;> omega

theorem stitch_even (i : Bool) (hl : Ends g l (a false) (a true) 0)
    (hr : Ends h r (b false) (b true) 0) :
    Ends (stitch g h a b) (patch l r fun j => if j = i then 2 else 0) (.inl s) (.inr t) 0 := by
  intro f
  rw [← elim_restrict f,stitch_patch,Sum.elim_inl,Sum.elim_inr]
  have hs := hl (f ∘ Sum.inl)
  have ht := hr (f ∘ Sum.inr)
  simp only [ite_self] at hs ht ⊢
  split_ifs <;> omega

theorem stitch_pair (hl : Ends g l (a false) (a true) 1)
    (hr : Ends h r (b false) (b true) 1) :
    Ends (stitch g h a b) (patch l r fun _ => 1) (.inl s) (.inr t) 0 := by
  intro f
  rw [← elim_restrict f,stitch_patch,Sum.elim_inl,Sum.elim_inr,ite_self]
  let u := f ∘ Sum.inl
  let v := f ∘ Sum.inr
  have hs := hl u
  have ht := hr v
  have hq := cycle_bit (u (a false)) (u (a true)) (v (b false)) (v (b true))
  dsimp only [u,v] at hs ht hq
  omega

#print axioms stitch_spans
#print axioms stitch_open
#print axioms stitch_even
#print axioms stitch_pair

end
end TourAmplification
