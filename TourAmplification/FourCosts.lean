import TourAmplification.Joining

/-!
# Four costs on each side of two links

An open walk ends at one port. The closed walk has two choices on
each side. It can close there or pass from one port to the other.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


variable {U V E F : Type} [Fintype E] [Fintype F]
    {g : E → U × U} {h : F → V × V} {s : U} {t : V}
    {a : Bool → U} {b : Bool → V}
    {x w : E → ℝ} {y z : F → ℝ} {d : ℕ} {L R : ℝ}

/-- For a cost above the total allowance, a lower bound suffices. -/
def WalkCost (g : E → U × U) (w : E → ℝ) (s t : U) (p : ℕ) (T C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ m, Spans g m → Ends g m s t p → C ≤ price w m) ∧
    (C ≤ T → ∃ m, Spans g m ∧ Ends g m s t p ∧ price w m = C)

def FourCosts (g : E → U × U) (w : E → ℝ) (s : U) (a : Bool → U)
    (T : ℝ) (D P : Bool → ℝ) : Prop :=
  (∀ i : Bool, WalkCost g w (a false) (a true) i.toNat T (D i)) ∧
    ∀ i, WalkCost g w s (a i) 1 T (P i)

theorem four_costs (g : E → U × U) (hw : ∀ e, 0 ≤ w e) (s : U) (a : Bool → U) (T : ℝ) :
    ∃ D P, FourCosts g w s a T D P := by
  have h (u v : U) (p : ℕ) : ∃ C, WalkCost g w u v p T C := by
    obtain ⟨C,hc,hlo,hget⟩ := price_floor T hw (fun m => Spans g m ∧ Ends g m u v p)
    refine ⟨C,hc,fun m h1 h2 => hlo _ ⟨h1,h2⟩,fun h => ?_⟩
    obtain ⟨m,⟨hm,he⟩,hp⟩ := hget h
    exact ⟨m,hm,he,hp⟩
  choose A ha using h
  exact ⟨fun i => A _ _ i.toNat,fun i => A s (a i) 1,fun _ => ha _ _ _,fun _ => ha _ _ _⟩

variable {D P K Q : Bool → ℝ} {T : ℝ}

/-- On one link use two copies for the closed walk and none for
the open walk. The other choice uses both links once to close. -/
def Fits (D P K Q : Bool → ℝ) (T : ℝ) : Prop :=
  (∃ i, D false + K false + 2*(P i + Q i) ≤ T) ∨
  D true + K true + (P false + Q false) + (P true + Q true) ≤ T

theorem LinkBound.fits (hj : LinkBound g h w z s t a b T)
    (hw : ∀ e, 0 ≤ w e) (hz : ∀ e, 0 ≤ z e) (ht : 0 ≤ T)
    (hl : FourCosts g w s a T D P) (hr : FourCosts h z t b T K Q) :
    Fits D P K Q T := by
  let c := fun i : Bool => P (!i) + Q (!i)
  obtain ⟨m,n,hmc,hme,hnc,hne,hm,hn,h⟩ :=
    hj.minimum hw hz ht c (fun _ => add_nonneg (hl.2 _).1 (hr.2 _).1)
  obtain ⟨ml,mr⟩ := stitch_ports hmc hme
  obtain ⟨nl,nr⟩ := stitch_ports hnc hne
  obtain ⟨hlm,hml⟩ := ml.closed hm
  obtain ⟨hrm,hmr⟩ := mr.closed hm
  obtain ⟨hln,hnl⟩ := nl.opened hn
  obtain ⟨hrn,hnr⟩ := nr.opened hn
  have hopen : c false + c true ≤ price (patch w z c) n := by
    have hf := (hl.2 _).2.1 _ hln hnl
    have hg := (hr.2 _).2.1 _ hrn hnr
    rw [stitch_price]
    by_cases hb : links n true = 1
    · have ha : links n false = 0 := by omega
      simp only [c,hb,ha,decide_true,Bool.not_false,Bool.not_true,Nat.cast_zero,Nat.cast_one,
        mul_one,mul_zero] at hf hg ⊢
      linarith only [hf,hg]
    have ha : links n false = 1 := by omega
    have hc : links n true = 0 := by omega
    simp only [c,hc,ha,Nat.zero_ne_one,decide_false,Bool.not_false,Bool.not_true,
      Nat.cast_zero,Nat.cast_one,mul_one,mul_zero] at hf hg ⊢
    linarith only [hf,hg]
  have hh : price (patch w z c) m ≤ T := by linarith only [h,hopen]
  rw [stitch_price] at hh
  rcases (show links m true = 0 ∨ links m true = 1 ∨ links m true = 2 by omega)
      with h0|h1|h2
  · have h2 : links m false = 2 := by omega
    rw [h0] at hml hmr
    simp only [h0,h2,c,Bool.not_false,Nat.cast_zero,Nat.cast_ofNat,mul_zero] at hh
    exact Or.inl ⟨true,by linarith only [hh,(hl.1 false).2.1 _ hlm hml,(hr.1 false).2.1 _ hrm hmr]⟩
  · have h2 : links m false = 1 := by omega
    rw [h1] at hml hmr
    simp only [h1,h2,c,Bool.not_false,Bool.not_true,Nat.cast_one,mul_one] at hh
    right
    linarith only [hh,(hl.1 true).2.1 _ hlm hml,(hr.1 true).2.1 _ hrm hmr]
  have h0 : links m false = 0 := by omega
  rw [h2] at hml hmr
  simp only [h0,h2,c,Bool.not_true,Nat.cast_zero,Nat.cast_ofNat,mul_zero] at hh
  exact Or.inl ⟨false,by linarith only [hh,(hl.1 false).2.1 _ hlm hml,(hr.1 false).2.1 _ hrm hmr]⟩

theorem Fits.links (hl : FourCosts g w s a T D P) (hr : FourCosts h z t b T K Q)
    (hfit : Fits D P K Q T) :
    LinkBound g h w z s t a b T := by
  intro c _
  have ho (i : Bool) (hi : P i + Q i ≤ T) :
      ∃ n, Spans (stitch g h a b) n ∧ Ends (stitch g h a b) n (.inl s) (.inr t) 1 ∧
        price (patch w z c) n = P i + Q i + c i := by
    obtain ⟨l,hcl,hel,hpl⟩ := (hl.2 i).2.2 (by linarith [(hr.2 i).1])
    obtain ⟨r,hcr,her,hpr⟩ := (hr.2 i).2.2 (by linarith [(hl.2 i).1])
    refine ⟨_,?_,stitch_open i hel her,?_⟩
    · apply stitch_spans hcl hcr
      cases i <;> decide
    rw [patch_price,hpl,hpr]
    cases i <;> simp
  rcases hfit with ⟨i,hi⟩ | hh
  · have ha := (hl.1 false).1
    have hb := (hr.1 false).1
    have hp := add_nonneg (hl.2 i).1 (hr.2 i).1
    obtain ⟨l,hcl,hel,hpl⟩ := (hl.1 false).2.2 (by linarith)
    obtain ⟨r,hcr,her,hpr⟩ := (hr.1 false).2.2 (by linarith)
    obtain ⟨n,hnc,hne,hnp⟩ := ho i (by linarith)
    refine ⟨_,n,?_,stitch_even (!i) hel her,hnc,hne,?_⟩
    · apply stitch_spans hcl hcr
      cases i <;> decide
    rw [patch_price,hpl,hpr,hnp]
    cases i <;> simp <;> linarith
  have ha := (hl.1 true).1
  have hb := (hr.1 true).1
  have hp := add_nonneg (hl.2 false).1 (hr.2 false).1
  have hq := add_nonneg (hl.2 true).1 (hr.2 true).1
  obtain ⟨l,hcl,hel,hpl⟩ := (hl.1 true).2.2 (by linarith)
  obtain ⟨r,hcr,her,hpr⟩ := (hr.1 true).2.2 (by linarith)
  obtain ⟨i,hi⟩ : ∃ i, 2*(P i + Q i + c i) ≤
      P false + Q false + (P true + Q true) + (c false + c true) := by
    rcases le_total (P false + Q false + c false) (P true + Q true + c true) with h|h
    · exact ⟨false,by linarith⟩
    exact ⟨true,by linarith⟩
  obtain ⟨n,hnc,hne,hnp⟩ := ho i (by cases i <;> linarith)
  refine ⟨_,n,stitch_spans hcl hcr (by decide),stitch_pair hel her,hnc,hne,?_⟩
  rw [patch_price,hpl,hpr,hnp]
  simp only [Nat.cast_one,mul_one]
  linarith only [hi,hh]

/-- No search over the two link prices is necessary. -/
theorem link_bound_iff (hw : ∀ e, 0 ≤ w e) (hz : ∀ e, 0 ≤ z e) (ht : 0 ≤ T)
    (hl : FourCosts g w s a T D P) (hr : FourCosts h z t b T K Q) :
    LinkBound g h w z s t a b T ↔ Fits D P K Q T :=
  ⟨fun hj => hj.fits hw hz ht hl hr, Fits.links hl hr⟩

#print axioms four_costs
#print axioms link_bound_iff

end
end TourAmplification
