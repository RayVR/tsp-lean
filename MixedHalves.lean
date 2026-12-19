import MixedFreedom
import ChordMidpoint

/-!
# Reduction to fixed squares with other half edges unchanged

A full alternating change removes one or two squares.
Each edge in the remainder keeps its weight. The two lists contribute to one common budget.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

private theorem Frame.smaller_half [Fintype I] (h : Frame v x) (R : V → V → Prop)
    (hR : ∀ u z, R u z → x u z = 1 / 2)
    (hdisj : ∀ u z, R u z → u ∉ Set.range v)
    (hsup : ∀ u z, 0 < x u z → x u z < 1 →
      (∃ i a, (u = v (i,a) ∧ z = v (i,next a)) ∨ (u = v (i,next a) ∧ z = v (i,a))) ∨ R u z)
    {b : I → ℝ} (hb : ∀ i, b i = 0 ∨ b i = 1 ∨ b i = -1)
    (hy : SubtourFeasible (adjust v x b)) (P : I → Prop) (hp : ∀ i, P i ↔ b i = 0) :
    Frame (fun q : {i : I // P i} × Bool × Bool => v (q.1.val,q.2)) (adjust v x b) ∧
    (∀ u z, R u z → adjust v x b u z = 1 / 2) ∧
    (∀ u z, 0 < adjust v x b u z → adjust v x b u z < 1 →
      (∃ i : {i : I // P i}, ∃ a, (u = v (i.val,a) ∧ z = v (i.val,next a)) ∨
        (u = v (i.val,next a) ∧ z = v (i.val,a))) ∨ R u z) := by
  refine ⟨h.restrict hy P hp,?_,?_⟩
  · intro u z hr
    rw [adjust_other b u z ?_,hR u z hr]
    rintro j r (⟨rfl,_⟩ | ⟨_,rfl⟩)
    · exact hdisj _ _ hr ⟨(j,r),rfl⟩
    · exact hdisj _ _ hr ⟨(j,next r),rfl⟩
  · intro u z hu hz
    obtain ⟨hu',hz'⟩ := h.frac_after hu hz
    rcases hsup u z hu' hz' with ⟨i,a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | hr
    · exact .inl ⟨⟨i,(hp i).mpr (h.remains hb hu hz)⟩,a,.inl ⟨rfl,rfl⟩⟩
    · rw [hy.symm] at hu hz
      exact .inl ⟨⟨i,(hp i).mpr (h.remains hb hu hz)⟩,a,.inr ⟨rfl,rfl⟩⟩
    · exact .inr hr

/-- Rigid square laws suffice for each fixed set of other half edges. -/
theorem Frame.covered_of_rigid [Fintype I] (h : Frame v x) (R : V → V → Prop)
    (hR : ∀ u z, R u z → x u z = 1 / 2)
    (hdisj : ∀ u z, R u z → u ∉ Set.range v)
    (hsup : ∀ u z, 0 < x u z → x u z < 1 →
      (∃ i a, (u = v (i,a) ∧ z = v (i,next a)) ∨ (u = v (i,next a) ∧ z = v (i,a))) ∨ R u z)
    (hn : 3 ≤ Fintype.card V)
    (hc : ∀ {J : Type} [Fintype J] {w : J × Bool × Bool → V} {y : V → V → ℝ},
      Frame w y → Rigid w y → Set.range w ⊆ Set.range v →
      (∀ u z, R u z → y u z = 1 / 2) →
      (∀ u z, 0 < y u z → y u z < 1 →
        (∃ i a, (u = w (i,a) ∧ z = w (i,next a)) ∨ (u = w (i,next a) ∧ z = w (i,a))) ∨ R u z) →
      ChordLift.Covered y) :
    ChordLift.Covered x := by
  classical
  suffices hs : ∀ n, Fintype.card I ≤ n → ChordLift.Covered x from hs _ le_rfl
  intro n
  induction n generalizing I v x with
  | zero =>
    intro h0
    apply hc h ?_ Set.Subset.rfl hR hsup
    intro i
    have hh := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
    omega
  | succ n ih =>
    intro hm
    by_cases hr : Rigid v x
    · exact hc h hr Set.Subset.rfl hR hsup
    have hhalf (u z : V) (hu : 0 < x u z) (hz : x u z < 1) : x u z = 1 / 2 := by
      rcases hsup u z hu hz with ⟨i,a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | hru
      · exact h.half i a
      · rw [h.feasible.symm,h.half]
      · exact hR u z hru
    obtain ⟨b,hb,⟨i,hi⟩,hf⟩ := h.freedom_half hhalf hn hr
    obtain ⟨hy,hz⟩ := h.adjust_both hb hf
    have hb' (l) : (-b) l = 0 ∨ (-b) l = 1 ∨ (-b) l = -1 := by
      rcases hb l with he | he | he <;> simp [he]
    obtain ⟨hfy,hRy,hsy⟩ := h.smaller_half R hR hdisj hsup hb hy (fun l => b l = 0) (fun _ => Iff.rfl)
    obtain ⟨hfz,hRz,hsz⟩ := h.smaller_half R hR hdisj hsup hb' hz (fun l => b l = 0) (fun _ => by simp)
    let w₀ : {l // b l = 0} × Bool × Bool → V := fun q => v (q.1.val,q.2)
    have hsub : Set.range w₀ ⊆ Set.range v := by
      rintro _ ⟨⟨l,q⟩,rfl⟩
      exact ⟨(l.val,q),rfl⟩
    have hdisj' (u z : V) (hru : R u z) : u ∉ Set.range w₀ :=
      fun hu => hdisj u z hru (hsub hu)
    have hc' : ∀ {J : Type} [Fintype J] {w : J × Bool × Bool → V} {y : V → V → ℝ},
        Frame w y → Rigid w y → Set.range w ⊆ Set.range w₀ →
        (∀ u z, R u z → y u z = 1 / 2) →
        (∀ u z, 0 < y u z → y u z < 1 →
          (∃ i a, (u = w (i,a) ∧ z = w (i,next a)) ∨ (u = w (i,next a) ∧ z = w (i,a))) ∨ R u z) →
        ChordLift.Covered y :=
      fun hf' hr' hs' hR' hsup' => hc hf' hr' (hs'.trans hsub) hR' hsup'
    have hj : Fintype.card {l // b l = 0} ≤ n := by
      have hlt : Fintype.card {l // b l = 0} < Fintype.card I := Fintype.card_subtype_lt hi
      omega
    exact ChordLift.covered_midpoint hy hz hn (h.midpoint b)
      (ih hfy hRy hdisj' hsy hc' hj) (ih hfz hRz hdisj' hsz hc' hj)

theorem Mixed.covered_of_rigid [Fintype I] (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (hc : ∀ {J : Type} [Fintype J] {w : J × Bool × Bool → V} {y : V → V → ℝ},
      Mixed w t y → Rigid w y → ChordLift.Covered y) :
    ChordLift.Covered x := by
  let R (u z : V) : Prop := ∃ i a b, a ≠ b ∧ u = t (i,a) ∧ z = t (i,b)
  refine h.toFrame.covered_of_rigid R ?_ ?_ h.support hn ?_
  · rintro _ _ ⟨i,a,b,hab,rfl,rfl⟩
    exact h.tri i a b hab
  · rintro _ _ ⟨i,a,_,_,rfl,_⟩ ⟨q,hq⟩
    exact h.apart q (i,a) hq
  · intro J _ w y hf hr hsub hRy hsy
    refine hc ⟨hf,h.unique,?_,?_,hsy⟩ hr
    · intro a b he
      obtain ⟨q,hq⟩ := hsub ⟨a,rfl⟩
      exact h.apart q b (hq.trans he)
    · exact fun i a b hab => hRy _ _ ⟨i,a,b,hab,rfl,rfl⟩

#print axioms Frame.covered_of_rigid
#print axioms Mixed.covered_of_rigid

end
end SquareAxes
