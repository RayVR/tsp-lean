import TripleLines.Transmission

/-!
# The three lines of a binary plane

Write the sum of the three labels as s. The three points
(x+s,y), (x,y+s) and (x,y) agree in pairs exactly when s is
zero. Each color transmits a point that omits its own label.
On a marked part only two of these points can leave the part.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {k : E → Fin 4}
    {l : V → I} {T R J : Finset I} {H : Finset E}
variable {a b c : Fin 4}

def absent (g : E → V × V) (k : E → Fin 4) (U : Finset V) (d : Fin 4) :=
  ∀ e ∈ border g U, k e ≠ d

def three (k : E → Fin 4) (a b c : Fin 4) := edges k a ∪ edges k b ∪ edges k c

theorem in_three {e : E} : e ∈ three k a b c ↔ k e = a ∨ k e = b ∨ k e = c := by
  simp [three,edges,or_assoc]

private theorem plane (x y z : ZMod 2) :
    (((y + z,y) = (x,x + z)) ↔ x + y + z = 0) ∧
    (((y + z,y) = (x,y)) ↔ x + y + z = 0) ∧
    (((x,x + z) = (x,y)) ↔ x + y + z = 0) := by
  revert x y z
  decide

theorem plane_saving (hw : CubicBound g (three k a b c))
    (hn : 2 ≤ Fintype.card I) (hl : Function.Surjective l) (u : I)
    (ht : ∀ i ∈ T, Marked g k (three k a b c) (block l i))
    (hm : ∀ i ∈ T, absent g k (block l i) a ∨ absent g k (block l i) b ∨ absent g k (block l i) c)
    (D : Submodule (ZMod 2) (I → ZMod 2))
    (hs : ∀ x : D, ∀ i ∉ T, x.val i = 0)
    (f j r : I → D → ZMod 2)
    (hf : Flat g (edges k b ∪ edges k c) (f ∘ l))
    (hj : Flat g (edges k a ∪ edges k c) (j ∘ l))
    (hr : Flat g (edges k a ∪ edges k b) (r ∘ l))
    (he : ∀ i (x : D), f i x + j i x + r i x = x.val i) :
    3 * finrank (ZMod 2) D + min 1 T.card ≤ 2 * T.card := by
  classical
  let P i (x : D) := (j i x + r i x,j i x)
  let Q i (x : D) := (f i x,f i x + r i x)
  let R i (x : D) := (f i x,j i x)
  let w i (e : E) := if k e = a then P i else if k e = b then Q i else R i
  have hpass (e) (h : e ∈ three k a b c) : w (l (g e).1) e = w (l (g e).2) e := by
    have he' := in_three.mp h
    unfold w
    split
    · next hh =>
        have ht : e ∈ edges k a := mem_filter.mpr ⟨mem_univ _,hh⟩
        have h₁ := hj e (mem_union_left _ ht)
        have h₂ := hr e (mem_union_left _ ht)
        simp only [Function.comp_apply] at h₁ h₂
        simp only [P,h₁,h₂]
    split
    · next hh =>
        have ht : e ∈ edges k b := mem_filter.mpr ⟨mem_univ _,hh⟩
        have h₁ := hf e (mem_union_left _ ht)
        have h₂ := hr e (mem_union_right _ ht)
        simp only [Function.comp_apply] at h₁ h₂
        simp only [Q,h₁,h₂]
    have ht : e ∈ edges k c := mem_filter.mpr ⟨mem_univ _,by tauto⟩
    have h₁ := hf e (mem_union_right _ ht)
    have h₂ := hj e (mem_union_right _ ht)
    simp only [Function.comp_apply] at h₁ h₂
    simp only [R,h₁,h₂]
  have choose_points (i) : ∃ A B : D → ZMod 2 × ZMod 2,
      (∀ x : D, A x = B x ↔ x.val i = 0) ∧
      ∃ d d' : Fin 4, ∀ e ∈ three k a b c, e ∈ border g (block l i) →
        (w i e = A ∧ k e = d) ∨ (w i e = B ∧ k e = d') ∨ (w i e = A ∧ A = B) := by
    have hPQ (x : D) : P i x = Q i x ↔ x.val i = 0 :=
      (plane _ _ _).1.trans (by rw [he])
    have hPR (x : D) : P i x = R i x ↔ x.val i = 0 :=
      (plane _ _ _).2.1.trans (by rw [he])
    have hQR (x : D) : Q i x = R i x ↔ x.val i = 0 :=
      (plane _ _ _).2.2.trans (by rw [he])
    by_cases hi : i ∈ T
    · rcases hm i hi with ha|hb|hc
      · refine ⟨Q i,R i,hQR,b,c,fun e he hb => ?_⟩
        have := in_three.mp he
        simp only [w,if_neg (ha e hb)]
        split
        · exact .inl ⟨rfl,by assumption⟩
        have := ha e hb
        exact .inr (.inl ⟨rfl,by tauto⟩)
      · refine ⟨P i,R i,hPR,a,c,fun e he ha => ?_⟩
        have := in_three.mp he
        simp only [w,if_neg (hb e ha)]
        split
        · exact .inl ⟨rfl,by assumption⟩
        have := hb e ha
        exact .inr (.inl ⟨rfl,by tauto⟩)
      refine ⟨P i,Q i,hPQ,a,b,fun e he ha => ?_⟩
      have := in_three.mp he
      have := hc e ha
      unfold w
      split
      · exact .inl ⟨rfl,by assumption⟩
      exact .inr (.inl ⟨if_pos (by tauto),by tauto⟩)
    have h₁ : P i = Q i := funext fun x => (hPQ x).mpr (hs x i hi)
    have h₂ : P i = R i := funext fun x => (hPR x).mpr (hs x i hi)
    exact ⟨P i,Q i,hPQ,a,b,fun e _ _ => .inr (.inr ⟨by simp [w,← h₁,← h₂],h₁⟩)⟩
  choose A B hA hB using choose_points
  have ha (i) (hh : A i ≠ B i) : i ∈ T := by
    by_contra hi
    exact hh (funext fun x => (hA i x).mpr (hs x i hi))
  have h : Transmits g k (three k a b c) l A B w := ⟨hpass,hB⟩
  exact saving D T A B u hn hA (h.crowded hw hl ht ha)

#print axioms plane_saving

end
end RailBridge.PairRank
