import TourAmplification.Threshold

/-!
# A joint inequality from independent choices of neighbors

The original graph can have parallel edges. Every choice names an
edge of that graph. Different choices may name the same edge.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


namespace Visits
variable {V E J : Type} [Fintype E] [Fintype J]
    {c : J → V} {g : E → V × V}
    {h : J → Fin 3 → V} {x w : E → ℝ} {s u : V}

section

variable {D : Type} [Fintype D] {a : D → E}

private def collect [DecidableEq E] (a : D → E) (m : D → ℕ) (e : E) :=
  ∑ j, if a j = e then m j else 0

private theorem collect_price [DecidableEq E] (w : E → ℝ) (a : D → E) (m : D → ℕ) :
    price w (collect a m) = price (w ∘ a) m := by
  simp only [price,collect,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [mul_ite]

private theorem collect_cut [DecidableEq E] {l : D → V × V}
    (ha : ∀ i, g (a i) = l i ∨ g (a i) = (l i).swap) (m : D → ℕ) (f : V → Bool) :
    crossing g (collect a m) f = crossing l m f := by
  have h (b : Prop) [Decidable b] (v : D → ℕ) :
      (if b then ∑ i, v i else 0) = ∑ i, if b then v i else 0 := by
    split <;> simp_all only [ite_true, ite_false, sum_const_zero]
  simp only [crossing,collect,h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (a i)]
  · rcases ha i with hi|hi <;> simp [hi,ne_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  simp

end

/-- Each choice uses its specified edge, in either direction. -/
def Incident (g : E → V × V) (c : J → V) (h : J → Fin 3 → V)
    (a : J → Fin 3 → E) : Prop :=
  ∀ j i, g (a j i) = (c j,h j i) ∨ g (a j i) = (h j i,c j)

variable [Fintype V] {a : J → Fin 3 → E}

/-- One copy of the fractional cost and the price of all choices
suffice for one closed walk and two open walks. -/
theorem three (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e)
    (hc : ∀ f, Nonconstant f → (if f s = f u then 2 else 1) ≤ mass g x f)
    (ha : Incident g c h a) (hh : Access c h) (ht : Tests g x c h s u) :
    ∃ m n, Spans g m ∧ Ends g m s u 0 ∧ Spans g n ∧ Ends g n s u 1 ∧
      price w m + 2*price w n ≤ (∑ e, x e * w e) + ∑ j, ∑ i, w (a j i) := by
  classical
  let b : E ⊕ (J × Fin 3) → E := Sum.elim id (fun d => a d.1 d.2)
  have hb (d) : g (b d) = project c (options g h) d ∨
      g (b d) = (project c (options g h) d).swap := by
    rcases d with e|⟨j,i⟩
    · exact Or.inl rfl
    exact ha j i
  have hL (e) : (options g h e).1 ≠ (options g h e).2 := by
    cases e with
    | inl e => simpa [options] using hl e
    | inr d => simp [options]
  have hp (e) : 0 ≤ Sum.elim x (fun _ : J × Fin 3 => (1 : ℝ)) e := by
    cases e with
    | inl e => exact hx e
    | inr d => exact zero_le_one
  obtain ⟨m,n,_,_,hm,em,hn,en,hprice⟩ :=
    joint hL (w := w ∘ b) (fun e => hw _) hp (threshold hx hc ht)
      (hh.forces g s s) (hh.forces g s u)
  refine ⟨collect b m,collect b n,?_,?_,?_,?_,?_⟩
  · simpa only [Spans,collect_cut hb] using hm
  · simpa only [Ends,collect_cut hb] using em
  · simpa only [Spans,collect_cut hb] using hn
  · simpa only [Ends,collect_cut hb] using en
  rw [collect_price,collect_price]
  simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,b] using hprice

#print axioms three

end Visits
end
end TourAmplification
