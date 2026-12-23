import TwoFreeCovers
import MarkedIsolation
import ThreeMarks

/-!
# Two independent corrections with fixed root edges

The auxiliary graph has a vertex for each initial edge.
The two pairs at each nonroot vertex give free edges.
A third edge between the pairs records a change of parity at that vertex.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

def pairLinks (p : V → Fin 4 → E) : (V × Bool) ⊕ V → E × E
  | .inl (v,false) => (p v 0,p v 1)
  | .inl (v,true) => (p v 2,p v 3)
  | .inr v => (p v 0,p v 2)

def changeAt (X : Finset ((V × Bool) ⊕ V)) (v : V) : ZMod 2 :=
  if .inr v ∈ X then 1 else 0

theorem even_change (hp : Orders g p) (hr : Ports g r)
    {X : Finset ((V × Bool) ⊕ V)} (he : EvenState (pairLinks p) X) :
    ∃ y, Switch p r (changeAt X) y := by
  apply switch_of_orthogonal hp hr
  intro z hz
  have h := he z
  rw [← univ_inter X,← sum_ite_mem,Fintype.sum_sum_type] at h
  have hf : ∀ a : V × Bool,
      z (pairLinks p (.inl a)).1 + z (pairLinks p (.inl a)).2 = 0 := by
    rintro ⟨v,_|_⟩ <;> simp [pairLinks,(hz v).1,(hz v).2,CharTwo.add_self_eq_zero]
  simp only [hf,ite_self,sum_const_zero,zero_add] at h
  simpa [changeAt,gapBit,pairLinks] using h

theorem link_cut_lower {k : ℕ} {R : Finset E}
    (hw : ∀ z : E → Bool, PathSubtour.Nonconstant z →
      (∀ v, z (p v 0) = z (p v 1) ∧ z (p v 2) = z (p v 3)) →
      k ≤ (univ.filter fun v => z (p v 0) ≠ z (p v 2)).card +
        (R.filter fun e => z e = true).card)
    (z : E → Bool) (hn : PathSubtour.Nonconstant z)
    (hz : ∀ e ∈ (univ.image Sum.inl : Finset ((V × Bool) ⊕ V)),
      z (pairLinks p e).1 = z (pairLinks p e).2) :
    k ≤ (univ.filter fun e => z (pairLinks p e).1 ≠ z (pairLinks p e).2).card +
      ∑ e ∈ univ.filter (fun e => z e = true), (if e ∈ R then 1 else 0 : ℕ) := by
  have hf (i : V) : z (p i 0) = z (p i 1) ∧ z (p i 2) = z (p i 3) :=
    ⟨hz (.inl (i,false)) (by simp),hz (.inl (i,true)) (by simp)⟩
  have he : univ.filter (fun e => z (pairLinks p e).1 ≠ z (pairLinks p e).2) =
      (univ.filter fun v => z (p v 0) ≠ z (p v 2)).image Sum.inr := by
    ext e
    rcases e with ⟨v,_|_⟩|v <;> simp [pairLinks,(hf v).1,(hf v).2]
  have hs : (univ.filter (fun e => z e = true)) ∩ R =
      R.filter fun e => z e = true := by ext; simp [and_comm]
  rw [he,card_image_of_injective _ Sum.inr_injective]
  simpa only [sum_ite_mem,hs,sum_const,smul_eq_mul,mul_one] using hw z hn hf

theorem two_changes (hg : Quartic g) (hp : Orders g p) (hr : Ports g r)
    (hw : ∀ z : E → Bool, PathSubtour.Nonconstant z →
      (∀ v, z (p v 0) = z (p v 1) ∧ z (p v 2) = z (p v 3)) →
      4 ≤ (univ.filter fun v => z (p v 0) ≠ z (p v 2)).card +
        ((star g none).filter fun e => z e = true).card)
    (d : Bool → V → Bool) :
    ∃ (y : Bool → E → ZMod 2) (δ : Bool → V → ZMod 2),
      (∀ i, Switch p r (δ i) (y i)) ∧ ∀ v, ∃ i, δ i v = if d i v then 1 else 0 := by
  let S : Finset ((V × Bool) ⊕ V) := univ.image Sum.inl
  let w (e : E) : ℕ := if e ∈ star g none then 1 else 0
  haveI : Nonempty E := ⟨r 0⟩
  have ht : ∑ e, w e ≤ 4 := by simp [w,sum_ite_mem,hg.degree]
  have hc := link_cut_lower hw
  obtain ⟨X,hX,h⟩ := two_even_choices w ht hc (fun i => Sum.elim (fun _ => false) (d i))
  choose y hy using fun i => even_change hp hr (hX i)
  refine ⟨y,fun i => changeAt (X i),hy,?_⟩
  intro v
  obtain ⟨i,hi⟩ := h (.inr v) (by simp [S])
  refine ⟨i,?_⟩
  change decide (Sum.inr v ∈ X i) = d i v at hi
  simp [changeAt,← hi]

/-- Preserve the two initial root patterns. Each mark changes color in one or more rows. -/
theorem separate_marks (hg : Quartic g) (hp : Orders g p) (hr : Ports g r)
    (hw : ∀ z : E → Bool, PathSubtour.Nonconstant z →
      (∀ v, z (p v 0) = z (p v 1) ∧ z (p v 2) = z (p v 3)) →
      4 ≤ (univ.filter fun v => z (p v 0) ≠ z (p v 2)).card +
        ((star g none).filter fun e => z e = true).card)
    (x : Bool → E → Bool) (he : ∀ i, Parity g (x i)) :
    ∃ y : Bool → E → Bool, (∀ i, Parity g (y i)) ∧
      (∀ i j, y i (r j) = x i (r j)) ∧ ∀ v, ∃ i, y i (p v 0) ≠ y i (p v 1) := by
  obtain ⟨a,d,h,hv⟩ := two_changes hg hp hr hw
    (fun i v => decide (x i (p v 0) = x i (p v 1)))
  refine ⟨fun i e => x i e ^^ paintBit (a i) e,
    fun i => (he i).xor ((h i).legal hp hr).paintBit,?_,?_⟩
  · intro i j
    simp [paintBit,(h i).1]
  intro v
  obtain ⟨i,hi⟩ := hv v
  refine ⟨i,?_⟩
  have ht : ∀ u v : Bool, ∀ a b : ZMod 2,
      a+b = (if decide (u = v) then 1 else 0) →
      (u ^^ decide (a = 1)) ≠ (v ^^ decide (b = 1)) := by decide
  exact ht _ _ _ _ (((h i).2 v).1.trans hi)

#print axioms separate_marks
#print axioms two_changes

end
end RailBridge.Paired
