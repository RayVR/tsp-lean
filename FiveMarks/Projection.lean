import FiveMarks.Forms

/-!
# Reduction of a graph to sixteen coefficients

Use a connected partition with mark counts two, two and one.
The five marked differences determine all differences in the
three coordinates after the colors of the other edges are fixed.
-/

namespace RailBridge.FiveMarks
open Finset

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {p : E → Fin 3} {m : Fin 5 → E}

def outside {d : ℕ} (p : E → Fin 3) (m : Fin d → E) (j : Fin 3) : Finset E :=
  univ.filter fun e => p e = j ∧ e ∉ univ.image m

def observed (g : E → V × V) (m : Fin 5 → E) (F : Fin 3 → V → Bool) (i : Fin 5) :=
  change g (F (initial i)) (m i)

theorem determine {d : ℕ} {m : Fin d → E} {w : Fin d → Fin 3}
    (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : ∀ i, p (m i) = w i) (j : Fin 3)
    (f) (hf : fixed g (outside p m j) f)
    (hx : ∀ i, w i = j → change g f (m i) = false) : ∀ u v, f u = f v := by
  apply hp j
  intro e he
  have he' := (mem_filter.mp he).2
  apply change_zero.mp
  by_cases h : e ∈ univ.image m
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hx i ((hm i).symm.trans he')
  exact hf _ (mem_filter.mpr ⟨mem_univ _,he',h⟩)

/-- The coefficients are independent of the new colors on the marks.
They also apply when some of the marked differences are dependent. -/
theorem projection (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : ∀ i, p (m i) = initial i) :
    ∃ z : Input, ∀ F : Fin 3 → V → Bool, (∀ i, fixed g (outside p m i) (F i)) →
      ∀ j, across g F (m j) = forms Bool.xor Bool.and z (observed g m F) j := by
  have h (i) (f) (hf : fixed g (outside p m i) f)
      (hx : ∀ j, initial j = i → change g f (m j) = false) (e) :
      change g f e = false := change_zero.mpr (determine hp hm i f hf hx _ _)
  have ha (f) (hf : fixed g (outside p m 0) f) (hx : change g f (m 0) = false)
      (hy : change g f (m 1) = false) :=
    h 0 f hf (by intro j; fin_cases j <;> simp [initial,hx,hy])
  have hb (f) (hf : fixed g (outside p m 1) f) (hx : change g f (m 2) = false)
      (hy : change g f (m 3) = false) :=
    h 1 f hf (by intro j; fin_cases j <;> simp [initial,hx,hy])
  have hc (f) (hf : fixed g (outside p m 2) f) (hx : change g f (m 4) = false) :=
    h 2 f hf (by intro j; fin_cases j <;> simp [initial,hx])
  choose a a' hu using fun i => two_forms ha (m i)
  choose b b' hv using fun i => two_forms hb (m i)
  choose c hw using fun i => one_form hc (m i)
  refine ⟨![a 2,a' 2,a 3,a' 3,a 4,a' 4,b 0,b' 0,b 1,b' 1,b 4,b' 4,c 0,c 1,c 2,c 3],?_⟩
  intro F hF j
  funext i
  have u := fun j => hu j _ (hF 0)
  have v := fun j => hv j _ (hF 1)
  have w := fun j => hw j _ (hF 2)
  fin_cases j <;> fin_cases i <;> simp [across,forms,observed,initial] <;>
    first | exact u _ | exact v _ | exact w _

#print axioms projection

/-- Give each unmarked edge the direction of its initial coordinate.
If the five equations detect the five observations, the new basis
directions on the marks extend to connected spanning classes. -/
theorem projected_extension (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : ∀ i, p (m i) = initial i) (hi : Function.Injective m)
    {z : Input} (hz : ∀ F : Fin 3 → V → Bool, (∀ i, fixed g (outside p m i) (F i)) →
      ∀ j, across g F (m j) = forms Bool.xor Bool.and z (observed g m F) j)
    {w : Word} {T : Fin 3 → Vector} (hT : basis T) (hd : detects z w T) :
    ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      ∀ i, q (m i) = w i := by
  classical
  let M := univ.image m
  let y := Function.extend m w p
  let a (e : E) : Vector := if e ∈ M then T (y e) else fun j => decide (j = p e)
  have he (i) : a (m i) = T (w i) := by
    rw [show a (m i) = T (y (m i)) from if_pos (mem_image_of_mem _ (mem_univ _)),
      show y (m i) = w i from hi.extend_apply _ _ _]
  have h : FullRank g a := by
    intro F hf
    have hu (i) : fixed g (outside p m i) (F i) := by
      intro e he
      obtain ⟨_,rfl,hout⟩ := mem_filter.mp he
      have h' := hf e
      rw [show a e = fun j => decide (j = p e) from if_neg hout] at h'
      rwa [(by decide +kernel : ∀ i : Fin 3, ∀ v : Vector,
        dot (fun j => decide (j = i)) v = v i) (p e)] at h'
    have hx : ∀ i, observed g m F i = false := by
      apply hd
      intro i
      rw [← hz F hu,← he]
      exact hf _
    intro j
    apply determine hp hm _ _ (hu j)
    intro i hi
    subst j
    exact hx i
  obtain ⟨q,hq,hy⟩ := h.extend hT (M := M) (z := y) (fun e hu => if_pos hu)
  exact ⟨q,hq,fun i => (hy _ (mem_image_of_mem _ (mem_univ i))).trans (hi.extend_apply _ _ _)⟩

#print axioms projected_extension

end RailBridge.FiveMarks
