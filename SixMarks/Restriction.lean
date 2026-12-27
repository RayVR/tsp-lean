import FiveMarks.Projection
import SixMarks.Coordinates

/-!
# One code for all six possible free edges

The code comes from the partition with two marks of each color.
Use this one partition for all choices of the free position.
Each successful test gives a new partition on five specified marks.
-/

namespace RailBridge.SixMarks
open Finset

open FiveMarks

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {p : E → Fin 3} {m : Fin 6 → E}

private def readSix (g : E → V × V) (m : Fin 6 → E) (F : Fin 3 → V → Bool) (i : Fin 6) :=
  change g (F (start i)) (m i)

private theorem project (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : ∀ i, p (m i) = start i) :
    ∃ z : Code, ∀ F : Fin 3 → V → Bool, (∀ i, fixed g (outside p m i) (F i)) →
      ∀ j, across g F (m j) = expanded z (readSix g m F) j := by
  have h (i) (f) (hf : fixed g (outside p m i) f)
      (hx : ∀ j, start j = i → change g f (m j) = false) (e) :
      change g f e = false := change_zero.mpr (determine hp hm i f hf hx _ _)
  have ha (f) (hf : fixed g (outside p m 0) f) (hx : change g f (m 0) = false)
      (hy : change g f (m 1) = false) :=
    h 0 f hf (by intro j; fin_cases j <;> simp [start,hx,hy])
  have hb (f) (hf : fixed g (outside p m 1) f) (hx : change g f (m 2) = false)
      (hy : change g f (m 3) = false) :=
    h 1 f hf (by intro j; fin_cases j <;> simp [start,hx,hy])
  have hc (f) (hf : fixed g (outside p m 2) f) (hx : change g f (m 4) = false)
      (hy : change g f (m 5) = false) :=
    h 2 f hf (by intro j; fin_cases j <;> simp [start,hx,hy])
  choose a a' hu using fun i => two_forms ha (m i)
  choose b b' hv using fun i => two_forms hb (m i)
  choose c c' hw using fun i => two_forms hc (m i)
  refine ⟨![a 2,a' 2,a 3,a' 3,a 4,a' 4,a 5,a' 5,b 0,b' 0,b 1,b' 1,b 4,b' 4,b 5,b' 5,
    c 0,c' 0,c 1,c' 1,c 2,c' 2,c 3,c' 3],?_⟩
  intro F hF j
  funext i
  have u := fun j => hu j _ (hF 0)
  have v := fun j => hv j _ (hF 1)
  have w := fun j => hw j _ (hF 2)
  fin_cases j <;> fin_cases i <;> simp [across,expanded,readSix,start] <;>
    first | exact u _ | exact v _ | exact w _

theorem one_code (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : ∀ i, p (m i) = start i) (hi : Function.Injective m) :
    ∃ z : Code, ∀ d w T, basis T → detects (z ∘ pick d) w T →
      ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
        ∀ i, q (m (keep d i)) = w i := by
  obtain ⟨z,hz⟩ := project hp hm
  refine ⟨z,fun d w T hT ht => ?_⟩
  let q := (rotate d).symm ∘ p
  have hq (i) : Connected g (univ.filter fun e => q e = i) := by
    convert hp (rotate d i) using 1
    ext e
    simp [q,Equiv.symm_apply_eq]
  have he (i) : q ((m ∘ keep d) i) = initial i := by
    simp [q,hm,rotate_keep]
  apply projected_extension hq he (hi.comp (keep_spec d).1) _ hT ht
  intro F hF j
  let G (k) := F ((rotate d).symm k)
  have hg (k) : fixed g (outside p m k) (G k) := by
    intro e he'
    obtain ⟨_,rfl,hn⟩ := mem_filter.mp he'
    apply hF
    refine mem_filter.mpr ⟨mem_univ _,rfl,fun h => hn ?_⟩
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_univ _)
  have hd : readSix g m G d = false := by
    apply hF
    refine mem_filter.mpr ⟨mem_univ _,by simp [q,hm],?_⟩
    intro h
    obtain ⟨l,_,hh⟩ := mem_image.mp h
    exact ((keep_spec d).2 d).mpr ⟨l,hi hh⟩ rfl
  have hr : readSix g m G ∘ keep d = observed g (m ∘ keep d) F := by
    funext i
    simp [readSix,G,rotate_keep,observed]
  funext k
  have hv := congrFun (hz G hg (keep d j)) (rotate d k)
  rw [shrink _ _ d hd,hr] at hv
  simpa [across,G] using hv

#print axioms one_code

end RailBridge.SixMarks
