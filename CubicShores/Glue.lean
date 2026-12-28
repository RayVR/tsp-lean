import CubicShores.Corners
import Mathlib.Logic.Equiv.Fintype

/-!
# Match color names and join the two shores
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {B C : Finset E} {c d : E → Fin 3}

omit [DecidableEq E] in
theorem align {S : Finset E} (hc : Set.InjOn c ↑S) (hd : Set.InjOn d ↑S) :
    ∃ g : Equiv.Perm (Fin 3), ∀ e ∈ S, g (c e) = d e := by
  classical
  let i := Equiv.ofInjective _ hc.injective
  let j := Equiv.ofInjective _ hd.injective
  let k := i.symm.trans j
  refine ⟨k.extendSubtype,fun e he => ?_⟩
  change k.extendSubtype (i ⟨e,he⟩).val = (j ⟨e,he⟩).val
  rw [k.extendSubtype_apply_of_mem _ (i ⟨e,he⟩).property]
  change (j (i.symm (i ⟨e,he⟩))).val = _
  rw [i.symm_apply_apply]

omit [DecidableEq E] in
theorem Colors.permute (hc : Colors A p c) (g : Equiv.Perm (Fin 3)) :
    Colors A p (g ∘ c) := by
  intro e he i
  simpa only [Function.comp_apply,Equiv.apply_eq_iff_eq_symm_apply] using hc he (g.symm i)

omit [DecidableEq E] in
theorem Tait.permute (hc : Tait A p q c) (g : Equiv.Perm (Fin 3)) :
    Tait A p q (g ∘ c) :=
  ⟨hc.1.permute g,hc.2.permute g⟩

theorem Frame.three (hf : Frame A p q X Y B) (h : Cubic A p q)
    (hc : Tait B (cap B p X) (cap B q Y) c) (hw : width X Y = 3) :
    Set.InjOn c ↑(rim X Y) := by
  intro e he f ht hcf
  exact (color_three_unique (hf.cubic h) (hf.x.lower (Subset.refl _) hf.xs)
    (hf.y.lower (Subset.refl _) hf.ys) hc hw (c f)).unique ⟨he,hcf⟩ ⟨ht,rfl⟩

theorem align_three (hf : Frame A p q X Y B) (hg : Frame A p q (A \ X) (A \ Y) C)
    (h : Cubic A p q) (hc : Tait B (cap B p X) (cap B q Y) c)
    (hd : Tait C (cap C p (A \ X)) (cap C q (A \ Y)) d) (hw : width X Y = 3) :
    ∃ g : Equiv.Perm (Fin 3), ∀ e ∈ rim X Y, (g ∘ c) e = d e := by
  have hh := hg.three h hd ((width_opp hf.x.sub hf.y.sub).trans hw)
  rw [rim_opp hf.x.sub hf.y.sub] at hh
  exact align (hf.three h hc hw) hh

def join (X Y : Finset E) (c d : E → Fin 3) (e : E) :=
  if e ∈ X ∪ Y then c e else d e

theorem join_left (c d : E → Fin 3) {e : E} (he : e ∈ X ∪ Y) :
    join X Y c d e = c e := if_pos he

theorem join_right (heq : ∀ e ∈ rim X Y, c e = d e) {e : E}
    (he : e ∈ (A \ X) ∪ (A \ Y)) : join X Y c d e = d e := by
  by_cases h : e ∈ X ∪ Y
  · rw [join_left c d h]
    apply heq
    simp only [mem_rim,mem_union,mem_sdiff] at *
    tauto
  exact if_neg h

private theorem local_colors (hx : Side A p X) (hs : X ⊆ B)
    (hc : Colors B (cap B p X) c) (heq : ∀ e ∈ X, d e = c e)
    {e : E} (he : e ∈ X) (i : Fin 3) : ∃! f, f ∈ p e ∧ d f = i := by
  have hi := hc (hs he) i
  rw [original B p he] at hi
  obtain ⟨f,⟨hf,hc'⟩,hu⟩ := hi
  exact ⟨f,⟨hf,(heq f (hx.closed he hf)).trans hc'⟩,
    fun a ha => hu a ⟨ha.1,(heq a (hx.closed he ha.1)).symm.trans ha.2⟩⟩

theorem glue (hf : Frame A p q X Y B) (hg : Frame A p q (A \ X) (A \ Y) C)
    (hc : Tait B (cap B p X) (cap B q Y) c)
    (hd : Tait C (cap C p (A \ X)) (cap C q (A \ Y)) d)
    (heq : ∀ e ∈ rim X Y, c e = d e) : Tait A p q (join X Y c d) := by
  constructor
  · intro e he
    by_cases hx : e ∈ X
    · exact local_colors hf.x hf.xs hc.1 (fun _ h => join_left _ _ (mem_union_left _ h)) hx
    exact local_colors hg.x hg.xs hd.1 (fun _ h => join_right heq (mem_union_left _ h))
      (mem_sdiff.mpr ⟨he,hx⟩)
  intro e he
  by_cases hy : e ∈ Y
  · exact local_colors hf.y hf.ys hc.2 (fun _ h => join_left _ _ (mem_union_right _ h)) hy
  exact local_colors hg.y hg.ys hd.2 (fun _ h => join_right heq (mem_union_right _ h))
    (mem_sdiff.mpr ⟨he,hy⟩)

end CubicShores
