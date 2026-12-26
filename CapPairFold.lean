import CapWordMixture

/-!
# Contraction of paths and triangles

The two words list the positions outside triangles. Give two paths
the same label if all cuts that retain entire triangles agree there.
Each nonconstant cut of the labels has at least two directed exits.
-/

namespace RailBridge.CapWord

open Finset Subdivision.LineCore
noncomputable section

variable {E I J A : Type} [Fintype E] [DecidableEq E]
    {R : Equiv.Perm (E × Bool)} {U : Word I (E × Bool)} {W : Word J (E × Bool)}

def port (U : Word I (E × Bool)) (W : Word J (E × Bool)) :=
  Sum.elim U.pos W.pos

/-- The two words visit all the positions outside triangles, without repetition. -/
structure Pair (R : Equiv.Perm (E × Bool)) (U : Word I (E × Bool))
    (W : Word J (E × Bool)) : Prop where
  left : ∀ i, U.pos (U.next i) = R (U.pos i)
  right : ∀ j, W.pos (W.next j) = R (W.pos j)
  inj : Function.Injective (port U W)
  range : ∀ p, (∃ e, port U W e = p) ↔ p ∉ trianglePorts R

structure Collapse (R : Equiv.Perm (E × Bool)) (q : E → A) : Prop where
  onto : Function.Surjective q
  same : ∀ p ∈ trianglePorts R, q p.1 = q (R p).1
  lift : ∀ f : E → Bool, (∀ p ∈ trianglePorts R, f p.1 = f (R p).1) →
    ∃ g : A → Bool, ∀ e, g (q e) = f e

theorem collapse (R : Equiv.Perm (E × Bool)) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (q : E → A), Collapse R q := by
  classical
  let T := {f : E → Bool // ∀ p ∈ trianglePorts R, f p.1 = f (R p).1}
  let c (e : E) : T → Bool := fun f => f.val e
  let S := univ.image c
  let q (e : E) : ↥S := ⟨c e,mem_image_of_mem _ (mem_univ e)⟩
  refine ⟨↥S,inferInstance,inferInstance,q,?_,?_,?_⟩
  · rintro ⟨a,ha⟩
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    exact ⟨e,rfl⟩
  · intro p hp
    exact Subtype.ext (funext fun f : T => f.property p hp)
  intro f hf
  exact ⟨fun a => a.val ⟨f,hf⟩,fun _ => rfl⟩

variable [Fintype I] [Fintype J]

theorem Pair.sum {B : Type} [AddCommMonoid B] (h : Pair R U W)
    (f : E × Bool → B) (hz : ∀ p ∈ trianglePorts R, f p = 0) :
    ∑ p, f p = (∑ i, f (U.pos i)) + ∑ j, f (W.pos j) := by
  have he : univ.image (port U W) = (trianglePorts R)ᶜ := by
    ext p
    simp [h.range]
  have hh := sum_subset (subset_univ (univ.image (port U W))) (f := f)
    (fun p _ hp => hz p (by simpa [he] using hp))
  rw [← hh,sum_image h.inj.injOn,Fintype.sum_sum_type]
  rfl

theorem exits_cross [DecidableEq A] (U : Word I A) (S : Finset A) :
    (∑ i, if decide (U.pos i ∈ S) ≠ decide (U.pos (U.next i) ∈ S) then 1 else 0) =
      2 * exits U S := by
  let w (a : A) : ℕ := if a ∈ S then 1 else 0
  have he (i : I) :
      (if decide (U.pos i ∈ S) ≠ decide (U.pos (U.next i) ∈ S) then 1 else 0) + w (U.pos i) =
        2 * (if U.pos i ∈ S ∧ U.pos (U.next i) ∉ S then 1 else 0) + w (U.pos (U.next i)) := by
    by_cases h : U.pos i ∈ S <;> by_cases h' : U.pos (U.next i) ∈ S <;> simp [h,h',w]
  have hc := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    Equiv.sum_comp U.next (fun i => w (U.pos i))] at hc
  exact Nat.add_right_cancel hc

theorem Pair.cuts [DecidableEq A] (h : Pair R U W) {q : E → A} (hq : Collapse R q)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card) :
    Cuts (fold U (fun p => q p.1)) (fold W (fun p => q p.1)) := by
  rintro S ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨i,rfl⟩ := hq.onto a
  obtain ⟨j,rfl⟩ := hq.onto b
  let f (e : E) := decide (q e ∈ S)
  have hl := h4 f ⟨i,j,by simp [f,ha,hb]⟩
  rw [card_filter, h.sum _ (by intro p hp; simp [f,hq.same p hp])] at hl
  have h₁ := exits_cross (fold U (fun p => q p.1)) S
  have h₂ := exits_cross (fold W (fun p => q p.1)) S
  simp only [fold, Function.comp_apply, h.left,h.right] at h₁ h₂ ⊢
  unfold f at hl
  omega

theorem triangle_equal {F : Finset (E × Bool)} (h : CapComplement R F)
    {f : E → Bool} (hf : ∀ p ∈ F, p ∈ trianglePorts R → f p.1 = f (R p).1) :
    ∀ p ∈ trianglePorts R, f p.1 = f (R p).1 := by
  intro p hp
  by_cases ht : p ∈ F
  · exact hf p ht hp
  have ha := h.1 p
  have hb := h.1 (R p)
  have hu : R.symm p ∈ F := by
    by_contra hn
    simp [portDegree,ht,hn] at ha
  have hv : R p ∈ F := by
    by_contra hn
    simp [portDegree,ht,hn] at hb
  have he := hf _ hu (trianglePorts_symm hp)
  have hh := hf _ hv (trianglePorts_apply hp)
  have hi : R (R p) = R.symm p := by
    apply R.injective
    simpa using (mem_filter.mp hp).2
  rw [Equiv.apply_symm_apply] at he
  rw [hi] at hh
  exact he.symm.trans hh.symm

end
end RailBridge.CapWord
