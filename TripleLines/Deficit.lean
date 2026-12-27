import TripleLines.Plane
import Mathlib.LinearAlgebra.Pi

/-!
# A saving for an even part in a triple of colors

Add all vectors on the marked parts to the isotropic image.
At most two thirds of their dimension was already present.
Each marked part therefore saves one third of a component.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

open Paired Uniform

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {k : E → Fin 4}
    {l : V → I} {T R J : Finset I} {H : Finset E}
variable {a b c : Fin 4}

theorem CubicBound.connected (hw : CubicBound g H) : Connected g H := by
  intro f hf u v
  by_contra h
  let U := univ.filter fun w => f w = f u
  have hu : u ∈ U := by simp [U]
  have hv : v ∈ Uᶜ := by simp [U,Ne.symm h]
  have hs := hw.1 U ⟨u,hu⟩ ⟨v,hv⟩
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (H ∩ border g U).card by omega)
  obtain ⟨he,hb⟩ := mem_inter.mp he
  exact mem_border.mp hb (by simp [U,hf e he])

omit [Fintype I] [DecidableEq I] in
private theorem marked_space (T : Finset I) :
    ∃ R : Submodule (ZMod 2) (I → ZMod 2), finrank (ZMod 2) R = T.card ∧
      ∀ x ∈ R, ∀ i ∉ T, x i = 0 := by
  let L := Function.ExtendByZero.linearMap (ZMod 2) (@Subtype.val I (· ∈ T))
  refine ⟨LinearMap.range L,?_,?_⟩
  · have hi : Function.Injective L := Function.extend_injective (@Subtype.val_injective I (· ∈ T)) (0 : I → ZMod 2)
    rw [LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_coe]
  rintro _ ⟨f,rfl⟩ i hi
  exact Function.extend_apply' _ _ i (fun ⟨u,h⟩ => hi (h ▸ u.property))

variable {α β γ : Type}

private theorem label_saving (hw : CubicBound g (three k a b c))
    (hn : 2 ≤ Fintype.card I) (hl : Function.Surjective l) (u : I)
    (ht : ∀ i ∈ T, Marked g k (three k a b c) (block l i))
    (hm : ∀ i ∈ T, absent g k (block l i) a ∨ absent g k (block l i) b ∨ absent g k (block l i) c)
    {A : I → α} {B : I → β} {C : I → γ}
    (fa : Flat g (edges k b ∪ edges k c) (A ∘ l))
    (fb : Flat g (edges k a ∪ edges k c) (B ∘ l))
    (fc : Flat g (edges k a ∪ edges k b) (C ∘ l))
    {R : Submodule (ZMod 2) (I → ZMod 2)} (hR : ∀ x ∈ R, ∀ i ∉ T, x i = 0) :
    3 * finrank (ZMod 2) (LinearMap.range (labels A B C) ⊓ R : Submodule _ _) ≤ 2 * T.card := by
  let D : Submodule (ZMod 2) (I → ZMod 2) := LinearMap.range (labels A B C) ⊓ R
  have hx (x : D) : ∃ y, labels A B C y = x.val := x.property.1
  choose y hy using hx
  refine plane_saving hw hn hl u ht hm D (fun x => hR _ x.property.2)
    (fun i x => (y x).1 (A i)) (fun i x => (y x).2.1 (B i)) (fun i x => (y x).2.2 (C i))
    ?_ ?_ ?_ (fun i x => congrFun (hy x) i)
  · intro e he
    exact funext fun x => congrArg (y x).1 (fa e he)
  · intro e he
    exact funext fun x => congrArg (y x).2.1 (fb e he)
  intro e he
  exact funext fun x => congrArg (y x).2.2 (fc e he)

variable {Y : Type} [DecidableEq Y]

theorem triple_gain (hp : Proper g k) (hw : CubicBound g (three k a b c))
    (hn : 2 ≤ Fintype.card I) (hl : Function.Surjective l) (u : V)
    (ht : ∀ i ∈ T, Marked g k (three k a b c) (block l i))
    (hm : ∀ i ∈ T, absent g k (block l i) a ∨ absent g k (block l i) b ∨ absent g k (block l i) c)
    {f j r : V → Y}
    (hf : Respects g l (edges k b ∪ edges k c) f)
    (hj : Respects g l (edges k a ∪ edges k c) j)
    (hr : Respects g l (edges k a ∪ edges k b) r) :
    6 * (deficit f + deficit j + deficit r) + 6 + 2 * T.card ≤
      3 * (Fintype.card I + evenCount l) := by
  obtain ⟨A,hA,fa⟩ := lift_labels hl hf
  obtain ⟨B,hB,fb⟩ := lift_labels hl hj
  obtain ⟨C,hC,fc⟩ := lift_labels hl hr
  obtain ⟨R,hR,hR'⟩ := marked_space T
  have hm' := label_saving hw hn hl (l u) ht hm fa fb fc hR'
  have hs (x) (hx : x ∈ R) (i) (hi : ¬ Even (univ.filter fun v => l v = i).card) :
      x i = 0 := by
    apply hR' x hx
    intro hi'
    apply hi
    change Even (block l i).card
    exact (ht i hi').1
  have h := triple u l hl (hp.even a) (hp.even b) (hp.even c) hw.connected
    A B C hA hB hC fa fb fc R hs
  rw [hR] at h
  simp only [Fintype.card_coe] at h
  have pos (d : V → Y) : 0 < (univ.image d).card :=
    card_pos.mpr ⟨d u,mem_image_of_mem d (mem_univ u)⟩
  unfold deficit
  have := pos f
  have := pos j
  have := pos r
  omega

#print axioms triple_gain

end
end RailBridge.PairRank
