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
    3 * finrank (ZMod 2) (LinearMap.range (labels A B C) ⊓ R : Submodule _ _) + min 1 T.card ≤ 2 * T.card := by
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

omit [Fintype I] in
/-- A relation supported at just one part changes its first coordinate
exactly on the exits of color a. Two such exits would form a two-edge cut. -/
private theorem no_indicator (hw : CubicBound g (three k a b c))
    (i : I) (hi : (edges k a ∩ border g (block l i)).card = 2)
    (x y z : I → ZMod 2)
    (hx : Flat g (edges k b ∪ edges k c) (x ∘ l))
    (hy : Flat g (edges k a ∪ edges k c) (y ∘ l))
    (hz : Flat g (edges k a ∪ edges k b) (z ∘ l))
    (hm : ∀ j, j ≠ i → x j + y j + z j = 0) : x i + y i + z i = 0 := by
  by_contra hn
  have ht (v) : v ∈ block l i ↔ x (l v) + y (l v) + z (l v) ≠ 0 := by
    rw [mem_block]
    by_cases h : l v = i
    · simp [h,hn]
    simp [h,hm (l v) h]
  have hb (e) (he : e ∈ edges k a) :
      e ∈ border g (block l i) ↔ x (l (g e).1) ≠ x (l (g e).2) := by
    have hu := hy e (mem_union_left _ he)
    have hv := hz e (mem_union_left _ he)
    simp only [Function.comp_apply] at hu hv
    constructor
    · intro h heq
      exact (mem_border.mp h) (by rw [ht,ht,hu,hv,heq])
    intro h
    apply mem_border.mpr
    rw [mem_block,mem_block]
    intro hs
    by_cases hd : l (g e).2 = i
    · exact h (congrArg x ((hs.mpr hd).trans hd.symm))
    have h₁ := hm _ (mt hs.mp hd)
    have h₂ := hm _ hd
    rw [hu,hv] at h₁
    exact h (add_right_cancel (add_right_cancel (h₁.trans h₂.symm)))
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (edges k a ∩ border g (block l i)).card by omega)
  obtain ⟨ha,he⟩ := mem_inter.mp he
  let U := univ.filter fun v => x (l v) = x (l (g e).2)
  have hs := hw.1 U ⟨(g e).2,by simp [U]⟩ ⟨(g e).1,by simp [U,(hb e ha).mp he]⟩
  have hl : three k a b c ∩ border g U ⊆ edges k a ∩ border g (block l i) := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hd
    have hx' : x (l (g d).1) ≠ x (l (g d).2) := fun h => (mem_border.mp h₂) (by simp [U,h])
    unfold three at h₁
    rw [union_assoc] at h₁
    rcases mem_union.mp h₁ with h|h
    · exact mem_inter.mpr ⟨h,(hb d h).mpr hx'⟩
    exact False.elim (hx' (hx d h))
  have := card_le_card hl
  omega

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
      3 * (Fintype.card I + evenCount l) ∧
    (6 * (deficit f + deficit j + deficit r) + 6 + 2 * T.card =
      3 * (Fintype.card I + evenCount l) → ∀ i, Even (block l i).card →
        (edges k a ∩ border g (block l i)).card ≠ 2) := by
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
  refine ⟨by omega,?_⟩
  intro heq i hi hc
  have ht0 : T.card = 0 := by omega
  obtain ⟨S,hS,hout⟩ := marked_space ({i} : Finset I)
  have hbot : (LinearMap.range (labels A B C) ⊓ S : Submodule _ _) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    have hout' (j) (hj : j ≠ i) : x j = 0 := hout x hx.2 j (by simpa using hj)
    funext j
    by_cases hj : j = i
    · subst j
      obtain ⟨p,hp⟩ := hx.1
      have hh := no_indicator hw i hc (p.1 ∘ A) (p.2.1 ∘ B) (p.2.2 ∘ C)
        (fa.comp _) (fb.comp _) (fc.comp _) (by
          intro j hj
          exact (congrFun hp j).trans (hout' j hj))
      exact (congrFun hp i).symm.trans hh
    exact hout' j hj
  have hh (x) (hx : x ∈ S) (j) (hj : ¬ Even (univ.filter fun v => l v = j).card) :
      x j = 0 := by
    apply hout _ hx
    simp only [mem_singleton]
    rintro rfl
    exact hj hi
  have hh' := triple u l hl (hp.even a) (hp.even b) (hp.even c) hw.connected
    A B C hA hB hC fa fb fc S hh
  rw [hbot,hS] at hh'
  simp only [Fintype.card_coe,card_singleton,finrank_bot] at hh'
  omega

#print axioms triple_gain

end
end RailBridge.PairRank
