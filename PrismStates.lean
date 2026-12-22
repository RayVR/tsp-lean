import PrismStars

/-!
# Ten free bits on the prism line graph

Eight star equations give the colors on a spanning tree.
-/

namespace RailBridge.PrismStars
open Paired Finset

def fill (a b c d e f g h i j : Bool) : E → Bool :=
  let u := (b ^^ g) ^^ h
  let v := (c ^^ f) ^^ i
  let w := (b ^^ c) ^^ d
  let z := (u ^^ a) ^^ v
  ![(z ^^ e) ^^ f,(w ^^ i) ^^ j,(a ^^ e) ^^ g,(d ^^ h) ^^ j,
    z,u,a,v,b,w,c,d,e,f,g,h,i,j]

private theorem star_eq (x : E → Bool) (hx : Parity graph x) (v : V) :
    let s := x ∘ edges (some v)
    s 0 = ((s 1 ^^ s 2) ^^ s 3) ∧
    s 1 = ((s 0 ^^ s 2) ^^ s 3) := by
  have h : ∀ a b c d : Bool, Even (a.toNat + b.toNat + c.toNat + d.toNat) →
      a = ((b ^^ c) ^^ d) ∧ b = ((a ^^ c) ^^ d) := by decide
  have ha := hx (some v)
  rw [← (stars _).2,sum_image (fun i _ j _ => (stars _).1 i j),Fin.sum_univ_four] at ha
  exact h _ _ _ _ ha

theorem fill_eq (x : E → Bool) (hx : Parity graph x) :
    x = fill (x 6) (x 8) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) := by
  have h₅ : x 5 = ((x 8 ^^ x 14) ^^ x 15) := (star_eq x hx 3).1
  have h₇ : x 7 = ((x 10 ^^ x 13) ^^ x 16) := (star_eq x hx 6).1
  have h₉ : x 9 = ((x 8 ^^ x 10) ^^ x 11) := (star_eq x hx 1).2
  have h₄ : x 4 = ((x 5 ^^ x 6) ^^ x 7) := (star_eq x hx 0).1
  have h₀ : x 0 = ((x 4 ^^ x 12) ^^ x 13) := (star_eq x hx 2).1
  have h₁ : x 1 = ((x 9 ^^ x 16) ^^ x 17) := (star_eq x hx 4).1
  have h₂ : x 2 = ((x 6 ^^ x 12) ^^ x 14) := (star_eq x hx 5).1
  have h₃ : x 3 = ((x 11 ^^ x 15) ^^ x 17) := (star_eq x hx 7).1
  rw [h₅,h₇] at h₄
  rw [h₄] at h₀
  rw [h₉] at h₁
  funext d
  fin_cases d
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · rfl
  · exact h₇
  · rfl
  · exact h₉
  all_goals rfl

def mono (x : E → Bool) (v : V) : Prop :=
  ∀ j, x (edges (some v) j) = x (left v)

instance (x : E → Bool) (v : V) : Decidable (mono x v) := by
  unfold mono
  infer_instance

theorem mono_iff (x : E → Bool) (v : V) :
    mono x v ↔ ∀ d ∈ star graph (some v), x d = x (left v) := by
  rw [← (stars _).2]
  simp [mono]

theorem member (v : V) (j : Fin 4) : edges (some v) j ∈ star graph (some v) := by
  rw [← (stars _).2]
  exact mem_image_of_mem _ (mem_univ j)

#print axioms fill_eq
end RailBridge.PrismStars
