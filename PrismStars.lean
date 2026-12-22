import OneTerminal
import SplitPaths

/-!
# Stars on the line graph of the triangular prism

Use a vertex for each prism edge. The vertex for one rung is the root.
At each nonroot vertex the mark uses two opposite corners in the plane graph.
-/

namespace RailBridge.PrismStars
open Finset Paired
abbrev V := Fin 8
abbrev E := Fin 18

/-- The vertex order is aa', bc, b'c', ab, cc', a'b', ca, bb', c'a'. -/
def graph : E → Option V × Option V :=
  ![(none,some 2),(none,some 4),(none,some 5),(none,some 7),
    (some 0,some 2),(some 0,some 3),(some 0,some 5),(some 0,some 6),
    (some 1,some 3),(some 1,some 4),(some 1,some 6),(some 1,some 7),
    (some 2,some 5),(some 2,some 6),(some 3,some 5),(some 3,some 7),
    (some 4,some 6),(some 4,some 7)]

def edges : Option V → Fin 4 → E := Option.elim' ![0,1,2,3]
    ![![4,5,6,7],![8,9,10,11],![0,4,12,13],![5,8,14,15],
      ![1,9,16,17],![2,6,12,14],![7,10,13,16],![3,11,15,17]]

def left (v : V) : E := edges (some v) 0
def right (v : V) : E := edges (some v) (![1,1,1,3,1,1,3,1] v)

theorem stars : ∀ v, (∀ i j, edges v i = edges v j → i = j) ∧
    univ.image (edges v) = star graph v := by decide +kernel

theorem ports : Ports graph (edges none) :=
  ⟨fun _ _ => (stars none).1 _ _,(stars none).2⟩

theorem marks : ∀ v, left v ∈ star graph (some v) ∧ right v ∈ star graph (some v) ∧
    left v ≠ right v := by decide +kernel

theorem simple : (∀ d, (graph d).1 ≠ (graph d).2) ∧
    (∀ d e, graph d = graph e → d = e) ∧
    (∀ d e, graph d ≠ (graph e).swap) := by decide +kernel

private def width (f : Option V → Bool) : Prop :=
  ((∃ i j, f i ≠ f j) → 4 ≤ boundary graph f) ∧
  (2 ≤ (univ.filter fun v => f v = true).card →
   2 ≤ (univ.filter fun v => f v = false).card → 6 ≤ boundary graph f)

private theorem cuts (f : Option V → Bool) : width f := by
  have h : ∀ a b c d e i j k l : Bool,
      width (Option.elim' a ![b,c,d,e,i,j,k,l]) := by
    unfold width
    decide +kernel
  have hf : f = Option.elim' (f none)
      ![f (some 0),f (some 1),f (some 2),f (some 3),
        f (some 4),f (some 5),f (some 6),f (some 7)] := by
    funext v
    cases v with
    | none => rfl
    | some v => fin_cases v <;> rfl
  rw [hf]
  exact h _ _ _ _ _ _ _ _ _

theorem quartic : Quartic graph := by
  refine ⟨fun v => ?_,fun f => (cuts f).1⟩
  rw [← (stars v).2,card_image_of_injective _ (fun _ _ => (stars v).1 _ _)]
  simp

theorem six : SixCuts graph := by
  intro T ht hc
  apply (cuts _).2
  · simpa using ht
  · have he : (univ.filter fun v => decide (v ∈ T) = false) = Tᶜ := by ext; simp
    rwa [he]

#print axioms quartic
#print axioms six

end RailBridge.PrismStars
