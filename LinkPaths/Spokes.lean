import LinkPaths.Orders

/-!
# Two triples at a vertex with three doubled spokes

The two marked groups have the same class on their rim edges.
Four parity patterns and three orders suffice.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

namespace Spokes

/-- Each group contains two spokes and the opposite edge. -/
def edge (e : Cell) : Fin 4 × Fin 4 :=
  if e.2 = 0 then ((e.1+1).castSucc,(e.1+2).castSucc) else (3,e.1.castSucc)

def port (w : Hub) : Fin 4 := w.2.castSucc

def marked : Finset Cell := univ.filter fun e => e.1 ≠ 2

theorem loopless : ∀ e, (edge e).1 ≠ (edge e).2 := by decide +kernel

theorem regular : ∀ v, incidences edge port (fun _ => true) (fun _ => true) true v = 6 := by
  decide +kernel

private def table (r : Fin 3) (p q : Bool) : ℕ :=
  let row : Fin 4 → ℕ := ![![3,12,1,2],![28,12,6,5],![3,19,6,5]] r
  row (if p then (if q then 1 else 2) else (if q then 3 else 0))

private def bits (r : Fin 3) (p q : Bool) (e : Cell) : Bool :=
  if e.1 = 2 then (table r p q).testBit (2 + (e.2 + 2).val)
  else if e.2 = r then (table r p q).testBit e.1.val else decide (e.2 = r + 1)

private theorem connects (r : Fin 3) (p q b : Bool) :
    Connected edge (color (bits r p q) b) := by
  have check : ∀ i : Fin 3, ∀ j k t : Bool, ∀ f : Fin 4 → Bool,
      (∀ e, bits i j k e = t → f (edge e).1 = f (edge e).2) → ∀ s, f s = f 3 := by
    decide +kernel
  intro f hf u v
  have hc := check r p q b f (fun e he => hf e (by simp [color,he]))
  exact (hc u).trans (hc v).symm

private def oddAt (x : Hub → Bool) (i : Fin 3) := x (false,i) ^^ x (true,i)

private theorem parity : ∀ r : Fin 3, ∀ x : Hub → Bool, Even (color x true).card →
    ∀ b v, incidences edge port (bits r (oddAt x 0) (oddAt x 1)) x b v % 2 = 0 := by
  decide +kernel

theorem response : Response edge port marked Prod.snd := by
  intro r x hx
  refine ⟨bits r (oddAt x 0) (oddAt x 1),
    fun b => ⟨connects _ _ _ _,parity r x (hx true) b⟩,?_⟩
  intro e he hr
  simp [bits,(mem_filter.mp he).2,hr]

#print axioms response
#print axioms regular

end Spokes

end
end RailBridge.SixBlock
