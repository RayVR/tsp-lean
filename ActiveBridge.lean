import BridgeSwitch
import SwitchNetwork

/-!
# Active rails with weighted bridges

Weighted bridges and local switches connect all active rails.
The proof uses `bridge_switch` on the subtype of active rails.
-/

namespace CircuitSwitch

open Finset
open scoped Classical

/-- Local charges and one third of the fees suffice to connect all active rails. -/
theorem active_bridge {I E R : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
    (r : I → Fin 4 → E) (u : I → Fin 4) (z : R → I × I)
    (m : I → R) (hm : ∀ e, (univ.filter fun i => m i = e).card = 2)
    (h : ∀ g : E → Bool, Even (∑ i, ones (g ∘ r i)))
    (hc : ∀ g : E → Bool, ActiveCut r g → (∀ i, Even (ones (g ∘ r i))) →
      let f := fun i => g (r i (u i))
      3 ≤ (univ.filter fun i => ¬Flat (g ∘ r i)).card +
        (univ.filter fun e => f (z e).1 ≠ f (z e).2).card)
    (p : I → Bool → ℝ) (c : I → ℝ) :
    ∃ (B : Finset R) (d : I → Bool),
      (∀ g : E → Bool, (∀ i, Pairs (d i) (g ∘ r i)) →
        (∀ e ∈ B, g (r (z e).1 (u (z e).1)) = g (r (z e).2 (u (z e).2))) →
        ∀ i j k l, g (r i k) = g (r j l)) ∧
      (∑ i, p i (d i)) + (∑ i ∈ univ.filter (fun i => m i ∈ B), if d i then c i else 0) ≤
        ∑ i, (charge (p i false) (p i true) + 1/3 * c i) := by
  let V := {e : E // ∃ i k, r i k = e}
  obtain ⟨i₀⟩ := ‹Nonempty I›
  letI : Nonempty V := ⟨⟨r i₀ 0, i₀, 0, rfl⟩⟩
  let r' : I → Fin 4 → V := fun i k => ⟨r i k, i, k, rfl⟩
  let a : R → V × V := fun e => (r' (z e).1 (u (z e).1), r' (z e).2 (u (z e).2))
  let ext : (V → Bool) → E → Bool := fun f x =>
    if hx : ∃ i k, r i k = x then f ⟨x, hx⟩ else false
  have hext (f : V → Bool) (i : I) (k : Fin 4) : ext f (r i k) = f (r' i k) :=
    dif_pos ⟨i, k, rfl⟩
  have hcomp (f : V → Bool) (i : I) : ext f ∘ r i = f ∘ r' i :=
    funext fun k => hext f i k
  obtain ⟨B, d, hjoined, hcost⟩ := bridge_switch r' a m hm
    (fun f => by simpa [hcomp f] using h (ext f))
    (fun f hne he => by
      rcases hne with ⟨⟨_, i, k, rfl⟩, ⟨_, j, l, rfl⟩, hxy⟩
      have hact : ActiveCut r (ext f) := ⟨i, j, k, l, by simpa [hext] using hxy⟩
      simpa [hcomp f, hext f, a] using hc (ext f) hact (by simpa [hcomp f] using he))
    p c
  exact ⟨B, d, fun g hp hB i j k l =>
    hjoined (fun v => g v.val) ⟨fun e => hB e.val e.prop, hp⟩ (r' i k) (r' j l), hcost⟩

#print axioms active_bridge

end CircuitSwitch
