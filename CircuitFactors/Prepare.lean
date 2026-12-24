import CircuitFactors.Pairs
import CircuitFactors.Fill

/-!
# Local choices before the exterior coloring
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

/-- Choose an even group at the boundary before the exterior coloring.
A split of that group can survive the later changes to vertex degrees. -/
theorem prepare_shore (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Finset V} (ha : 4 ≤ A.card) (hd : (border g A).card = 6)
    (ht : ∀ v ∈ A, ∃ F : Finset E, Joins g F (A.erase v) ∧ Joins g (inside g A \ F) A) :
    ∃ L ⊆ border g A, Even L.card ∧ 4 ≤ L.card ∧ ∀ Y : Finset E,
      Disjoint Y (inside g A) → Even (Y ∩ border g A).card →
      (Y ∩ L).Nonempty → (L \ Y).Nonempty →
      ∃ D R : Finset E, R ⊆ inside g A ∧ (D ∩ border g A).card = 2 ∧
        Even (D ∩ inside g A).card ∧
        ∀ v ∈ A, Even (D ∩ star g v).card ∧ Even ((Y ∪ R) ∩ star g v).card ∧
          ((Y ∪ R) ∩ (D ∩ star g v)).card % 2 = ((D ∩ star g v).card / 2) % 2 := by
  let ok (D : Finset E) := D ⊆ inside g A ∪ border g A ∧
    (∃ b : V → Bool, ∀ e ∈ D ∩ inside g A, b (g e).1 ≠ b (g e).2) ∧
    Even (D ∩ inside g A).card ∧ (∀ v ∈ A, Even (D ∩ star g v).card) ∧
    Joins g (inside g A \ D) A
  obtain ⟨L,hL,he,hc,h⟩ := choose_group (K := fun D => D ∩ border g A)
    (ok := ok) hd.ge (by rw [hd]; decide) fun _ hb hc => removable_ports hl ha ht hb hc
  refine ⟨L,hL,he,hc,?_⟩
  intro Y hy hy' h₁ h₂
  obtain ⟨D,_,hp,⟨hD,hb,hi,hv,hj⟩,hs⟩ := h Y hy' h₁ h₂
  obtain ⟨R,hr,hR⟩ := fill hl hy hy' hj hD hb hi hp hv hs
  exact ⟨D,R,hr,hp,hi,fun v hvA => ⟨hv v hvA,hR v hvA⟩⟩

#print axioms prepare_shore

end
end RailBridge.Paired
