import ChargeRank
import PortMixture

/-!
# The mean rank from independent component labels

Use the selected part again if it has a second vertex.
For a singleton with charge one, omit its label from the dimension estimate.
This saves the cost of a comparison at a monochromatic root.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    {g : E → Option V × Option V} {e : Fin 4 → E} {b : Fin 4 → V} {r : V}
    {x : Fin 3 → E → Bool} {l : V → J} {f : Fin 3 × Bool → V → V}

theorem charge_average (hg : Quartic g) (he : Ports g e)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hx : ∀ i, Parity g (x i)) (hxor : ∀ d, x 2 d = (x 0 d ^^ x 1 d))
    (hsep : Separates g (fun j : Fin 3 × Bool => color (x j.1) j.2)
      (fun (_ : Unit) _ => (1 : ZMod 2)))
    (hmono : ∀ i k c d, (∀ j, x i (e j) = c) → (∀ j, x k (e j) = d) → i = k)
    {s : Option V} (hs : ∀ i c, ∃ d ∈ star g s, x i d = c)
    (hr : s ≠ none → ∃ i c, ∀ d ∈ star g none, x i d = c)
    {u : V} (hu : s = none ∨ s = some u)
    (hl : Function.Surjective l)
    (hf : ∀ j, Respects (interior g r) l (color (x j.1) j.2) (f j)) :
    ∃ a, u ≠ a ∧
      3 * (∑ t : Fin 3 × Bool, 1/3 * (deficit (f t) : ℝ)) ≤
        (Fintype.card J : ℝ) - 1 +
          if l u = l a ∧ (univ.filter fun k => l (b k) = l u).card ≤ 2 then 1 else 0 := by
  obtain ⟨a,ha,ha'⟩ : ∃ a, u ≠ a ∧ (l u ≠ l a → ∀ v, u ≠ v → l u ≠ l v) := by
    by_cases h : ∃ v, u ≠ v ∧ l u = l v
    · obtain ⟨v,hv,hv'⟩ := h
      exact ⟨v,hv,fun hn => (hn hv').elim⟩
    push_neg at h
    obtain ⟨v,hv⟩ := exists_ne u
    exact ⟨v,Ne.symm hv,fun _ => h⟩
  let O : Finset J := if s ≠ none ∧ l u ≠ l a then univ.erase (l u) else univ
  have ho : O.Nonempty := by
    refine ⟨l a,?_⟩
    unfold O
    split
    · rename_i h
      exact mem_erase.mpr ⟨Ne.symm h.2,mem_univ _⟩
    exact mem_univ _
  have hc (v : V) (hv : some v ≠ s) : l v ∈ O := by
    unfold O
    split
    · rename_i h
      have hv' : u ≠ v := fun h' => hv (by rw [hu.resolve_left h.1,h'])
      exact mem_erase.mpr ⟨Ne.symm (ha' h.2 v hv'),mem_univ _⟩
    exact mem_univ _
  have h := charge_rank hg he hb hx hxor hsep hmono hs hr hl hf ho hc u
  let p := (univ.filter fun k => l (b k) = l u).card ≤ 2
  have ht : (∑ t, deficit (f t)) + 1 ≤ Fintype.card J +
      if l u = l a ∧ p then 1 else 0 := by
    have hh := card_pos.mpr ho
    have hi := card_erase_add_one (mem_univ (l u))
    rw [card_univ] at hi
    change _ ≤ O.card - 1 + if s ≠ none ∧ p then 1 else 0 at h
    unfold O at h hh
    by_cases h₁ : s = none <;> by_cases h₂ : l u = l a <;> by_cases h₃ : p <;>
      simp [h₁,h₂,h₃,card_univ] at h hh ⊢ <;> omega
  refine ⟨a,ha,?_⟩
  have hu' := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hu'
  rw [← mul_sum]
  change _ ≤ _ - 1 + if l u = l a ∧ p then _ else _
  linarith

#print axioms charge_average
end
end RailBridge.Paired
