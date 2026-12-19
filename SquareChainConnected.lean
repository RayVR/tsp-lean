import PairLinks
import SquareChainLinks
import ChainFlip

/-!
# Connectivity on square chains

One repair connects every selected row in a matched chain.
The selected rows connect each unmatched chain.
-/

namespace RailBridge.Subdivision

open Finset

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] {n : ℕ}

theorem square_chain_connected
    (hn : 3 ≤ n) (R : Equiv.Perm (B × Bool))
    (t : (B × Fin n) × Bool → Bool) (D : Finset (B ⊕ (B × Bool)))
    (hD : ∀ p : B × Bool,
      (if Sum.inl p.1 ∈ D then 1 else 0) +
        (if Sum.inr (R p) ∈ D then 1 else 0) +
        (if Sum.inr (R (R p)) ∈ D then 1 else 0) = (1 : ℕ))
    (s : Bool)
    (hall : Connected
      (fun j : (((B × Fin n) × Bool) × Bool) =>
        (j.1, (squareCaps (chainPerm (Nat.le_of_succ_le hn) R) t j).1)) univ) :
    Connected
      (fun j : (((B × Fin n) × Bool) × Bool) =>
        (j.1, (squareCaps (chainPerm (Nat.le_of_succ_le hn) R) t j).1))
      (squareEdges (chainPerm (Nat.le_of_succ_le hn) R) t
          (chainRow hn R t D s) (chainCross hn R t D s) ∪
        squareEdges (chainPerm (Nat.le_of_succ_le hn) R) t
          (chainRepair D s) (fun _ => false)) := by
  let a := chainPerm (Nat.le_of_succ_le hn) R
  let M : B × Fin n → Bool := fun v => matchedChain D v.1
  let q := chainCross hn R t D s
  let y := chainRow hn R t D s
  let h : (B × Fin n) × Bool → Bool := chainRepair D s
  have hroot : ∃ p, a (a p) ≠ p ∨ y p = true ∨ h p = true := by
    let b : B := Classical.arbitrary B
    cases hm : matchedChain D b
    · let p := chainEnd (Nat.le_of_succ_le hn) (b, false)
      refine ⟨p, Or.inr (Or.inl ?_)⟩
      exact chainRow_end hn R t D hD s (b, false) hm
    · let k : Fin n := ⟨s.toNat, by cases s <;> simp <;> omega⟩
      let p : (B × Fin n) × Bool := ((b, k), true)
      refine ⟨p, Or.inr (Or.inr ?_)⟩
      simp [h, chainRepair, p, k, hm]
  apply pair_links a t M q y h hroot hall
  · intro p
    exact chainCross_choice hn R t D hD s p
  intro f hy htrans p _hp
  apply chain_links (Nat.le_of_succ_le hn) R f (matchedChain D) ?_ ?_ ?_ ?_ p
  · intro p hm
    apply hy (chainEnd (Nat.le_of_succ_le hn) p)
    left
    exact chainRow_end hn R t D hD s p hm
  · intro b k hk hm
    let u : (B × Fin n) × Bool := ((b, ⟨k, by omega⟩), true)
    let z : (B × Fin n) × Bool := ((b, ⟨k + 1, hk⟩), false)
    have hu := chainPerm_step (Nat.le_of_succ_le hn) R b k hk
    have hz : y z = true := chainRow_step hn R t D hD s b k hk hm
    have he := hy z (Or.inl hz)
    simpa [a, u, z, hu.1, hu.2, eq_comm] using he
  · exact htrans
  · intro b hm
    let k : Fin n := ⟨s.toNat, by cases s <;> simp <;> omega⟩
    let p : (B × Fin n) × Bool := ((b, k), true)
    refine ⟨k, hy p (Or.inr ?_)⟩
    simp [h, chainRepair, p, k, hm]

#print axioms square_chain_connected

end RailBridge.Subdivision
