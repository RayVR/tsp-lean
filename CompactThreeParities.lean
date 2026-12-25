import CompactUniformLift
import EvenLoads

/-!
# Three parity joins in the compact bipartite gadget

Three connected spanning subgraphs realize each triple of even terminal sets.
Bit e of a mask selects internal edge e. Each row gives four choices for one set.
Their combined load is at most two on each internal edge.
-/

namespace RailBridge.Join

open Finset RailBridge.Subdivision

noncomputable section

private def terminalCode (S : Finset (Fin 4)) : Fin 8 :=
  match decide ((0 : Fin 4) ∈ S), decide ((1 : Fin 4) ∈ S),
      decide ((2 : Fin 4) ∈ S), decide ((3 : Fin 4) ∈ S) with
  | false, false, false, false => 0
  | true, true, false, false => 1
  | true, false, true, false => 2
  | false, true, true, false => 3
  | true, false, false, true => 4
  | false, true, false, true => 5
  | false, false, true, true => 6
  | true, true, true, true => 7
  | _, _, _, _ => 0

private def terminalPattern : Fin 8 → Finset (Fin 4) :=
  ![∅, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, univ]

private theorem terminalPattern_code (S : Finset (Fin 4)) (hS : Even S.card) :
    terminalPattern (terminalCode S) = S := by
  revert S
  decide +kernel

private def compactMask : Fin 8 → Fin 4 → ℕ :=
  ![![3445, 6382, 9883, 12509],
    ![3431, 13257, 16010, 16010],
    ![3508, 6953, 9439, 12953],
    ![3494, 3875, 12501, 9875],
    ![3444, 3882, 12508, 12508],
    ![3430, 12621, 16011, 16011],
    ![3438, 6389, 13083, 12917],
    ![3452, 13284, 16017, 16017]]

private def maskLoad (q : Fin 8) (a : Fin 4) (e : Fin 14) : ℕ :=
  if (compactMask q a).testBit e.val then 1 else 0

private theorem mask_valid :
    ∀ q a,
      (∀ v, Odd (loadDegree compactEdge (maskLoad q a) v) ↔
        ∃ p ∈ terminalPattern q, compactPort p = v) ∧
      Connected compactEdge (univ.filter fun e ↦ 0 < maskLoad q a e) := by
  simp only [Connected]
  decide +kernel

private theorem exists_mask_choice (i j k : Fin 8) :
    ∃ a b c : Fin 4, ∀ e : Fin 14,
      maskLoad i a e + maskLoad j b e + maskLoad k c e ≤ 2 := by
  revert i j k
  decide +kernel

/-- One connected subgraph suffices for each even terminal set. -/
theorem compact_one_parity (S : Finset (Fin 4)) (hS : Even S.card) :
    ∃ f : Fin 14 → ℕ,
      (∀ v, Odd (loadDegree compactEdge f v) ↔ ∃ p ∈ S, compactPort p = v) ∧
      Connected compactEdge (univ.filter fun e ↦ 0 < f e) ∧
      ∀ e, f e ≤ 1 := by
  obtain ⟨hp,hc⟩ := mask_valid (terminalCode S) 0
  rw [terminalPattern_code S hS] at hp
  refine ⟨maskLoad (terminalCode S) 0,hp,hc,?_⟩
  intro e
  unfold maskLoad
  split <;> decide

/-- Three even terminal sets have connected realizations with combined load at most two. -/
theorem compact_three_parities (S : Fin 3 → Finset (Fin 4))
    (hS : ∀ j, Even (S j).card) :
    ∃ f : Fin 3 → Fin 14 → ℕ,
      (∀ j v, Odd (loadDegree compactEdge (f j) v) ↔
        ∃ p ∈ S j, compactPort p = v) ∧
      (∀ j, Connected compactEdge (univ.filter fun e ↦ 0 < f j e)) ∧
      ∀ e, (∑ j, f j e) ≤ 2 := by
  let q := fun j => terminalCode (S j)
  obtain ⟨a,b,c,h⟩ := exists_mask_choice (q 0) (q 1) (q 2)
  let x : Fin 3 → Fin 4 := ![a,b,c]
  refine ⟨fun j => maskLoad (q j) (x j), ?_, fun _ => (mask_valid _ _).2, ?_⟩
  · intro j v
    have hpat : terminalPattern (q j) = S j := terminalPattern_code _ (hS j)
    exact ((mask_valid _ _).1 v).trans (by rw [hpat])
  intro e
  rw [Fin.sum_univ_three]
  exact h e

/- The first column can use visit edges 1 and 11. The second can use 5 and 6.
Each column can use the two squares. -/
private def pairLoad (q : Fin 8) (j : Fin 2) (e : Fin 14) : ℕ :=
  let a : Fin 8 → Fin 2 → ℕ :=
    ![![3742,5365], ![5775,5817], ![6812,5809], ![3734,5373],
      ![3743,5364], ![5774,5717], ![6813,5725], ![3735,5372]]
  if (a q j).testBit e.val then 1 else 0

private theorem pair_valid :
    ∀ q j, (∀ v, Odd (loadDegree compactEdge (pairLoad q j) v) ↔
      ∃ p ∈ terminalPattern q, compactPort p = v) ∧
      Connected compactEdge (univ.filter fun e => 0 < pairLoad q j e) := by
  simp only [Connected]
  decide +kernel

/-- Reserve one use of each step of the Hamiltonian cycle.
Two more rows can prescribe their terminal parities independently. -/
theorem compact_two_parities (S : Fin 2 → Finset (Fin 4))
    (hS : ∀ j, Even (S j).card) :
    ∃ f : Fin 2 → Fin 14 → ℕ,
      (∀ j v, Odd (loadDegree compactEdge (f j) v) ↔
        ∃ p ∈ S j, compactPort p = v) ∧
      (∀ j, Connected compactEdge (univ.filter fun e => 0 < f j e)) ∧
      ∀ e, (∑ j, f j e) ≤ if visitStep e then 1 else 2 := by
  let q := fun j => terminalCode (S j)
  refine ⟨fun j => pairLoad (q j) j, ?_, fun j => (pair_valid _ j).2, ?_⟩
  · intro j v
    have hpat : terminalPattern (q j) = S j := terminalPattern_code _ (hS j)
    exact ((pair_valid _ j).1 v).trans (by rw [hpat])
  have hb : ∀ a b e, pairLoad a 0 e + pairLoad b 1 e ≤
      if visitStep e then 1 else 2 := by decide +kernel
  intro e
  rw [Fin.sum_univ_two]
  exact hb _ _ _

#print axioms compact_two_parities
#print axioms compact_three_parities

end

end RailBridge.Join
