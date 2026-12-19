import PinIncidence
import BlockDensity

/-!
# A split graph for a specified boundary law

Use one vertex for each of the two pairs at a child. Connect the two vertices by an edge.
At the root, retain three edges for the uniform pair law and two for the other laws.
-/

namespace CutParityLaw

open Finset

/-- Root positions that can have bit one before the common complement. -/
def activeRoot (k : Fin 3) : Finset (Fin 4) :=
  if k = 0 then {1,2,3} else if k = 1 then {1,3} else {1,2}

/-- The first pair contains ports zero and one. -/
def splitPort {I : Type} (p : I × Fin 4) : I × Bool := (p.1, decide (2 ≤ p.2.val))

/-- The internal edges, the edge in each child and the active root edges. -/
def splitEdges {I B : Type} (u : Fin 4 → I × Fin 4) (e : B → (I × Fin 4) × (I × Fin 4))
    (k : Fin 3) : B ⊕ I ⊕ ↥(activeRoot k) → Option (I × Bool) × Option (I × Bool)
  | .inl b => (some (splitPort (e b).1), some (splitPort (e b).2))
  | .inr (.inl i) => (some (i,false), some (i,true))
  | .inr (.inr j) => (none, some (splitPort (u j)))

/-- The two darts of an edge use its first and second vertices. -/
def dartSite {E V : Type} (g : E → V × V) (a : E × Bool) : V :=
  if a.2 then (g a.1).2 else (g a.1).1

/-- The dart at the other end of the same edge. -/
def dartRev {E : Type} (a : E × Bool) : E × Bool := (a.1, !a.2)

private lemma activeRoot_card (k : Fin 3) :
    (activeRoot k).card = 2 ∨ (activeRoot k).card = 3 := by
  fin_cases k <;> decide

private lemma splitPort_pair_count {I : Type} [Fintype I] [DecidableEq I]
    (i₀ : I) (s₀ : Bool) :
    (∑ p : I × Fin 4, if splitPort p = (i₀, s₀) then 1 else 0) = 2 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i : I,
      (∑ r : Fin 4, if splitPort (i, r) = (i₀, s₀) then 1 else 0) =
        if i = i₀ then ∑ r : Fin 4, if decide (2 ≤ r.val) = s₀ then 1 else 0 else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp [splitPort]
    · simp [splitPort, hi]
  simp_rw [h1]
  rw [sum_ite_eq' univ i₀]
  simp only [mem_univ, ↓reduceIte]
  cases s₀ <;> decide

/-- Each vertex of the split graph has degree two or three. -/
theorem split_degrees {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hint : Function.Bijective (pinList u e))
    (hroot : Function.Injective (Prod.fst ∘ u))
    (k : Fin 3) :
    ∀ v, (univ.filter (fun z => dartSite (splitEdges u e k) z = v)).card = 2 ∨
      (univ.filter (fun z => dartSite (splitEdges u e k) z = v)).card = 3 := by
  intro v
  have hsplit : (univ.filter (fun z => dartSite (splitEdges u e k) z = v)).card =
      (∑ b : B, ∑ d : Bool, if dartSite (splitEdges u e k) (.inl b, d) = v then 1 else 0) +
      ((∑ i : I, ∑ d : Bool, if dartSite (splitEdges u e k) (.inr (.inl i), d) = v then 1 else 0) +
      (∑ j : ↥(activeRoot k), ∑ d : Bool,
        if dartSite (splitEdges u e k) (.inr (.inr j), d) = v then 1 else 0)) := by
    rw [card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases v with
  | none =>
    have hB : (∑ b : B, ∑ d : Bool,
        if dartSite (splitEdges u e k) (.inl b, d) = none then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro b _
      rw [Fintype.sum_bool]
      simp [dartSite, splitEdges]
    have hI : (∑ i : I, ∑ d : Bool,
        if dartSite (splitEdges u e k) (.inr (.inl i), d) = none then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [Fintype.sum_bool]
      simp [dartSite, splitEdges]
    have hR : (∑ j : ↥(activeRoot k), ∑ d : Bool,
        if dartSite (splitEdges u e k) (.inr (.inr j), d) = none then 1 else 0) =
        (activeRoot k).card := by
      have hterm : ∀ j : ↥(activeRoot k),
          (∑ d : Bool, if dartSite (splitEdges u e k) (.inr (.inr j), d) = none then 1 else 0) =
            1 := by
        intro j
        rw [Fintype.sum_bool]
        simp [dartSite, splitEdges]
      simp_rw [hterm]
      simp
    rw [hsplit, hB, hI, hR, zero_add, zero_add]
    exact activeRoot_card k
  | some p =>
    rcases p with ⟨i₀, s₀⟩
    have hB : (∑ b : B, ∑ d : Bool,
        if dartSite (splitEdges u e k) (.inl b, d) = some (i₀, s₀) then 1 else 0) =
        ∑ x : B × Bool, if splitPort (pinList u e (.inr x)) = (i₀, s₀) then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
      cases d <;> simp [dartSite, splitEdges, pinList]
    have hI : (∑ i : I, ∑ d : Bool,
        if dartSite (splitEdges u e k) (.inr (.inl i), d) = some (i₀, s₀) then 1 else 0) = 1 := by
      have hterm : ∀ (i : I) (d : Bool),
          (if dartSite (splitEdges u e k) (.inr (.inl i), d) = some (i₀, s₀) then 1 else 0) =
            if (i, d) = (i₀, s₀) then 1 else 0 := by
        intro i d
        cases d <;> simp [dartSite, splitEdges]
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type (fun p : I × Bool => if p = (i₀, s₀) then 1 else 0)]
      simp
    have hR : (∑ j : ↥(activeRoot k), ∑ d : Bool,
        if dartSite (splitEdges u e k) (.inr (.inr j), d) = some (i₀, s₀) then 1 else 0) =
        ∑ j ∈ activeRoot k, if splitPort (u j) = (i₀, s₀) then 1 else 0 := by
      have hterm : ∀ j : ↥(activeRoot k),
          (∑ d : Bool, if dartSite (splitEdges u e k) (.inr (.inr j), d) = some (i₀, s₀)
            then 1 else 0) =
          if splitPort (u j.1) = (i₀, s₀) then 1 else 0 := by
        intro j
        rw [Fintype.sum_bool]
        simp [dartSite, splitEdges]
      simp_rw [hterm]
      exact sum_coe_sort (activeRoot k) (fun j => if splitPort (u j) = (i₀, s₀) then 1 else 0)
    have hinc : (∑ j : Fin 4, if splitPort (u j) = (i₀, s₀) then 1 else 0) +
        (∑ x : B × Bool, if splitPort (pinList u e (.inr x)) = (i₀, s₀) then 1 else 0) = 2 := by
      rw [← splitPort_pair_count i₀ s₀,
          ← Equiv.sum_comp (Equiv.ofBijective _ hint)
            (fun p => if splitPort p = (i₀, s₀) then 1 else 0),
          Fintype.sum_sum_type]
      rfl
    have hact : (∑ j ∈ activeRoot k, if splitPort (u j) = (i₀, s₀) then 1 else 0) +
        (∑ j ∈ (activeRoot k)ᶜ, if splitPort (u j) = (i₀, s₀) then 1 else 0) =
        ∑ j : Fin 4, if splitPort (u j) = (i₀, s₀) then 1 else 0 :=
      sum_add_sum_compl (activeRoot k) _
    have hroot_le : (∑ j : Fin 4, if splitPort (u j) = (i₀, s₀) then 1 else 0) ≤ 1 := by
      calc (∑ j : Fin 4, if splitPort (u j) = (i₀, s₀) then 1 else 0)
          ≤ ∑ j : Fin 4, if (u j).1 = i₀ then 1 else 0 := by
            apply sum_le_sum
            intro j _
            split_ifs with h1 h2
            · exact le_rfl
            · exact (h2 (congrArg Prod.fst h1)).elim
            · exact Nat.zero_le 1
            · exact le_rfl
        _ = (univ.filter (fun j : Fin 4 => (u j).1 = i₀)).card := (card_filter _ _).symm
        _ ≤ 1 := card_le_one.2 (fun a ha b hb => hroot (by
            simp only [mem_filter, mem_univ, true_and] at ha hb
            exact ha.trans hb.symm))
    rw [hsplit, hB, hI, hR]
    omega

/-- Each edge of the split graph connects two different vertices. -/
theorem split_loopless {I B : Type} {u : Fin 4 → I × Fin 4}
    {e : B → (I × Fin 4) × (I × Fin 4)}
    (hl : ∀ b, (lower e b).1 ≠ (lower e b).2) (k : Fin 3) :
    ∀ z, dartSite (splitEdges u e k) z ≠ dartSite (splitEdges u e k) (dartRev z) := by
  rintro ⟨b | i | j, d⟩ h
  · cases d <;> simp [dartSite, dartRev, splitEdges, splitPort] at h
    · exact hl b h.1
    · exact hl b h.1.symm
  · cases d <;> simp [dartSite, dartRev, splitEdges] at h
  · cases d <;> simp [dartSite, dartRev, splitEdges] at h

#print axioms split_degrees
#print axioms split_loopless

end CutParityLaw
